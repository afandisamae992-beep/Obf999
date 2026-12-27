-- VM Runtime (Luau/Delta compatible)
local __VM = {}

-- ============ Anti-Debug ============
__VM.antiDebug = function()
  if debug and debug.getinfo then
    local info = debug.getinfo(1, "Sl")
    if info and info.what == "C" then return true end
  end
  if checkcaller then
    if not checkcaller() then return true end
  end
  if getgenv and getgenv().__HOOKED then return true end
  local ok = pcall(function()
    if debug and debug.getmetatable then
      local mt = debug.getmetatable(print)
      if mt then error("hooked") end
    end
  end)
  if not ok then return true end
  return false
end

-- ============ String decode (dynamic key) ============
__VM.str = function(bytes, key)
  local out = {}
  for i = 1, #bytes do
    local b = bytes[i]
    local k = (key + i * 7) % 256
    local x = b
    local y = k
    local r, p = 0, 1
    while x > 0 or y > 0 do
      local xb = x % 2
      local yb = y % 2
      if xb ~= yb then r = r + p end
      x = (x - xb) / 2
      y = (y - yb) / 2
      p = p * 2
    end
    out[i] = string.char(r)
  end
  return table.concat(out)
end

-- ============ Number decode ============
__VM.num = function(a, b, c)
  -- decode: result = (a * 13 + b * 37) % c
  return ((a * 13) + (b * 37)) % c
end

-- ============ Opaque predicate ============
__VM.opaque = function(x)
  -- always true but hard to prove statically
  return (x * x) >= 0 and (x == x)
end

-- ============ Integrity check ============
__VM.tamper = function(expected, actual)
  if expected ~= actual then
    error("integrity violation")
  end
end

-- ============ VM Execute ============
-- codes: array of {op, ...args}
-- ops: LOADK, LOADNIL, GETG, GETL, SETL, CALL, ADD, SUB, MUL, DIV, CONCAT,
--      LT, LE, EQ, JMP, JMPIF, JMPIFNOT, RETURN, GETTABLE, SETTABLE,
--      NEWTABLE, GETSELF, FORLOOP, TFORLOOP
__VM.run = function(codes, env, keys)
  local regs = {}
  local stack = {}
  local sp = 0
  local pc = 1
  local top = 0

  local function getreg(i) return regs[i] end
  local function setreg(i, v) regs[i] = v end
  local function push(v) sp = sp + 1; stack[sp] = v end
  local function pop() local v = stack[sp]; sp = sp - 1; return v end

  local function gget(path)
    local cur = env
    for i = 1, #path do
      if cur == nil then return nil end
      cur = cur[path[i]]
    end
    return cur
  end

  while pc <= #codes do
    local ins = codes[pc]
    local op = ins[1]
    if op == "LOADK" then
      setreg(ins[2], ins[3])
    elseif op == "LOADNIL" then
      setreg(ins[2], nil)
    elseif op == "LOADBOOL" then
      setreg(ins[2], ins[3])
    elseif op == "LOADSTR" then
      setreg(ins[2], __VM.str(ins[3], ins[4] ^ (keys.s + pc)))
    elseif op == "LOADNUM" then
      setreg(ins[2], __VM.num(ins[3], ins[4], ins[5] ^ keys.n))
    elseif op == "GETG" then
      setreg(ins[2], gget(ins[3]))
    elseif op == "GETL" then
      setreg(ins[2], regs[ins[3]])
    elseif op == "SETL" then
      regs[ins[2]] = regs[ins[3]]
    elseif op == "GETTABLE" then
      local t = regs[ins[2]]; local k = regs[ins[3]]
      setreg(ins[4], t ~= nil and t[k] or nil)
    elseif op == "SETTABLE" then
      local t = regs[ins[2]]
      if t then t[regs[ins[3]]] = regs[ins[4]] end
    elseif op == "NEWTABLE" then
      setreg(ins[2], {})
    elseif op == "ADD" then
      setreg(ins[4], regs[ins[2]] + regs[ins[3]])
    elseif op == "SUB" then
      setreg(ins[4], regs[ins[2]] - regs[ins[3]])
    elseif op == "MUL" then
      setreg(ins[4], regs[ins[2]] * regs[ins[3]])
    elseif op == "DIV" then
      setreg(ins[4], regs[ins[2]] / regs[ins[3]])
    elseif op == "MOD" then
      setreg(ins[4], regs[ins[2]] % regs[ins[3]])
    elseif op == "POW" then
      setreg(ins[4], regs[ins[2]] ^ regs[ins[3]])
    elseif op == "CONCAT" then
      setreg(ins[4], tostring(regs[ins[2]]) .. tostring(regs[ins[3]]))
    elseif op == "EQ" then
      setreg(ins[4], regs[ins[2]] == regs[ins[3]])
    elseif op == "NEQ" then
      setreg(ins[4], regs[ins[2]] ~= regs[ins[3]])
    elseif op == "LT" then
      setreg(ins[4], regs[ins[2]] < regs[ins[3]])
    elseif op == "LE" then
      setreg(ins[4], regs[ins[2]] <= regs[ins[3]])
    elseif op == "GT" then
      setreg(ins[4], regs[ins[2]] > regs[ins[3]])
    elseif op == "GE" then
      setreg(ins[4], regs[ins[2]] >= regs[ins[3]])
    elseif op == "NOT" then
      setreg(ins[3], not regs[ins[2]])
    elseif op == "NEG" then
      setreg(ins[3], -regs[ins[2]])
    elseif op == "LEN" then
      setreg(ins[3], #regs[ins[2]])
    elseif op == "JMP" then
      pc = ins[2]
    elseif op == "JMPIF" then
      if regs[ins[2]] then pc = ins[3] else pc = pc + 1 end
    elseif op == "JMPIFNOT" then
      if not regs[ins[2]] then pc = ins[3] else pc = pc + 1 end
    elseif op == "CALL" then
      local fn = regs[ins[2]]
      local args = {}
      local base = ins[3]
      local nargs = ins[4]
      for i = 1, nargs do args[i] = regs[base + i - 1] end
      local ok, r = pcall(fn, table.unpack and table.unpack(args) or unpack(args))
      if not ok then error(r) end
      setreg(ins[5], r)
    elseif op == "CALLM" then
      -- method call: fn = regs[ins[2]][regs[ins[3]]]
      local t = regs[ins[2]]
      local method = regs[ins[3]]
      local fn = t[method]
      local args = {t}
      local base = ins[4]
      local nargs = ins[5]
      for i = 1, nargs do args[#args + 1] = regs[base + i - 1] end
      local ok, r = pcall(fn, table.unpack and table.unpack(args) or unpack(args))
      if not ok then error(r) end
      setreg(ins[6], r)
    elseif op == "RETURN" then
      return regs[ins[2]]
    elseif op == "VARARG" then
      setreg(ins[2], ...)
    elseif op == "GETSELF" then
      -- not used in minimal VM
    elseif op == "NOP" then
      -- do nothing
    else
      error("unknown opcode: " .. tostring(op))
    end
    pc = pc + 1
  end
end

-- ============ Main entry ============
return function(codes, env, keys)
  if __VM.antiDebug and __VM.antiDebug() then
    return
  end
  return __VM.run(codes, env, keys)
end
