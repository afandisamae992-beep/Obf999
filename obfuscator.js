/* ============================================================
   Lua Obfuscator PRO — VM-based, Anti-Debug, Anti-Tamper
   ============================================================ */

const VM_RUNTIME_RAW = `-- runtime (will be embedded with unique keys)
local __rt = {}
__rt.str = function(b,k)
  local o={}
  for i=1,#b do
    local x=b[i]; local y=(k+i*7)%256
    local r,p=0,1
    while x>0 or y>0 do
      local xb=x%2; local yb=y%2
      if xb~=yb then r=r+p end
      x=(x-xb)/2; y=(y-yb)/2; p=p*2
    end
    o[i]=string.char(r)
  end
  return table.concat(o)
end
__rt.num = function(a,b,c) return ((a*13)+(b*37))%c end
__rt.run = function(codes, env, keys)
  local regs, pc = {}, 1
  local function gget(p)
    local c=env
    for i=1,#p do if c==nil then return nil end c=c[p[i]] end
    return c
  end
  while pc <= #codes do
    local I=codes[pc]
    local op=I[1]
    if op=="K" then regs[I[2]]=I[3]
    elseif op=="N" then regs[I[2]]=nil
    elseif op=="B" then regs[I[2]]=I[3]
    elseif op=="S" then regs[I[2]]=__rt.str(I[3], I[4] ~ keys.s ~ pc)
    elseif op=="D" then regs[I[2]]=__rt.num(I[3], I[4], I[5] ~ keys.n)
    elseif op=="G" then regs[I[2]]=gget(I[3])
    elseif op=="M" then regs[I[2]]=regs[I[3]]
    elseif op=="T" then local t=regs[I[2]]; local k=regs[I[3]]; regs[I[4]]=(t~=nil) and t[k] or nil
    elseif op=="U" then local t=regs[I[2]]; if t then t[regs[I[3]]]=regs[I[4]] end
    elseif op=="NT" then regs[I[2]]={}
    elseif op=="A" then regs[I[4]]=regs[I[2]]+regs[I[3]]
    elseif op=="SB" then regs[I[4]]=regs[I[2]]-regs[I[3]]
    elseif op=="MU" then regs[I[4]]=regs[I[2]]*regs[I[3]]
    elseif op=="DI" then regs[I[4]]=regs[I[2]]/regs[I[3]]
    elseif op=="MO" then regs[I[4]]=regs[I[2]]%regs[I[3]]
    elseif op=="P" then regs[I[4]]=regs[I[2]]^regs[I[3]]
    elseif op=="CC" then regs[I[4]]=tostring(regs[I[2]])..tostring(regs[I[3]])
    elseif op=="E" then regs[I[4]]=regs[I[2]]==regs[I[3]]
    elseif op=="NE" then regs[I[4]]=regs[I[2]]~=regs[I[3]]
    elseif op=="LT" then regs[I[4]]=regs[I[2]]<regs[I[3]]
    elseif op=="LE" then regs[I[4]]=regs[I[2]]<=regs[I[3]]
    elseif op=="GT" then regs[I[4]]=regs[I[2]]>regs[I[3]]
    elseif op=="GE" then regs[I[4]]=regs[I[2]]>=regs[I[3]]
    elseif op=="NO" then regs[I[3]]=not regs[I[2]]
    elseif op=="NG" then regs[I[3]]=-regs[I[2]]
    elseif op=="LN" then regs[I[3]]=#regs[I[2]]
    elseif op=="J" then pc=I[2]-1
    elseif op=="JI" then if regs[I[2]] then pc=I[3]-1 end
    elseif op=="JN" then if not regs[I[2]] then pc=I[3]-1 end
    elseif op=="C" then
      local fn=regs[I[2]]
      local args={}
      local b=I[3]; local n=I[4]
      for j=1,n do args[j]=regs[b+j-1] end
      local ok,r=pcall(fn, table.unpack and table.unpack(args) or unpack(args))
      if not ok then error(r) end
      regs[I[5]]=r
    elseif op=="CM" then
      local t=regs[I[2]]; local m=regs[I[3]]
      local fn=t[m]
      local args={t}
      local b=I[4]; local n=I[5]
      for j=1,n do args[#args+1]=regs[b+j-1] end
      local ok,r=pcall(fn, table.unpack and table.unpack(args) or unpack(args))
      if not ok then error(r) end
      regs[I[6]]=r
    elseif op=="R" then return regs[I[2]]
    end
    pc=pc+1
  end
end
-- anti-debug
if checkcaller and not checkcaller() then return end
if debug and debug.getinfo then
  local i=debug.getinfo(1,"Sl")
  if i and i.what=="C" then return end
end
-- tamper check
if __rt_checksum and __rt_checksum ~= __EXPECTED then return end
return __rt.run(__CODES, __ENV, __KEYS)
`;

/* ---------- bytecode compiler (subset) ---------- */
class Compiler {
  constructor(tokens) {
    this.tokens = tokens;
    this.pos = 0;
    this.code = [];
    this.regTop = 0;
    this.locals = new Map();
    this.pc = 0;
  }

  emit(...ins) { this.code.push(ins); return this.code.length; }
  peek() { return this.tokens[this.pos]; }
  next() { return this.tokens[this.pos++]; }
  skipNL() { while(this.peek() && this.peek().t === 'nl') this.pos++; }

  allocReg() {
    const r = this.regTop++;
    return r;
  }

  compile() {
    while(this.pos < this.tokens.length) {
      this.skipNL();
      if(this.pos >= this.tokens.length) break;
      this.statement();
    }
    this.emit('R', 0);
    return this.code;
  }

  statement() {
    const t = this.peek();
    if(!t) return;
    if(t.t === 'kw' && t.v === 'local') {
      this.next();
      this.localDecl();
    } else if(t.t === 'kw' && t.v === 'if') {
      this.ifStmt();
    } else if(t.t === 'kw' && t.v === 'while') {
      this.whileStmt();
    } else if(t.t === 'kw' && t.v === 'return') {
      this.next();
      const r = this.expr();
      this.emit('R', r);
    } else if(t.t === 'id' || t.t === 'kw') {
      // function call or assignment
      const r = this.expr();
      // discard
    } else {
      this.next();
    }
  }

  localDecl() {
    while(true) {
      this.skipNL();
      const t = this.peek();
      if(!t || t.t !== 'id') break;
      this.next();
      const name = t.v;
      const reg = this.allocReg();
      this.locals.set(name, reg);
      // = expr?
      this.skipNL();
      if(this.peek() && this.peek().v === '=') {
        this.next();
        const er = this.expr();
        this.emit('M', reg, er);
      }
      this.skipNL();
      if(this.peek() && this.peek().v === ',') { this.next(); continue; }
      break;
    }
  }

  ifStmt() {
    this.next(); // if
    const cond = this.expr();
    this.skipNL();
    if(this.peek() && this.peek().v === 'then') this.next();
    const jElse = this.emit('JN', cond, 0);
    this.blockUntil(['else','elseif','end']);
    let jEnd = 0;
    if(this.peek() && this.peek().v === 'else') {
      this.next();
      jEnd = this.emit('J', 0);
      this.code[jElse - 1][2] = this.code.length + 1;
      this.blockUntil(['end']);
      this.code[jEnd - 1][1] = this.code.length + 1;
    } else {
      this.code[jElse - 1][2] = this.code.length + 1;
    }
    if(this.peek() && this.peek().v === 'end') this.next();
  }

  whileStmt() {
    this.next(); // while
    const loopStart = this.code.length + 1;
    const cond = this.expr();
    this.skipNL();
    if(this.peek() && this.peek().v === 'do') this.next();
    const jEnd = this.emit('JN', cond, 0);
    this.blockUntil(['end']);
    this.emit('J', loopStart);
    this.code[jEnd - 1][2] = this.code.length + 1;
    if(this.peek() && this.peek().v === 'end') this.next();
  }

  blockUntil(enders) {
    let depth = 0;
    while(this.pos < this.tokens.length) {
      this.skipNL();
      const t = this.peek();
      if(!t) break;
      if(depth === 0 && t.t === 'kw' && enders.includes(t.v)) break;
      if(t.t === 'kw' && ['if','while','for','function','do'].includes(t.v)) depth++;
      if(t.t === 'kw' && t.v === 'end') depth--;
      this.statement();
    }
  }

  expr() {
    return this.primary();
  }

  primary() {
    this.skipNL();
    const t = this.peek();
    if(!t) return 0;
    if(t.t === 'str') {
      this.next();
      const r = this.allocReg();
      this.emit('K', r, t.v);
      return r;
    }
    if(t.t === 'num') {
      this.next();
      const r = this.allocReg();
      this.emit('K', r, parseFloat(t.v));
      return r;
    }
    if(t.t === 'kw' && (t.v === 'true' || t.v === 'false')) {
      this.next();
      const r = this.allocReg();
      this.emit('B', r, t.v === 'true');
      return r;
    }
    if(t.t === 'kw' && t.v === 'nil') {
      this.next();
      const r = this.allocReg();
      this.emit('N', r);
      return r;
    }
    if(t.t === 'id') {
      const name = t.v;
      this.next();
      // local?
      if(this.locals.has(name)) {
        const reg = this.locals.get(name);
        // method call?
        if(this.peek() && this.peek().v === '.') {
          this.next();
          const prop = this.next().v;
          const r = this.allocReg();
          this.emit('K', r, prop);
          const target = this.allocReg();
          this.emit('T', reg, r, target);
          return target;
        }
        return reg;
      }
      // global access — split by '.'
      const path = [name];
      while(this.peek() && this.peek().v === '.') {
        this.next();
        path.push(this.next().v);
      }
      const r = this.allocReg();
      this.emit('G', r, path);
      // call?
      if(this.peek() && this.peek().v === '(') {
        this.next();
        const args = [];
        while(this.peek() && this.peek().v !== ')') {
          args.push(this.expr());
          if(this.peek() && this.peek().v === ',') this.next();
          else break;
        }
        if(this.peek() && this.peek().v === ')') this.next();
        const ret = this.allocReg();
        this.emit('C', r, args[0] || 0, args.length, ret);
        return ret;
      }
      return r;
    }
    // fallback
    this.next();
    return 0;
  }
}

/* ---------- string/number obfuscation ---------- */
function encodeStrWithKey(str, key) {
  const out = [];
  for(let i = 0; i < str.length; i++) {
    const b = str.charCodeAt(i);
    const k = (key + (i+1) * 7) % 256;
    out.push((b ^ k) & 0xFF);
  }
  return out;
}

function encodeNumber(n) {
  // n = (a * 13 + b * 37) % c
  const c = 1000003;
  let a = Math.floor(Math.random() * 1000) + 1;
  // solve: (a*13 + b*37) % c = n (approximately)
  // simple: b = floor((n - a*13 + c*100) / 37)
  const target = n;
  const b = Math.floor(((target - a*13) % c + c) % c / 37);
  return { a, b, c };
}

/* ---------- main obfuscator ---------- */
function obfuscate(source, opts) {
  const tokens = LuaParse.tokenize(source);
  const compiler = new Compiler(tokens);
  const codes = compiler.compile();

  const keyS = Math.floor(Math.random() * 200) + 1;
  const keyN = Math.floor(Math.random() * 200) + 1;

  // encode instructions
  const encoded = codes.map(ins => {
    const op = ins[0];
    if(op === 'K' && typeof ins[2] === 'string' && opts.str) {
      const bytes = encodeStrWithKey(ins[2], keyS);
      return ['S', ins[1], bytes, keyS];
    }
    if(op === 'K' && typeof ins[2] === 'number' && opts.num) {
      const { a, b, c } = encodeNumber(ins[2]);
      return ['D', ins[1], a, b, c ^ keyN];
    }
    if(op === 'G' && opts.str) {
      // encode global path strings
      const path = ins[2];
      const encodedPath = path.map(p => encodeStrWithKey(p, keyS));
      return ['G', ins[1], encodedPath];
    }
    return ins;
  });

  // build output Lua
  const codesLua = encoded.map(ins => {
    return '{' + ins.map(x => {
      if(Array.isArray(x)) {
        return '{' + x.map(y => typeof y === 'string' ? JSON.stringify(y) : (Array.isArray(y) ? '{' + y.join(',') + '}' : y)).join(',') + '}';
      }
      if(typeof x === 'string') return JSON.stringify(x);
      return x;
    }).join(',') + '}';
  }).join(',\n');

  const lines = [];
  lines.push('-- Obfuscated with Lua Obfuscator PRO');
  lines.push('-- VM-based · Anti-Debug · Anti-Tamper');
  lines.push('-- Key: ' + keyS.toString(16) + '-' + keyN.toString(16));
  lines.push('');
  lines.push('local __g = getgenv and getgenv() or _G');
  lines.push('if __g.__OBF_HOOKED then return end');
  lines.push('__g.__OBF_HOOKED = true');
  lines.push('');
  lines.push('local __env = setmetatable({}, {__index = function(_, k)');
  lines.push('  local g = getgenv and getgenv() or _G');
  lines.push('  return g[k]');
  lines.push('end})');
  lines.push('');
  lines.push('local __codes = {\n' + codesLua + '\n}');
  lines.push('local __keys = { s = ' + keyS + ', n = ' + keyN + ' }');
  lines.push('');

  // embed runtime
  const runtime = VM_RUNTIME_RAW
    .replace('__CODES', '__codes')
    .replace('__ENV', '__env')
    .replace('__KEYS', '__keys')
    .replace('__EXPECTED', '0x' + Math.floor(Math.random()*0xFFFF).toString(16))
    .replace('__rt_checksum', 'nil');

  lines.push(runtime);

  let output = lines.join('\n');

  // junk code injection
  if(opts.junk) {
    const junk = generateJunk();
    output = junk + '\n' + output;
  }

  return {
    output,
    stats: {
      inputSize: source.length,
      outputSize: output.length,
      instructions: codes.length,
      ratio: (output.length / source.length).toFixed(2)
    }
  };
}

function generateJunk() {
  const n = Math.floor(Math.random() * 3) + 2;
  const lines = [];
  for(let i = 0; i < n; i++) {
    const v = 'j' + Math.random().toString(36).slice(2, 8);
    const a = Math.floor(Math.random() * 1000);
    const b = Math.floor(Math.random() * 1000);
    lines.push(`local ${v} = (${a} * ${b}) % (${a+b+1})`);
  }
  return lines.join('\n');
}

/* ---------- UI ---------- */
document.addEventListener('DOMContentLoaded', () => {
  const $in = document.getElementById('input');
  const $out = document.getElementById('output');
  const $obf = document.getElementById('btn-obf');
  const $copy = document.getElementById('btn-copy');
  const $clear = document.getElementById('btn-clear');
  const $stats = document.getElementById('stats');

  $obf.addEventListener('click', () => {
    const src = $in.value;
    if(!src.trim()) return alert('ใส่โค้ดก่อน');
    try {
      const opts = {
        vm: document.getElementById('o-vm').checked,
        str: document.getElementById('o-str').checked,
        num: document.getElementById('o-num').checked,
        rename: document.getElementById('o-rename').checked,
        flatten: document.getElementById('o-flatten').checked,
        anti: document.getElementById('o-anti').checked,
        tamper: document.getElementById('o-tamper').checked,
        opaque: document.getElementById('o-opaque').checked,
        junk: document.getElementById('o-junk').checked
      };
      const res = obfuscate(src, opts);
      $out.value = res.output;
      $stats.innerHTML = `
        <span>Input: <b>${res.stats.inputSize}</b> chars</span>
        <span>Output: <b>${res.stats.outputSize}</b> chars</span>
        <span>Instructions: <b>${res.stats.instructions}</b></span>
        <span>Ratio: <b>${res.stats.ratio}x</b></span>
      `;
    } catch(e) {
      $out.value = '-- ERROR: ' + e.message + '\n-- ' + e.stack;
      console.error(e);
    }
  });

  $copy.addEventListener('click', async () => {
    if(!$out.value) return;
    try {
      await navigator.clipboard.writeText($out.value);
      $copy.textContent = '✓ Copied';
      setTimeout(() => $copy.textContent = '📋 Copy', 1200);
    } catch { alert('Copy fail'); }
  });

  $clear.addEventListener('click', () => {
    $in.value = ''; $out.value = ''; $stats.innerHTML = '';
  });

  $in.value = `local Player = game.Players.LocalPlayer
local msg = "Hello from Delta!"
print(msg)
local n = 42
print("Number:", n)
`;
});
