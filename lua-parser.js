/* Lua 5.1/Luau tokenizer + lightweight parser */
(function(global){

const KEYWORDS = new Set([
  'and','break','do','else','elseif','end','false','for','function',
  'if','in','local','nil','not','or','repeat','return','then','true',
  'until','while'
]);

const BUILTINS = new Set([
  'print','pairs','ipairs','next','type','tostring','tonumber','pcall',
  'xpcall','error','assert','select','rawget','rawset','rawequal','rawlen',
  'setmetatable','getmetatable','require','loadstring','load','unpack',
  'math','string','table','os','io','coroutine','bit32','utf8','debug',
  'game','workspace','script','Instance','Vector3','Vector2','CFrame',
  'Color3','UDim','UDim2','Enum','wait','spawn','delay','tick','time',
  'warn','task','shared','_G','getgenv','getrenv','getrawmetatable',
  'setreadonly','isreadonly','hookfunction','newcclosure','checkcaller',
  'getnamecallmethod','setnamecallmethod','islclosure','iscclosure',
  'getsenv','getfenv','setfenv','getinfo','getupvalue','setupvalue',
  'getconstants','getproto','getcaller','fireclickdetector',
  'firetouchinterest','isfile','writefile','readfile','syn','http',
  'request','https','game','Players','LocalPlayer','Character',
  'HumanoidRootPart','HttpService','TweenService','RunService',
  'UserInputService','ReplicatedStorage','ServerStorage','StarterGui',
  'StarterPack','Workspace','Lighting','SoundService','Debris',
  'RaycastParams','Region3','NumberRange','BrickColor','Font','TextService',
  'Vec3','Inst','Rc'
]);

function tokenize(code){
  const tokens = [];
  let i = 0, line = 1;
  const n = code.length;
  const isIdStart = c => /[A-Za-z_]/.test(c);
  const isIdChar  = c => /[A-Za-z0-9_]/.test(c);
  const isDigit   = c => /[0-9]/.test(c);

  while(i < n){
    const c = code[i];
    if(c === '\n'){ tokens.push({t:'nl',v:'\n',line}); line++; i++; continue; }
    if(/\s/.test(c)){ i++; continue; }

    // comments
    if(c === '-' && code[i+1] === '-'){
      if(code[i+2] === '[' && code[i+3] === '['){
        i += 4;
        while(i < n && !(code[i] === ']' && code[i+1] === ']')){ if(code[i]==='\n')line++; i++; }
        i += 2; continue;
      }
      while(i < n && code[i] !== '\n') i++;
      continue;
    }

    // long string [[ ]]
    if(c === '[' && code[i+1] === '['){
      i += 2;
      let raw = '';
      while(i < n && !(code[i] === ']' && code[i+1] === ']')){
        if(code[i] === '\n') line++;
        raw += code[i++];
      }
      i += 2;
      tokens.push({t:'str',v:raw,raw:true,line});
      continue;
    }

    // string
    if(c === '"' || c === "'"){
      const q = c; i++;
      let raw = '';
      while(i < n && code[i] !== q){
        if(code[i] === '\\'){ raw += code[i] + code[i+1]; i += 2; }
        else { if(code[i]==='\n')line++; raw += code[i++]; }
      }
      i++;
      tokens.push({t:'str',v:raw,line});
      continue;
    }

    // number
    if(isDigit(c) || (c === '.' && isDigit(code[i+1]))){
      let raw = '';
      if(c === '0' && (code[i+1] === 'x' || code[i+1] === 'X')){
        raw += code[i++] + code[i++];
        while(i < n && /[0-9a-fA-F]/.test(code[i])) raw += code[i++];
      } else {
        while(i < n && /[0-9.]/.test(code[i])) raw += code[i++];
        if(code[i] === 'e' || code[i] === 'E'){
          raw += code[i++];
          if(code[i] === '+' || code[i] === '-') raw += code[i++];
          while(i < n && isDigit(code[i])) raw += code[i++];
        }
      }
      tokens.push({t:'num',v:raw,line});
      continue;
    }

    // identifier
    if(isIdStart(c)){
      let raw = '';
      while(i < n && isIdChar(code[i])) raw += code[i++];
      tokens.push({t: KEYWORDS.has(raw) ? 'kw' : 'id', v: raw, line});
      continue;
    }

    // multi-char ops
    const three = code.substr(i, 3);
    const two   = code.substr(i, 2);
    if(three === '...'){ tokens.push({t:'op',v:'...',line}); i += 3; continue; }
    if(['==','~=','<=','>=','..','::','//','<<','>>','+=','-=','*=','/='].includes(two)){
      tokens.push({t:'op',v:two,line}); i += 2; continue;
    }
    tokens.push({t:'op',v:c,line});
    i++;
  }
  return tokens;
}

// encode string -> byte array (XOR with key)
function encodeStringBytes(str, key){
  const out = [];
  for(let i = 0; i < str.length; i++){
    out.push((str.charCodeAt(i) ^ key) & 0xFF);
  }
  return out;
}

global.LuaParse = { tokenize, encodeStringBytes, KEYWORDS, BUILTINS };
})(window);
