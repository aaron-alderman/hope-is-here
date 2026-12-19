// Encounter /2 source parser and execution profile for Hope Is Here.

class EncError extends Error {
  constructor(msg, file, line) { super(msg); this.file = file; this.line = line; }
  get where() { return this.file ? `${this.file}${this.line ? ':' + this.line : ''}` : ''; }
}

const KW = new Set(['process', 'let', 'port', 'fold', 'as', 'using', 'yield', 'when', 'each', 'try', 'catch', 'assert', 'otherwise', 'true', 'false', 'null']);
const INFIX = new Set(['+', '-', '*', '/', '%', '==', '!=', '<', '<=', '>', '>=']);
const HEADER2 = 'process-module "temple/surface-process-module/2"';
const HEADER1 = 'process-module "temple/surface-process-module/1"';

// ---------------------------------------------------------------- lexer
// Emits NL, INDENT, DEDENT at depth zero. Inside braces a physical newline is a field break (FB);
// inside parentheses and brackets newlines continue the statement.
function lex(src, file = 'source', exprOnly = false) {
  const lines = src.replace(/\r\n?/g, '\n').split('\n');
  const toks = [], stack = [], indents = [0];
  let header = null, profile = null, seenCode = exprOnly;
  const push = (type, value, line, col) => toks.push({ type, value, line, col });
  const err = (m, ln) => { throw new EncError(m, file, ln); };
  const operandLike = () => {
    const t = toks[toks.length - 1];
    if (!t) return false;
    return t.type === 'num' || t.type === 'str' || t.type === 'fstr' || (t.type === 'id') || (t.type === 'kw' && (t.value === 'true' || t.value === 'false' || t.value === 'null')) || (t.type === 'p' && (t.value === ')' || t.value === ']' || t.value === '}'));
  };
  for (let li = 0; li < lines.length; li++) {
    const raw = lines[li], ln = li + 1;
    const trimmed = raw.trim();
    if (!trimmed || trimmed.startsWith('#')) continue;
    if (!seenCode) {
      if (!header) {
        if (trimmed === HEADER2) { header = 2; continue; }
        if (trimmed === HEADER1) err('This host reads Encounter /2 source. Change the header to process-module "temple/surface-process-module/2".', ln);
        err('expected process-module header', ln);
      }
      const pm = /^profile\s+("(?:[^"\\]|\\.)*")$/.exec(trimmed);
      if (pm && !profile) { profile = JSON.parse(pm[1]); continue; }
      seenCode = true;
    }
    let pos = 0;
    if (!stack.length && !exprOnly) {
      const lead = /^[ \t]*/.exec(raw)[0];
      if (lead.includes('\t')) err(`Use two spaces per suite level; a tab is not accepted near ${trimmed}`, ln);
      const ind = lead.length;
      if (ind % 2) err(`Use two spaces per suite level near ${trimmed}`, ln);
      if (ind > indents[indents.length - 1]) { indents.push(ind); push('INDENT', ind, ln, 0); }
      else {
        while (ind < indents[indents.length - 1]) { indents.pop(); push('DEDENT', ind, ln, 0); }
        if (ind !== indents[indents.length - 1]) err(`Indentation does not match an enclosing suite near ${trimmed}`, ln);
      }
      pos = ind;
    } else pos = /^\s*/.exec(raw)[0].length;
    while (pos < raw.length) {
      const c = raw[pos];
      if (c === ' ' || c === '\t') { pos++; continue; }
      if (c === '#') err(`Put a comment on its own line; a trailing # comment is not accepted near ${trimmed}`, ln);
      const rest = raw.slice(pos);
      let m;
      if (c === 'f' && raw[pos + 1] === '"') {
        // interpolated text: f"... {expr} ..."
        let j = pos + 2, parts = [], text = '';
        while (true) {
          if (j >= raw.length) err(`Interpolated text must close on the same line near ${trimmed}`, ln);
          const ch = raw[j];
          if (ch === '"') { j++; break; }
          if (ch === '\\') { text += JSON.parse('"' + raw.slice(j, j + (raw[j + 1] === 'u' ? 6 : 2)) + '"'); j += raw[j + 1] === 'u' ? 6 : 2; continue; }
          if (ch === '{' && raw[j + 1] === '{') { text += '{'; j += 2; continue; }
          if (ch === '}' && raw[j + 1] === '}') { text += '}'; j += 2; continue; }
          if (ch === '{') {
            let depth = 1, k = j + 1, inStr = false;
            while (k < raw.length && depth) {
              const q = raw[k];
              if (inStr) { if (q === '\\') k++; else if (q === '"') inStr = false; }
              else if (q === '"') inStr = true; else if (q === '{') depth++; else if (q === '}') depth--;
              k++;
            }
            if (depth) err(`Unclosed { in interpolated text near ${trimmed}`, ln);
            if (text) parts.push({ text }); text = '';
            parts.push({ expr: raw.slice(j + 1, k - 1) });
            j = k; continue;
          }
          text += ch; j++;
        }
        if (text) parts.push({ text });
        push('fstr', parts, ln, pos); pos = j; continue;
      }
      if (c === '"') {
        m = /^"(?:[^"\\]|\\.)*"/.exec(rest);
        if (!m) err(`Quoted strings close on the physical line near ${trimmed}`, ln);
        push('str', JSON.parse(m[0]), ln, pos); pos += m[0].length; continue;
      }
      if ((m = /^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/.exec(rest)) && (c !== '-' || !operandLike())) {
        if (/^[A-Za-z_]/.test(rest.slice(m[0].length))) err(`unexpected source tail ${rest.slice(m[0].length).split(/\s/)[0]} near ${trimmed}`, ln);
        push('num', Number(m[0]), ln, pos); pos += m[0].length; continue;
      }
      if ((m = /^[A-Za-z_][A-Za-z0-9_]*/.exec(rest))) { push(KW.has(m[0]) ? 'kw' : 'id', m[0], ln, pos); pos += m[0].length; continue; }
      if ((m = /^(==|!=|<=|>=)/.exec(rest))) { push('p', m[0], ln, pos); pos += 2; continue; }
      if ('+-*/%<>=()[]{},:.;'.includes(c)) {
        if (c === '(' || c === '[' || c === '{') stack.push(c);
        if (c === ')' || c === ']' || c === '}') {
          const want = { ')': '(', ']': '[', '}': '{' }[c];
          if (stack.pop() !== want) err(`Unbalanced ${c} near ${trimmed}`, ln);
        }
        push('p', c, ln, pos); pos++; continue;
      }
      err(`unexpected character ${c} near ${trimmed}`, ln);
    }
    if (!stack.length) { if (!exprOnly) push('NL', null, ln, raw.length); }
    else if (stack[stack.length - 1] === '{') push('FB', null, ln, raw.length);
  }
  if (stack.length) err(`An expression delimiter ${stack[stack.length - 1]} is still open at the end of the file`, lines.length);
  if (!exprOnly) {
    if (!header) err('expected process-module header', 1);
    while (indents.length > 1) { indents.pop(); push('DEDENT', 0, lines.length, 0); }
  }
  push('EOF', null, lines.length, 0);
  return { toks, header, profile, lines };
}

function parseModule(src, file) {
  const { toks, profile, lines } = lex(src, file);
  const parser = new Parser(toks, file, lines);
  const procs = [];
  while (!parser.is('EOF')) {
    if (parser.is('NL')) {
      parser.next();
    } else {
      procs.push(parser.process());
    }
  }
  return { file, profile, procs, lines };
}

class Parser {
  constructor(tokens, file, lines) {
    this.tokens = tokens;
    this.index = 0;
    this.file = file;
    this.lines = lines;
  }

  peek() { return this.tokens[this.index]; }
  next() { return this.tokens[this.index++]; }
  near(tok) { const l = this.lines[(tok || this.peek()).line - 1]; return l ? l.trim() : ''; }
  err(m, tok) { tok = tok || this.peek(); throw new EncError(`${m} near ${this.near(tok)}`, this.file, tok.line); }
  is(type, value) { const t = this.peek(); return t.type === type && (value === undefined || t.value === value); }
  eat(type, value, what) {
    if (!this.is(type, value)) this.err(`expected ${what || value || type}`);
    return this.next();
  }
  skipFB() { while (this.is('FB')) this.next(); }
  process() {
    const kw = this.eat('kw', 'process', 'process declaration');
    if (this.peek().type === 'INDENT') this.err('A process declaration starts in column zero');
    const name = this.dottedName('process name');
    this.suiteHeader('":" after the process name');
    const body = this.suite(true);
    return { name, body, line: kw.line, file: this.file };
  }

  dottedName(description) {
    const parts = [this.eat('id', undefined, description).value];
    while (this.is('p', '.')) {
      this.next();
      parts.push(this.eat('id', undefined, description).value);
    }
    return parts.join('.');
  }

  suiteHeader(description) {
    this.eat('p', ':', description);
    this.eat('NL', undefined, 'end of line');
  }
  suite(required) {
    if (!this.is('INDENT')) { if (required) this.err('expected an indented suite'); return []; }
    this.next();
    const out = [];
    while (!this.is('DEDENT') && !this.is('EOF')) out.push(this.stmt());
    if (this.is('DEDENT')) this.next();
    return out;
  }
  stmt() {
    const { type, value, line } = this.peek();
    if (type !== 'kw') this.err('expected a statement (let, when, each, try or assert)');
    switch (value) {
      case 'let':
        this.next();
        return this.letStatement(line);
      case 'when': {
        this.next();
        const cond = this.expr();
        this.suiteHeader();
        return { k: 'when', cond, body: this.suite(true), line };
      }
      case 'each': {
        this.next();
        const src = this.expr();
        this.eat('kw', 'as');
        const item = this.binding();
        this.suiteHeader();
        return { k: 'each', src, item, body: this.suite(false), line };
      }
      case 'try': {
        this.next();
        this.suiteHeader();
        const body = this.suite(false);
        this.eat('kw', 'catch');
        const fault = this.binding();
        this.suiteHeader();
        return { k: 'try', body, fault, handler: this.suite(false), line };
      }
      case 'assert': {
        this.next();
        const cond = this.expr();
        this.eat('NL', undefined, 'end of line');
        this.eat('INDENT', undefined, 'an indented otherwise');
        this.eat('kw', 'otherwise');
        const msg = this.expr();
        this.endLine();
        this.eat('DEDENT', undefined, 'the end of the assert');
        return { k: 'assert', cond, msg, line };
      }
    }
    this.err('expected a statement (let, when, each, try or assert)');
  }

  letStatement(line) {
    const name = this.binding();
    this.eat('p', '=');
    if (this.is('kw', 'port')) return this.portStatement(name, line);
    if (this.is('kw', 'fold')) return this.foldStatement(name, line);
    const e = this.expr();
    this.endLine();
    return { k: 'let', name, e, line };
  }

  portStatement(name, line) {
    this.next();
    const port = this.dottedName('port name');
    if (!this.is('p', '{')) this.err('A port call takes one record argument');
    const arg = this.atom();
    let tail = null;
    if (this.peek().type === 'p' && INFIX.has(this.peek().value)) {
      const op = this.next().value;
      tail = { op, b: this.atom() };
    }
    this.endLine();
    return { k: 'port', name, port, arg, tail, line };
  }

  foldStatement(name, line) {
    this.next();
    const src = this.expr();
    this.eat('kw', 'as');
    const item = this.binding();
    this.eat('kw', 'using');
    const acc = this.binding();
    this.eat('p', '=');
    const init = this.expr();
    this.suiteHeader();
    this.eat('INDENT', undefined, 'an indented fold body');
    const body = [];
    while (!this.is('kw', 'yield')) {
      if (this.is('DEDENT') || this.is('EOF')) this.err('A fold body ends with yield');
      body.push(this.stmt());
    }
    this.next();
    const yieldExpr = this.expr();
    this.endLine();
    this.eat('DEDENT', undefined, 'the end of the fold after yield');
    return { k: 'fold', name, src, item, acc, init, body, yieldExpr, line };
  }
  binding() {
    const t = this.peek();
    if (t.type === 'kw' && (t.value === 'true' || t.value === 'false' || t.value === 'null')) this.err(`${t.value} cannot be a binding name`);
    return this.eat('id', undefined, 'source name').value;
  }
  endLine() {
    if (this.is('NL')) { this.next(); return; }
    const t = this.peek();
    if (t.type === 'p' && INFIX.has(t.value)) this.err('Add parentheses to show which operation happens first.');
    if (t.type === 'p' && t.value === ';') this.err('Write one field per line between braces.');
    this.err(`unexpected source tail ${t.value ?? t.type}`);
  }
  expr() {
    const a = this.atom();
    if (this.peek().type === 'p' && INFIX.has(this.peek().value)) {
      const opTok = this.next();
      const b = this.atom();
      if (this.peek().type === 'p' && INFIX.has(this.peek().value)) this.err('Add parentheses to show which operation happens first.', opTok);
      return { k: 'bin', op: opTok.value, a, b, line: opTok.line };
    }
    return a;
  }
  args(close) {
    const out = [];
    while (!this.is('p', close)) {
      out.push(this.expr());
      if (this.is('p', ',')) { this.next(); continue; }
      if (!this.is('p', close)) this.err(`expected , or ${close}`);
    }
    this.next();
    return out;
  }
  atom() {
    const t = this.peek();
    if (t.type === 'p' && t.value === '(') { this.next(); const e = this.expr(); this.eat('p', ')'); return { k: 'group', e, line: t.line }; }
    if (t.type === 'p' && t.value === '[') { this.next(); return { k: 'list', items: this.args(']'), line: t.line }; }
    if (t.type === 'p' && t.value === '{') {
      this.next(); const fields = [];
      this.skipFB();
      while (!this.is('p', '}')) {
        let key;
        if (this.is('id')) key = this.next().value; else if (this.is('str')) key = this.next().value; else this.err('expected a field name');
        this.eat('p', '=');
        fields.push([key, this.expr()]);
        if (this.is('p', ';')) this.err('Write one field per line between braces.');
        if (this.is('FB')) { this.skipFB(); continue; }
        if (!this.is('p', '}')) this.err('Write one field per line between braces.');
      }
      this.next();
      return { k: 'rec', fields, line: t.line };
    }
    if (t.type === 'num') { this.next(); return { k: 'num', v: t.value, line: t.line }; }
    if (t.type === 'str') { this.next(); return { k: 'str', v: t.value, line: t.line }; }
    if (t.type === 'fstr') {
      this.next();
      const parts = t.value.map((p) => (p.text !== undefined ? p : { e: parseExprText(p.expr, this.file, t.line) }));
      return { k: 'fstr', parts, line: t.line };
    }
    if (t.type === 'kw' && (t.value === 'true' || t.value === 'false')) { this.next(); return { k: 'bool', v: t.value === 'true', line: t.line }; }
    if (t.type === 'kw' && t.value === 'null') { this.next(); return { k: 'null', line: t.line }; }
    if (t.type === 'id') {
      const parts = [this.next().value];
      while (this.is('p', '.')) { this.next(); parts.push(this.eat('id', undefined, 'field name').value); }
      if (this.is('p', '(')) { this.next(); return { k: 'call', name: parts.join('.'), args: this.args(')'), line: t.line }; }
      return { k: 'path', parts, line: t.line };
    }
    if (t.type === 'NL' || t.type === 'FB') this.err('expected an expression before the end of the line');
    this.err('expected source name');
  }
}

function parseExprText(text, file, line) {
  const { toks } = lex(text, file, true);
  for (const token of toks) token.line = line;
  const parser = new Parser(toks, file, []);
  const expression = parser.expr();
  if (!parser.is('EOF')) throw new EncError(`unexpected source tail in interpolation {${text}}`, file, line);
  return expression;
}

function parseRel(src, file = 'application.rel') {
  const facts = [];
  const lines = src.replace(/\r\n?/g, '\n').split('\n');
  for (const [index, raw] of lines.entries()) {
    const line = raw.trim();
    if (!line || line.startsWith('#')) continue;
    let fact;
    if (line.startsWith('(') && line.endsWith(')')) {
      try {
        fact = JSON.parse(`[${line.slice(1, -1)}]`);
      } catch {
        // Malformed tuples use the same source diagnostic as a wrong arity.
      }
    }
    if (!Array.isArray(fact) || fact.length !== 3 || fact.some((atom) => typeof atom !== 'string')) {
      throw new EncError(`A REL fact is three quoted strings in parentheses near ${line}`, file, index + 1);
    }
    facts.push(fact);
  }
  return facts;
}

// Operations available to this application's Encounter execution profile.
const builtins = new Set([
  'add', 'and', 'append', 'at', 'concat', 'count', 'distinct', 'eq', 'if', 'includes',
  'isArray', 'list', 'not', 'or', 'raise', 'range',
]);
const mathArity = new Map(Object.entries({
  sin: 1, cos: 1, tan: 1, asin: 1, acos: 1, atan: 1, atan2: 2, sqrt: 1, pow: 2, exp: 1,
  log: 1, abs: 1, sign: 1, floor: 1, ceil: 1, fract: 1, min: 2, max: 2, clamp: 3,
  mix: 3, smooth: 3, step: 2, hash: 1, pi: 0,
}));
const identity = (value) => value;
const unroundedMath = new Set(['abs', 'sign', 'floor', 'ceil']);
const calculationOperators = new Set(['*', '/', '%']);

function calculateMath(name, args, round) {
  const [a, b, c] = args;
  if (unroundedMath.has(name)) return Math[name](a);
  switch (name) {
    case 'fract': return round(a - Math.floor(a));
    case 'min': return Math.min(a, b);
    case 'max': return Math.max(a, b);
    case 'clamp': return Math.min(Math.max(a, b), c);
    case 'mix': return round(a + round(round(b - a) * c));
    case 'smooth': {
      const position = Math.min(Math.max(round(round(c - a) / round(b - a)), 0), 1);
      return round(round(position * position) * round(3 - round(2 * position)));
    }
    case 'step': return b < a ? 0 : 1;
    case 'hash': return modelFingerprint(a);
    case 'pi': return round(Math.PI);
    default:
      if (mathArity.has(name)) return round(Math[name](...args));
      throw new Error('unknown math.' + name);
  }
}

// Preserve numeric fingerprints used in the simulation.
function modelFingerprint(value) {
  let mixed = Math.floor(Math.fround(Math.fround(value) * 1024)) | 0;
  mixed ^= mixed >>> 16;
  mixed = Math.imul(mixed, 0x7feb352d);
  mixed ^= mixed >>> 15;
  mixed = Math.imul(mixed, 0x846ca68b);
  mixed ^= mixed >>> 16;
  return (mixed >>> 8) / 16777216;
}

function* syntaxNodes(node) {
  if (!node || typeof node !== 'object') return;
  if (node.k && node.k !== 'call') yield node;
  for (const child of Object.values(node)) yield* syntaxNodes(child);
  if (node.k === 'call') yield node;
}

class Program {
  constructor(modules, facts) {
    this.modules = modules;
    this.procs = new Map();
    this.grants = new Set();
    this.declaredModules = new Set();
    for (const [subject, predicate, object] of facts) {
      if (subject !== 'application') continue;
      if (predicate === 'grant') this.grants.add(object);
      if (predicate === 'module') this.declaredModules.add(object);
      if (predicate === 'stateProfile' && this.stateProfile === undefined) this.stateProfile = object;
    }

    for (const module of modules) {
      for (const process of module.procs) {
        if (this.procs.has(process.name)) {
          throw new EncError(`process ${process.name} is declared twice`, module.file, process.line);
        }
        this.procs.set(process.name, process);
      }
    }
  }

  admit() {
    const errors = [];
    const reportDeclaration = (message) => errors.push(new EncError(message, 'application.rel'));
    if (!this.stateProfile) reportDeclaration('application.rel needs a stateProfile fact');
    for (const module of this.modules) {
      if (!this.declaredModules.has(module.file)) {
        reportDeclaration(`module ${module.file} is not declared in application.rel`);
      }
    }

    for (const process of this.procs.values()) {
      for (const node of syntaxNodes(process.body)) {
        const report = (message) => errors.push(sourceError(process, node, message));
        const requireGrant = (grant) => {
          if (!this.grants.has(grant)) report(`port not granted: ${grant}`);
        };
        if (node.k === 'port') requireGrant(node.port);
        if (node.k === 'bin' && calculationOperators.has(node.op)) requireGrant('number.calculate');
        if (node.k !== 'call') continue;

        const { name, args } = node;
        if (name.startsWith('math.')) {
          const arity = mathArity.get(name.slice(5));
          if (arity === undefined) report(`unknown intrinsic ${name}`);
          else if (arity !== args.length) report(`${name} takes ${arity} argument${arity === 1 ? '' : 's'}`);
          requireGrant('math.pure');
        } else if (builtins.has(name)) {
          if (name === 'if' && args.length !== 3) report('if takes three arguments: if(condition, yes, no)');
          if (name === 'at' && args.length !== 2) report('at takes two arguments: at(collection, key)');
        } else if (this.procs.has(name)) {
          requireGrant('kernel.invoke');
          if (args.length !== 1) report(`Declared processes take one input value: ${name}`);
        } else {
          report(`${process.name}: unknown process ${name}`);
        }
      }
    }
    return errors;
  }

  run(name, input, options = {}) {
    const process = this.procs.get(name);
    if (!process) throw new EncError(`unknown process ${name}`);
    return new Execution(this, options).call(process, input);
  }
}

class Scope {
  constructor(parent = null) {
    this.parent = parent;
    this.bindings = new Map();
  }

  has(name) {
    return this.bindings.has(name) || Boolean(this.parent?.has(name));
  }

  get(name) {
    if (this.bindings.has(name)) return this.bindings.get(name);
    return this.parent?.get(name);
  }

  set(name, value) {
    this.bindings.set(name, value);
  }
}

class Execution {
  constructor(program, options) {
    this.program = program;
    this.remaining = options.budget ?? 400000;
    this.round = options.f32 ? Math.fround : identity;
    this.depth = 0;
  }

  call(process, input) {
    if (this.depth >= 64) {
      throw sourceError(process, process, `process call depth exceeded in ${process.name}`);
    }
    const scope = new Scope();
    scope.set('eventInput', input);
    this.depth += 1;
    try {
      this.runBody(process.body, scope, process);
    } finally {
      this.depth -= 1;
    }
    if (!scope.has('result')) {
      throw sourceError(process, process, `${process.name}: process produced no result binding`);
    }
    return scope.get('result');
  }

  runBody(body, scope, process) {
    for (const statement of body) this.runStatement(statement, scope, process);
  }

  runStatement(statement, scope, process) {
    const { k: kind, name, body, item } = statement;
    const value = (expression, local = scope) => this.evaluate(expression, local, process);
    this.remaining -= 1;
    if (this.remaining < 0) throw sourceError(process, statement, 'execution budget exhausted');

    switch (kind) {
      case 'let':
        scope.set(name, value(statement.e));
        return;
      case 'port': {
        const { port, arg, tail } = statement;
        this.requireGrant(port, process, statement);
        const result = this.callPort(port, value(arg), process, statement);
        scope.set(name, tail ? this.operator(tail.op, result, value(tail.b), process, statement) : result);
        return;
      }
      case 'fold': {
        const items = value(statement.src);
        if (!Array.isArray(items)) throw sourceError(process, statement, `${process.name}: fold expects a list`);
        let accumulator = value(statement.init);
        for (const element of items) {
          const local = new Scope(scope);
          local.set(item, element);
          local.set(statement.acc, accumulator);
          this.runBody(body, local, process);
          accumulator = value(statement.yieldExpr, local);
        }
        scope.set(name, accumulator);
        return;
      }
      case 'when':
        if (truthy(value(statement.cond))) this.runBody(body, scope, process);
        return;
      case 'each': {
        const items = value(statement.src);
        if (!Array.isArray(items)) throw sourceError(process, statement, `${process.name}: each expects a list`);
        for (const element of items) {
          const local = new Scope(scope);
          local.set(item, element);
          this.runBody(body, local, process);
        }
        return;
      }
      case 'try':
        try {
          this.runBody(body, scope, process);
        } catch (error) {
          if (!(error instanceof EncError) || /budget/.test(error.message)) throw error;
          scope.set(statement.fault, { message: error.raised ?? error.message });
          this.runBody(statement.handler, scope, process);
        }
        return;
      case 'assert':
        if (!truthy(value(statement.cond))) throw raisedError(process, statement, value(statement.msg));
        return;
    }
  }

  requireGrant(grant, process, node) {
    if (!this.program.grants.has(grant)) {
      throw sourceError(process, node, `port not granted: ${grant}`);
    }
  }

  callPort(name, argument, process, node) {
    if (name === 'number.calculate') {
      const operation = {
        add: (a, b) => a + b,
        subtract: (a, b) => a - b,
        multiply: (a, b) => a * b,
        divide: (a, b) => a / b,
      }[argument.operation];
      if (!operation) {
        throw sourceError(process, node, `number.calculate: unknown operation ${argument.operation}`);
      }
      return (argument.values || []).reduce(operation);
    }
    if (name === 'text.trim') return String(argument.value).trim();
    throw sourceError(process, node, `the host does not support port ${name}`);
  }

  operator(operator, left, right, process, node) {
    switch (operator) {
      case '==': return equal(left, right);
      case '!=': return !equal(left, right);
      case '<': return left < right;
      case '<=': return left <= right;
      case '>': return left > right;
      case '>=': return left >= right;
    }
    if (operator === '+' && (typeof left === 'string' || typeof right === 'string')) {
      return String(left) + String(right);
    }
    if (typeof left !== 'number' || typeof right !== 'number') {
      throw sourceError(process, node, `${process.name}: ${operator} expects numbers`);
    }
    const round = this.round;
    switch (operator) {
      case '+': return round(left + right);
      case '-': return round(left - right);
      case '*': return round(left * right);
      case '/':
        if (right === 0) throw sourceError(process, node, `${process.name}: division by zero`);
        return round(left / right);
      case '%': return round(left - round(right * Math.trunc(round(left / right))));
    }
  }

  evaluate(expression, scope, process) {
    const value = (child) => this.evaluate(child, scope, process);
    switch (expression.k) {
      case 'num': return this.round(expression.v);
      case 'str':
      case 'bool': return expression.v;
      case 'null': return null;
      case 'group': return value(expression.e);
      case 'list': return expression.items.map(value);
      case 'rec': {
        const record = {};
        for (const [key, child] of expression.fields) record[key] = value(child);
        return record;
      }
      case 'fstr':
        return expression.parts.map((part) => part.text ?? format(value(part.e))).join('');
      case 'bin':
        return this.operator(expression.op, value(expression.a), value(expression.b), process, expression);
      case 'path': {
        const [binding, ...fields] = expression.parts;
        if (!scope.has(binding)) {
          throw sourceError(process, expression, `${process.name}: unknown binding ${binding}`);
        }
        let result = scope.get(binding);
        for (const field of fields) result = result?.[field];
        return result;
      }
      case 'call': {
        const { name, args } = expression;
        if (name.startsWith('math.')) {
          this.requireGrant('math.pure', process, expression);
          return calculateMath(name.slice(5), args.map(value), this.round);
        }
        const target = this.program.procs.get(name);
        if (target) {
          this.requireGrant('kernel.invoke', process, expression);
          return this.call(target, value(args[0]));
        }
        return this.builtin(expression, value, process);
      }
    }
    throw sourceError(process, expression, `cannot evaluate ${expression.k}`);
  }

  builtin(expression, evaluate, process) {
    const { name, args } = expression;
    const all = () => args.map(evaluate);
    switch (name) {
      case 'if': return evaluate(truthy(evaluate(args[0])) ? args[1] : args[2]);
      case 'not': return !truthy(evaluate(args[0]));
      case 'add': return all().reduce((sum, item) => this.round(sum + item), 0);
      case 'and': return all().every(truthy);
      case 'or': return all().find(truthy) ?? null;
      case 'eq': {
        const values = all();
        return values.every((item) => equal(item, values[0]));
      }
      case 'at': {
        const [collection, index] = all();
        if ((Array.isArray(collection) || typeof collection === 'string') &&
            (!Number.isInteger(index) || index < 0)) {
          throw sourceError(process, expression, `${process.name}: at expects a zero-based nonnegative integer index`);
        }
        return collection?.[index];
      }
      case 'count': {
        const collection = evaluate(args[0]);
        if (Array.isArray(collection) || typeof collection === 'string') return collection.length;
        return collection && typeof collection === 'object' ? Object.keys(collection).length : 0;
      }
      case 'concat': return all().map(format).join('');
      case 'list': return all();
      case 'append': {
        const [collection, ...items] = all();
        return [...collection, ...items];
      }
      case 'includes': {
        const [collection, item] = all();
        return collection.some((element) => equal(element, item));
      }
      case 'isArray': return Array.isArray(evaluate(args[0]));
      case 'distinct': {
        const collection = evaluate(args[0]);
        return collection.filter((item, index) => collection.findIndex((other) => equal(item, other)) === index);
      }
      case 'range': {
        const length = evaluate(args[0]);
        if (!Number.isInteger(length) || length < 0 || length > 20000) {
          throw sourceError(process, expression, `${process.name}: range end must be a nonnegative integer up to 20,000`);
        }
        return Array.from({ length }, (_, index) => index + 1);
      }
      case 'raise': throw raisedError(process, expression, evaluate(args[0]));
    }
    throw sourceError(process, expression, `${process.name}: unknown built-in ${name}`);
  }
}

function sourceError(process, node, message) {
  return new EncError(message, process.file, node.line);
}

function raisedError(process, node, message) {
  const error = sourceError(process, node, String(message));
  error.raised = message;
  return error;
}

function truthy(value) {
  return !(value === false || value === null || value === undefined || value === 0 || value === '');
}

function equal(left, right) {
  if (left === right) return true;
  if (typeof left !== typeof right || left == null || right == null) return (left ?? null) === (right ?? null);
  if (Array.isArray(left)) {
    return Array.isArray(right) && left.length === right.length && left.every((item, index) => equal(item, right[index]));
  }
  if (typeof left === 'object') {
    const keys = Object.keys(left);
    return keys.length === Object.keys(right).length && keys.every((key) => equal(left[key], right[key]));
  }
  return false;
}

function format(value) {
  if (typeof value === 'number') return Number.isInteger(value) ? String(value) : String(+value.toPrecision(6));
  if (value == null) return 'null';
  if (typeof value === 'object') return JSON.stringify(value);
  return String(value);
}

export { parseModule, parseRel, Program };
