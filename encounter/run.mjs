// Parse, admit and run the formation map with the project's Encounter /2 interpreter.
// Usage: node run.mjs [process] [json-input]
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseModule, parseRel, Program } from './enc.mjs';

const root = fileURLToPath(new URL('.', import.meta.url));
const relPath = path.join(root, '../theory/theory.rel');
const rel = parseRel(fs.readFileSync(path.join(root, 'application.rel'), 'utf8'))
  .concat(fs.existsSync(relPath) ? parseRel(fs.readFileSync(relPath, 'utf8'), 'theory/theory.rel') : []);
const files = rel.filter((f) => f[0] === 'application' && f[1] === 'module').map((f) => f[2]);
const mods = files.filter((f) => fs.existsSync(path.join(root, f))).map((f) => parseModule(fs.readFileSync(path.join(root, f), 'utf8'), f));
const P = new Program(mods, rel);
const errs = P.admit();
for (const file of files) {
  if (!fs.existsSync(path.join(root, file))) errs.push({ where: file, message: 'declared module is missing' });
}

// Layering (levels from theory/theory.rel): every module declares a level; a process may call only processes at its own level or below.
const levelOf = Object.fromEntries(rel.filter((f) => f[0] === 'module.level').map((f) => [f[1], f[2] === 'outside' ? 99 : Number(f[2].slice(1))]));
const fileOf = {};
for (const m of mods) for (const p of m.procs) fileOf[p.name] = m.file;
const calls = (node, out) => {
  if (Array.isArray(node)) { node.forEach((n) => calls(n, out)); return out; }
  if (!node || typeof node !== 'object') return out;
  if (node.k === 'call' && fileOf[node.name]) out.push(node);
  for (const v of Object.values(node)) if (v && typeof v === 'object') calls(v, out);
  return out;
};
let edges = 0;
for (const m of mods) {
  if (levelOf[m.file] === undefined) errs.push({ where: m.file, message: 'declares no level in theory/theory.xml' });
  for (const p of m.procs) for (const c of calls(p.body, [])) {
    const from = levelOf[m.file], to = levelOf[fileOf[c.name]];
    edges++;
    if (to > from) errs.push({ where: `${m.file}:${c.line}`, message: `${p.name} (L${from}) calls ${c.name} (L${to}): a lower level may not depend on a higher one` });
  }
}

console.log(`modules ${mods.length}/${files.length}, processes ${P.procs.size}, calls checked ${edges}, admission and layering errors ${errs.length}`);
for (const e of errs) console.log('  ' + e.where + ' ' + e.message);
if (errs.length) process.exit(1);
const [name = (rel.find((f) => f[1] === 'entry') || [])[2], input = '{}'] = process.argv.slice(2);
const out = P.run(name, JSON.parse(input));
console.log(JSON.stringify(out, null, 2));
