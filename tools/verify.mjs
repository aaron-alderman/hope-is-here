// Verify the candidate, or require full proof and publication admission with --release.
//   1. theory.xml flattens, twice, to exactly the recorded theory.rel (a fixed point)
//   2. the Encounter map is admitted, layering holds, and every proof assert passes
//   3. the Lean proofs rebuild and the audit matches lean/audit.rel (skipped if Lean is absent)
//   4. the Encounter-built site has intact links and the catalogue matches its source files
//   5. every file matches its SHA-256 in seal.rel
// Usage: node tools/verify.mjs [--release]
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const repo = fileURLToPath(new URL('..', import.meta.url));
const run = (args, cwd = repo) => spawnSync(process.execPath, args, { cwd, encoding: 'utf8' });
const release = process.argv.includes('--release');
let failed = 0;
let skipped = 0;
const step = (name, r, ok = (x) => x.status === 0, allowSkip = false) => {
  const pass = ok(r);
  const skip = !pass && allowSkip && r.status === 2;
  const details = (r.stdout || r.stderr || r.error?.message || '').trim();
  console.log(`${pass ? 'pass' : skip ? 'skip' : 'FAIL'}  ${name}: ${pass || skip ? details.split('\n')[0] : details}`);
  if (skip) skipped++;
  else if (!pass) failed++;
  return r;
};

const a = step('theory.xml -> theory.rel (run 1)', run(['tools/flatten.mjs', '--check']));
const b = step('theory.xml -> theory.rel (run 2)', run(['tools/flatten.mjs', '--check']));
const d1 = (a.stdout.match(/sha256 ([0-9a-f]{64})/) || [])[1], d2 = (b.stdout.match(/sha256 ([0-9a-f]{64})/) || [])[1];
console.log(`${d1 && d1 === d2 ? 'pass' : 'FAIL'}  fixed point: both runs give ${d1 ? d1.slice(0, 16) + '…' : 'nothing'}`);
if (!(d1 && d1 === d2)) failed++;

const enc = run(['run.mjs'], path.join(repo, 'encounter'));
let groups = [];
if (enc.status === 0) groups = Object.values(JSON.parse(enc.stdout.slice(enc.stdout.indexOf('\n') + 1)));
step(`Encounter proof (${groups.length} groups)`, enc, (r) => r.status === 0
  && groups.length > 0 && groups.every((value) => value === true));

step('Lean proofs and audit', run(['tools/lean.mjs', '--check']), undefined, !release);
step('site and application source', run(['tools/site.mjs', '--check']));
step('seal', run(['tools/seal.mjs', '--check']));
step(release ? 'stewardship release admission' : 'stewardship package admission',
  run(['tools/stewardship.mjs', ...(release ? ['--release'] : [])]));

console.log(failed ? `\n${failed} check(s) failed`
  : skipped ? `\nCandidate checks passed with ${skipped} skipped check(s)` : '\nAll checks passed');
process.exit(failed ? 1 : 0);
