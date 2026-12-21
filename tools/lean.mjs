// Build the Lean proofs, run the axiom audit, and record the result as positive facts in lean/audit.rel.
// Usage: node tools/lean.mjs [--check]   (needs `lean` on PATH or LEAN=/path/to/lean)
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { execFileSync, spawnSync } from 'node:child_process';
import assert from 'node:assert/strict';
import { fileURLToPath } from 'node:url';
import { checkFrontierParity } from './frontier-parity.mjs';
import { checkCareParity } from './care-parity.mjs';

const repo = fileURLToPath(new URL('..', import.meta.url));
const dir = path.join(repo, 'lean');
const lean = process.env.LEAN || 'lean';
const ORDER = ['Formation', 'Frontier', 'Covenant', 'Forgiveness', 'Care', 'Sharing', 'Addressability', 'BindingLifecycle', 'SemanticTrace', 'Retention', 'CollectionAdapters', 'SerializerReview'];

let version;
try { version = execFileSync(lean, ['--version'], { encoding: 'utf8' }).trim(); }
catch (error) {
  if (error.code !== 'ENOENT') throw error;
  console.log('lean: not installed (lean/audit.rel is the last recorded audit)');
  process.exit(2);
}

for (const f of ORDER) {
  const src = fs.readFileSync(path.join(dir, `${f}.lean`), 'utf8');
  if (/\bsorry\b/.test(src)) { console.log(`lean: ${f}.lean contains sorry`); process.exit(1); }
  if (/^axiom\s/m.test(src)) { console.log(`lean: ${f}.lean declares an axiom`); process.exit(1); }
}
const libdir = execFileSync(lean, ['--print-libdir'], { encoding: 'utf8' }).trim();
const tmp = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), 'hope-is-here-lean-'));
const env = { ...process.env, LEAN_PATH: [tmp, libdir].join(path.delimiter) };
let out;
let frontierCases;
let careCases;
let sharingCases;
let albumAccessCases;
let addressabilityCases;
let lifecycleCases;
let traceCases;
let retentionCases;
let collectionCases;
let reviewCases;
try {
  for (const f of ORDER) {
    execFileSync(lean, ['-o', path.join(tmp, `${f}.olean`), path.join(dir, `${f}.lean`)], { env });
  }
  out = execFileSync(lean, [path.join(dir, 'Audit.lean')], { encoding: 'utf8', env });
  const rows = execFileSync(lean, ['--run', path.join(dir, 'FrontierParity.lean')], { encoding: 'utf8', env });
  frontierCases = checkFrontierParity(repo, rows);
  const helpRows = execFileSync(lean, ['--run', path.join(dir, 'CareParity.lean')], { encoding: 'utf8', env });
  careCases = checkCareParity(repo, helpRows);
  const albumRows = execFileSync(lean, ['--run', path.join(dir, 'SharingParity.lean')], { encoding: 'utf8', env });
  const rowsByAlbum = albumRows.trim().split(/\r?\n/);
  const albumCases = rowsByAlbum.filter((row) => !row.startsWith('access,')).map((row) => {
    const [choice, permission, record, expected] = row.split(',');
    return { choice, permission, record, expected };
  });
  assert.equal(albumCases.length, 256);
  assert.equal(new Set(albumCases.map(({ choice, permission, record }) => `${choice},${permission},${record}`)).size, albumCases.length);
  const albumInputs = albumCases.map(({ choice, permission, record }) => ({ choice, permission, record }));
  const albumRun = spawnSync(process.execPath, [
    'encounter/run.mjs', 'fixture.photoAlbumMatrix', JSON.stringify({ cases: albumInputs }),
  ], { cwd: repo, encoding: 'utf8' });
  if (albumRun.status !== 0) throw new Error(albumRun.error?.message || albumRun.stderr || albumRun.stdout);
  const albumOutput = albumRun.stdout;
  const albumDecisions = JSON.parse(albumOutput.slice(albumOutput.indexOf('\n') + 1));
  assert.equal(albumDecisions.length, albumCases.length);
  for (const [i, { choice, permission, record, expected }] of albumCases.entries()) {
    const { verdict, audience } = albumDecisions[i];
    if (verdict !== 'share') assert.equal(audience, null);
    const result = verdict === 'share' ? `share:${audience.kind}:${audience.people.join('/')}` : verdict;
    assert.equal(result, expected, `Photo album parity failed for ${choice}, ${permission}, ${record}`);
  }
  sharingCases = albumCases.length;
  const accessRows = rowsByAlbum.filter((row) => row.startsWith('access,')).map((row) => {
    const [, state, audience, viewer, hasLink, actions, action, savedCopy, verdict, copy] = row.split(',');
    return { input: { state, audience, viewer, hasLink, actions, action, savedCopy }, expected: { verdict, savedCopy: copy } };
  });
  assert.equal(accessRows.length, 448);
  assert.equal(new Set(accessRows.map(({ input }) => JSON.stringify(input))).size, accessRows.length);
  for (let offset = 0; offset < accessRows.length; offset += 64) {
    const batch = accessRows.slice(offset, offset + 64);
    const run = spawnSync(process.execPath, [
      'encounter/run.mjs', 'fixture.albumAccessMatrix', JSON.stringify({ cases: batch.map(({ input }) => input) }),
    ], { cwd: repo, encoding: 'utf8' });
    if (run.status !== 0) throw new Error(run.error?.message || run.stderr || run.stdout);
    const decisions = JSON.parse(run.stdout.slice(run.stdout.indexOf('\n') + 1));
    assert.equal(decisions.length, batch.length);
    for (const [i, { input, expected }] of batch.entries()) {
      assert.deepEqual(decisions[i], expected, `Album access disagrees for ${JSON.stringify(input)}`);
    }
  }
  albumAccessCases = accessRows.length;
  const addressRows = execFileSync(lean, ['--run', path.join(dir, 'AddressabilityParity.lean')], { encoding: 'utf8', env });
  const addressRun = runAddressability();
  const addressExpected = addressRows.trim().split(/\r?\n/);
  assert.equal(addressExpected.length, 16);
  assert.deepEqual(addressRun, addressExpected, 'Addressability disagrees between Encounter and Lean');
  addressabilityCases = addressExpected.length;
  const lifecycleRows = execFileSync(lean, ['--run', path.join(dir, 'BindingLifecycleParity.lean')], { encoding: 'utf8', env });
  const lifecycleExpected = lifecycleRows.trim().split(/\r?\n/);
  assert.equal(lifecycleExpected.length, 24);
  assert.deepEqual([true, false].flatMap(cafeLifecycleRows), lifecycleExpected, 'Binding lifecycle disagrees between Encounter and Lean');
  lifecycleCases = lifecycleExpected.length;
  const traceRows = execFileSync(lean, ['--run', path.join(dir, 'SemanticTraceParity.lean')], { encoding: 'utf8', env });
  const traceExpected = traceRows.replace(/\r?\n$/, '').split(/\r?\n/);
  assert.equal(traceExpected.length, 14);
  assert.deepEqual(semanticTraceRows(), traceExpected, 'Semantic trace disagrees between Encounter and Lean');
  traceCases = traceExpected.length;
  const retentionRows = execFileSync(lean, ['--run', path.join(dir, 'RetentionParity.lean')], { encoding: 'utf8', env });
  const retentionExpected = retentionRows.replace(/\r?\n$/, '').split(/\r?\n/);
  assert.equal(retentionExpected.length, 6);
  assert.deepEqual(cafeRetentionRows(), retentionExpected, 'Why-kept paths disagree between Encounter and Lean');
  retentionCases = retentionExpected.length;
  const collectionRows = execFileSync(lean, ['--run', path.join(dir, 'CollectionAdaptersParity.lean')], { encoding: 'utf8', env });
  const collectionExpected = collectionRows.replace(/\r?\n$/, '').split(/\r?\n/);
  assert.equal(collectionExpected.length, 26);
  assert.deepEqual(collectionAdapterRows(), collectionExpected, 'Collection adapters disagree between Encounter and Lean');
  collectionCases = collectionExpected.length;
  const reviewRows = execFileSync(lean, ['--run', path.join(dir, 'SerializerReviewParity.lean')], { encoding: 'utf8', env });
  const reviewExpected = reviewRows.trimEnd().split(/\r?\n/);
  assert.equal(reviewExpected.length, 25);
  assert.deepEqual(serializerReviewRows(), reviewExpected, 'Serializer QA-005 disagrees between Encounter and Lean');
  reviewCases = reviewExpected.length;
} finally {
  for (const f of ORDER) fs.rmSync(path.join(tmp, `${f}.olean`), { force: true });
  fs.rmdirSync(tmp);
}

function runAddressability() {
  const run = spawnSync(process.execPath, ['encounter/run.mjs', 'fixture.addressabilityWalkthrough'], { cwd: repo, encoding: 'utf8' });
  if (run.status !== 0) throw new Error(run.error?.message || run.stderr || run.stdout);
  const { repair, workBoards } = JSON.parse(run.stdout.slice(run.stdout.indexOf('\n') + 1));
  const decisions = repair.map(({ variant, verdict, connection }) => {
    if (verdict !== 'bound') {
      assert.equal(connection, null);
      return `${variant},${verdict}`;
    }
    const { scope, handle, version } = connection.target;
    return [variant, verdict, scope, handle, version, connection.effect].join(',');
  });
  for (const key of ['impact', 'withoutDirect', 'withoutHarborboard', 'retainedByHarborboard', 'retainedByBrowser']) {
    decisions.push([key, ...workBoards[key].map(({ handle }) => handle)].join(','));
  }
  return decisions;
}

function cafeLifecycleRows(coverage) {
  const run = spawnSync(process.execPath, ['encounter/run.mjs', 'fixture.cafeLifecycle', JSON.stringify({ coverage })],
    { cwd: repo, encoding: 'utf8' });
  if (run.status !== 0) throw new Error(run.error?.message || run.stderr || run.stdout);
  const { rows } = JSON.parse(run.stdout.slice(run.stdout.indexOf('\n') + 1));
  return rows.map(({ verdict, state, receipt }) => [coverage, verdict, state.revision, state.binding?.target.version ?? '-',
    state.take ? `${state.take.target.version}:${state.take.active}` : '-', state.available.map(({ version }) => version).join('/'),
    receipt ? `${receipt.command.id}:${receipt.revision}` : '-', state.receipts.map(({ command }) => command.id).join('/')].join(','));
}

function semanticTraceRows() {
  const run = spawnSync(process.execPath, ['encounter/run.mjs', 'fixture.workBoardsTrace'], { cwd: repo, encoding: 'utf8' });
  if (run.status !== 0) throw new Error(run.error?.message || run.stderr || run.stdout);
  const cases = JSON.parse(run.stdout.slice(run.stdout.indexOf('\n') + 1));
  const address = ({ scope, handle, version }) => `${scope}/${handle}@${version}`;
  const encode = (row) => [row.request, row.unit, row.definition, row.basis, row.output, row.source, row.verification, row.checker]
    .map(address).concat(row.rule).join('|');
  return cases.map(({ variant, verdict, forward, reverse }) =>
    [variant, verdict, forward.map(encode).join(';'), reverse.map(encode).join(';')].join('\t'));
}

function cafeRetentionRows() {
  const run = spawnSync(process.execPath, ['encounter/run.mjs', 'fixture.cafeRetention'], { cwd: repo, encoding: 'utf8' });
  if (run.status !== 0) throw new Error(run.error?.message || run.stderr || run.stdout);
  const answers = JSON.parse(run.stdout.slice(run.stdout.indexOf('\n') + 1));
  const coordinate = ({ scope, handle, version }) => `${scope}/${handle}@${version}`;
  return answers.map(({ basis, target, coverage, verdict, witnesses }) => [basis, coordinate(target), coverage, verdict,
    witnesses.map(({ root, steps }) => [root.reason, coordinate(root.version),
      ...steps.map((edge) => `${edge.slot} → ${coordinate(edge.target)}`)].join('|')).join(';')].join('\t'));
}

function collectionAdapterRows() {
  const run = spawnSync(process.execPath, ['encounter/run.mjs', 'fixture.collectionWalkthrough'], { cwd: repo, encoding: 'utf8' });
  if (run.status !== 0) throw new Error(run.error?.message || run.stderr || run.stdout);
  const result = JSON.parse(run.stdout.slice(run.stdout.indexOf('\n') + 1));
  const coordinate = ({ scope, handle, version }) => `${scope}/${handle}@${version}`;
  const projection = (name, { verdict, members }) => [name, verdict, members.map(({ member, ordinal, source }) => [
    coordinate(member), ordinal ?? '-', source.predicate, coordinate(source.subject ?? source.parent),
    coordinate(source.object ?? source.child), coordinate(source.origin), source.order ?? '-',
  ].join('|')).join(';')].join('\t');
  return [
    ...result.fits.flatMap(({ shape, inventory, ordered }) => [projection(`${shape}-inventory`, inventory), projection(`${shape}-ordered`, ordered)]),
    ...['missing-order', 'duplicate-order', 'invalid-order'].map((label, i) => projection(label, result.badOrdinals[i])),
    projection('old-ordered', result.oldOrdered), projection('old-empty', result.oldEmpty), projection('new-empty', result.newEmpty),
    projection('wrong-direction', result.wrongDirection), projection('duplicate-member', result.duplicateMember),
    ...['changedInPlace', 'extension', 'breaking'].map((key) => `${key}\t${result[key]}`),
    ...result.adoptions.map(({ verdict, contract }) => `adoption\t${verdict}\t${contract.version}`),
  ];
}

function serializerReviewRows() {
  const run = spawnSync(process.execPath, ['encounter/run.mjs', 'fixture.serializerReviewWalkthrough'], { cwd: repo, encoding: 'utf8' });
  if (run.status !== 0) throw new Error(run.error?.message || run.stderr || run.stdout);
  const w = JSON.parse(run.stdout.slice(run.stdout.indexOf('\n') + 1));
  const row = (stage, { record, reopened, status, current, reassessment }) =>
    [stage, record.id, reopened, status, record.value, current, reassessment?.id ?? '-'].join('\t');
  const rejected = ['author', 'objector', 'wrong-basis', 'expired', 'conflict', 'missing-evidence', 'wrong-graph'];
  return [
    ['filed', w.filed.verdict], ['wrongFiling', w.wrongFiling], ['corrected', w.corrected.verdict], ['retry', w.retry.verdict],
    ...rejected.map((key, index) => [key, w.rejected[index]]), ['early', w.early], ['wrongOwner', w.wrongOwner],
    ['stale', w.stale], ['harbor', w.harbor], ['reviewRetry', w.reviewRetry.verdict], ['final', w.final.verdict],
  ].map((entry) => entry.join('\t')).concat(w.beforeReview.map((entry) => row('reopened', entry)),
    w.afterReview.map((entry) => row('reviewed', entry)));
}

const facts = [['lean', 'version', (version.match(/version ([\d.]+)/) || [, version])[1]]];
for (const line of out.trim().split('\n')) {
  const m = /^'([\w.]+)' (does not depend on any axioms|depends on axioms: \[(.*)\])$/.exec(line.trim());
  if (!m) { console.log(`lean: unexpected audit line: ${line}`); process.exit(1); }
  facts.push([`lean:${m[1]}`, 'a', 'theorem']);
  if (m[3]) for (const ax of m[3].split(',').map((s) => s.trim())) facts.push([`lean:${m[1]}`, 'restsOn', ax]);
  else facts.push([`lean:${m[1]}`, 'restsOn', 'nothing']);
}
const body = '# Generated by tools/lean.mjs from lean/Audit.lean. Do not edit.\n' + facts.map((f) => `(${f.map((s) => JSON.stringify(s)).join(', ')})`).join('\n') + '\n';
const target = path.join(dir, 'audit.rel');
const n = facts.filter((f) => f[1] === 'a').length;
if (process.argv.includes('--check')) {
  const same = fs.existsSync(target) && fs.readFileSync(target, 'utf8') === body;
  console.log(`lean: ${n} theorems, no sorry, no declared axioms; ${same ? 'matches' : 'DIFFERS FROM'} lean/audit.rel; Frontier agrees with Encounter in ${frontierCases.intake} intake cases and ${frontierCases.replaySteps} steps across ${frontierCases.streams} replay streams; Care agrees in ${careCases} cases; Sharing agrees in ${sharingCases} proposal cases and ${albumAccessCases} access cases; Addressability agrees in ${addressabilityCases} binding and graph checks and ${lifecycleCases} lifecycle steps; Semantic trace agrees in ${traceCases} cases; Retention agrees in ${retentionCases} cases; Collection adapters agree in ${collectionCases} cases; Serializer QA-005 agrees in ${reviewCases} checks`);
  process.exit(same ? 0 : 1);
}
fs.writeFileSync(target, body);
console.log(`lean: ${n} theorems, no sorry, no declared axioms; wrote lean/audit.rel`);
