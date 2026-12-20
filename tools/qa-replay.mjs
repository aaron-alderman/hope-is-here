// Run the real correction with the shared /2 frontend and compare the release runtime.
// Usage: node tools/qa-replay.mjs COMPILER V047_CHECKOUT V048_CHECKOUT
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseRel } from '../encounter/enc.mjs';

const repo = fileURLToPath(new URL('../', import.meta.url));
const qa = 'encounter/qa/';
const inputFiles = [qa + 'application.rel', qa + 'replay.encounter', qa + 'replay.rel',
  'encounter/core.encounter', 'encounter/modules/frontier.encounter', 'tools/qa-replay.mjs'];
const versions = ['v0.4.7', 'v0.4.8', 'v0.4.12 baseline'];
const read = (root, file) => fs.readFileSync(path.join(root, file), 'utf8');
const digest = (text) => createHash('sha256').update(text).digest('hex');
const lookup = (facts, subject, predicate) => {
  const matches = facts.filter(([s, p]) => s === subject && p === predicate);
  assert.equal(matches.length, 1, `Expected one ${subject}/${predicate}`);
  return matches[0][2];
};

export function readQaReplay() {
  const receipt = parseRel(read(repo, qa + 'replay-result.rel'));
  const inputs = parseRel(read(repo, qa + 'replay.rel'));
  for (const file of inputFiles) {
    assert.equal(lookup(receipt, file, 'sha256'), digest(read(repo, file)), `Stale QA replay input ${file}`);
  }
  const rows = versions.map((version) => {
    const tallies = lookup(receipt, version, 'tallies');
    const decisions = lookup(receipt, version, 'decisions');
    assert.equal(tallies, lookup(inputs, version, 'expected-tallies'));
    assert.equal(decisions, lookup(inputs, version, 'expected-decisions'));
    return { version, tallies, decisions };
  });
  const oldSnapshot = lookup(receipt, 'old-snapshot', 'decision');
  assert.equal(oldSnapshot, lookup(inputs, 'old-snapshot', 'expected'));
  return { rows, oldSnapshot };
}

// The release interpreter appends one item. The shared frontend appends a list.
// Lower only the known call shapes in core and frontier, and refuse new shapes.
function sharedLists(source) {
  const item = /append\(([^,\n]+), (\{[\s\S]*?\n\s*\}|or\(e\.evidence, "none"\)|[\w.]+)\)/g;
  assert.equal([...source.matchAll(item)].length, [...source.matchAll(/\bappend\(/g)].length,
    'An append call needs an explicit translation');
  return source.replace(item, 'append($1, [$2])');
}

function execute(binary, args, cwd) {
  const run = spawnSync(binary, args, { cwd, encoding: 'utf8', timeout: 60000 });
  if (run.status !== 0) throw new Error(run.error?.message || run.stderr || run.stdout);
  return run.stdout;
}

function capture() {
  const [compiler, old, fixed] = process.argv.slice(2).map((entry) => path.resolve(entry));
  assert.ok(compiler && old && fixed, 'Supply a shared compiler and the v0.4.7 and v0.4.8 checkouts');
  const inputs = parseRel(read(repo, qa + 'replay.rel'));
  const get = (subject, key) => lookup(inputs, subject, key);
  const slot = { id: get('slot', 'id'), kind: get('slot', 'kind'), support: Number(get('slot', 'support')) };
  const observation = { slot: slot.id, type: get('observation', 'type'), record: get('observation', 'record'),
    sign: Number(get('observation', 'sign')) };
  const evidence = Array.from({ length: Number(get('replay', 'submissions')) }, () => observation);
  const oldSlot = { ...slot, support: Number(get('old-snapshot', 'support')) };
  const receipt = inputFiles.map((file) => [file, 'sha256', digest(read(repo, file))]);
  receipt.push(['shared-compiler', 'sha256', digest(fs.readFileSync(compiler))]);
  const tempRoot = fs.realpathSync(os.tmpdir());
  const temp = fs.mkdtempSync(path.join(tempRoot, 'hope-qa-'));
  assert.equal(path.dirname(fs.realpathSync(temp)), tempRoot);
  try {
    for (const [index, root] of [old, fixed, repo].entries()) {
      const stage = path.join(temp, String(index));
      fs.mkdirSync(stage);
      for (const name of ['replay.rel', 'replay.encounter']) {
        fs.copyFileSync(path.join(repo, qa, name), path.join(stage, name));
      }
      const declaration = read(repo, qa + 'application.rel');
      const dataPin = JSON.stringify(digest(read(repo, qa + 'replay.rel')));
      fs.writeFileSync(path.join(stage, 'application.rel'), declaration +
        `\n("data.replay", "sha256", ${dataPin})\n`);
      for (const [from, to] of inputFiles.slice(3, 5).map((file) => [file, path.basename(file)])) {
        const source = read(root, from);
        receipt.push([versions[index] + '/' + from, 'sha256', digest(source)]);
        fs.writeFileSync(path.join(stage, to), sharedLists(source));
      }
      const run = JSON.parse(execute(compiler, ['run', '--declaration', stage, 'application.rel'], repo));
      const legacy = (slots, events) => {
        const text = execute(process.execPath,
          ['encounter/run.mjs', 'frontier.audit', JSON.stringify({ slots, evidence: events })], root);
        return JSON.parse(text.slice(text.indexOf('\n') + 1));
      };
      const summary = ({ slots, decisions }) => ({
        final: slots[0].support,
        kind: slots[0].kind,
        tallies: decisions.map((d) => d.slot?.support ?? null),
        dispositions: decisions.map((d) => d.disposition),
        submissions: decisions.map((d) => d.submission),
      });
      const observed = summary(run.replay);
      assert.deepEqual(observed, summary(legacy([slot], evidence)));
      assert.deepEqual(observed.submissions, evidence);
      assert.equal(observed.kind, slot.kind);
      assert.equal(observed.final, observed.tallies.at(-1));
      const tallies = observed.tallies.join(',');
      const decisions = observed.dispositions.join(',');
      const version = versions[index];
      assert.equal(tallies, get(version, 'expected-tallies'));
      assert.equal(decisions, get(version, 'expected-decisions'));
      receipt.push([version, 'tallies', tallies], [version, 'decisions', decisions]);
      if (index > 0) {
        const legacySnapshot = legacy([oldSlot], [observation]);
        assert.deepEqual(summary(run.oldSnapshot), summary(legacySnapshot));
        assert.equal(run.oldSnapshot.verdict, 'refuse');
        const decision = run.oldSnapshot.decisions[0].disposition;
        assert.equal(decision, get('old-snapshot', 'expected'));
        if (index === versions.length - 1) receipt.push(['old-snapshot', 'decision', decision]);
      }
      console.log(`${version}: ${tallies} · ${decisions}`);
    }
  } finally {
    fs.rmSync(temp, { recursive: true, force: true });
  }
  fs.writeFileSync(path.join(repo, qa, 'replay-result.rel'), receipt.map((fact) =>
    `(${fact.map((value) => JSON.stringify(value)).join(', ')})`).join('\n') + '\n');
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) capture();
