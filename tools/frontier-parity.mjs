import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import { parseModule, parseRel, Program } from '../encounter/enc.mjs';

export function checkFrontierParity(repo, leanRows) {
  const read = (file) => fs.readFileSync(path.join(repo, 'encounter', file), 'utf8');
  const modules = ['core.encounter', 'modules/frontier.encounter'].map((file) => parseModule(read(file), file));
  const program = new Program(modules, parseRel(read('application.rel')));
  assert.deepEqual(program.admit(), []);
  const rows = leanRows.trim().split(/\r?\n/);
  const intake = rows.filter((row) => row.startsWith('intake,'));
  const replay = rows.filter((row) => row.startsWith('replay,'));
  assert.equal(intake.length + replay.length, rows.length);
  assert.equal(new Set(intake).size, 1536, 'Lean must cover the full intake matrix');
  assert.equal(intake.length, 1536);
  for (const row of intake) {
    const [, kind, type, target, documented, sign, disposition, support] = row.split(',');
    const slot = program.run('frontier.slot', { id: 'claim', kind, deps: ['premise'] });
    const evidence = { slot: target, type, record: documented === 'true' ? 'artifact reference' : ' ', sign: Number(sign) };
    const assessed = program.run('frontier.assess', { slot, evidence });
    assert.deepEqual(
      { kind: assessed.slot.kind, disposition: assessed.disposition, support: assessed.slot.support },
      { kind, disposition, support: Number(support) },
      `Frontier parity failed for ${row}`
    );
  }
  const streams = new Map();
  for (const row of replay) {
    const [, name, kind, record, sign, disposition, support] = row.split(',');
    if (!streams.has(name)) streams.set(name, { kind, events: [], expected: [] });
    const stream = streams.get(name);
    assert.equal(stream.kind, kind);
    stream.events.push({ slot: 'claim', type: 'observation', record, sign: Number(sign) });
    stream.expected.push({ kind, disposition, support: Number(support) });
  }
  assert.equal(streams.size, 12);
  for (const [name, { kind, events, expected }] of streams) {
    assert.equal(events.length, 6);
    const slot = program.run('frontier.slot', { id: 'claim', kind });
    const summarize = ({ disposition, slot }) => ({ kind: slot.kind, disposition, support: slot.support });
    const batch = program.run('frontier.audit', { slots: [slot], evidence: events });
    assert.equal(batch.verdict, 'admit');
    assert.deepEqual(batch.decisions.map(summarize), expected, `Frontier replay parity failed for ${name}`);
    const first = program.run('frontier.audit', { slots: [slot], evidence: events.slice(0, 3) });
    const saved = JSON.parse(JSON.stringify(first.slots));
    const rest = program.run('frontier.audit', { slots: saved, evidence: events.slice(3) });
    assert.deepEqual([...first.decisions, ...rest.decisions], batch.decisions, `Restart changed the audit for ${name}`);
    assert.deepEqual(rest.slots, batch.slots, `Restart changed the snapshot for ${name}`);
  }
  return { intake: intake.length, streams: streams.size, replaySteps: replay.length };
}
