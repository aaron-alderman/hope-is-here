import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import { parseModule, parseRel, Program } from '../encounter/enc.mjs';

export function checkFrontierParity(repo, leanRows) {
  const read = (file) => fs.readFileSync(path.join(repo, 'encounter', file), 'utf8');
  const modules = ['core.encounter', 'modules/frontier.encounter'].map((file) => parseModule(read(file), file));
  const program = new Program(modules, parseRel(read('application.rel')));
  assert.deepEqual(program.admit(), []);
  const rows = leanRows.trim().split('\n');
  assert.equal(new Set(rows).size, 1536, 'Lean must cover the full intake matrix');
  assert.equal(rows.length, 1536);
  for (const row of rows) {
    const [kind, type, target, documented, sign, disposition, support] = row.trim().split(',');
    const slot = program.run('frontier.slot', { id: 'claim', kind, deps: ['premise'] });
    const evidence = { slot: target, type, record: documented === 'true' ? 'artifact reference' : ' ', sign: Number(sign) };
    const assessed = program.run('frontier.assess', { slot, evidence });
    assert.deepEqual(
      { kind: assessed.slot.kind, disposition: assessed.disposition, support: assessed.slot.support },
      { kind, disposition, support: Number(support) },
      `Frontier parity failed for ${row}`
    );
  }
  return rows.length;
}
