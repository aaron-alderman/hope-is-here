import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import { parseModule, parseRel, Program } from '../encounter/enc.mjs';

export function checkCareParity(repo, leanRows) {
  const read = (file) => fs.readFileSync(path.join(repo, 'encounter', file), 'utf8');
  const modules = ['core.encounter', 'modules/trust.encounter', 'modules/care.encounter']
    .map((file) => parseModule(read(file), file));
  const program = new Program(modules, parseRel(read('application.rel')));
  assert.deepEqual(program.admit(), []);
  const rows = leanRows.trim().split(/\r?\n/);
  const inputs = rows.map((row) => row.slice(0, row.lastIndexOf(',')));
  assert.equal(rows.length, 1728);
  assert.equal(new Set(inputs).size, rows.length, 'Each care case must have unique inputs');

  for (const row of rows) {
    const [capacity, burden, response, needs, refusal, role, service, agency, permitted] = row.split(',');
    const outcome = program.run('care.responsibleHelp', {
      capacity, burden, response,
      affectedNeedsConsidered: needs === 'true',
      protectedRefusalPreserved: refusal === 'true',
      withinRole: role === 'true',
      servesAffected: service === 'true',
      preservesAgency: agency === 'true',
    });
    assert.equal(outcome.verdict, permitted === 'true' ? 'admit' : 'refuse', `Care parity failed for ${row}`);
  }
  return rows.length;
}
