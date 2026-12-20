import fs from 'node:fs';
import path from 'node:path';
import { parseXml } from './xml.mjs';

export const theorySources = [
  'theory/theory.xml',
  'theory/authoring.xml',
  'theory/applications.xml',
  'theory/proofs.xml',
  'theory/programme.xml',
  'theory/records.xml',
  'theory/provenance.xml',
  'theory/walkthrough.xml',
  'theory/evidence.xml',
  'theory/journeys.xml',
  'theory/entry-points.xml',
];

export function readTheory(repo) {
  const [theory, ...supplements] = theorySources.map((file) =>
    parseXml(fs.readFileSync(path.join(repo, file), 'utf8'), file));
  if (theory.tag !== 'theory') throw new Error(`${theory.file}: expected <theory>`);
  for (const part of supplements) {
    if (part.tag !== 'supplement' || Object.keys(part.attrs).length || part.text.trim()) {
      throw new Error(`${part.file}: expected <supplement> containing theory declarations`);
    }
    theory.children.push(...part.children);
  }
  return theory;
}
