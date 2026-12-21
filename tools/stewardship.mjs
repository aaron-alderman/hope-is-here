// Gather evidence for the Encounter application. It makes the release decision.
import fs from 'node:fs';
import path from 'node:path';
import { createHash } from 'node:crypto';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parseRel } from '../encounter/enc.mjs';
import { readSourceFiles, sourceCatalogueMatches } from './source.mjs';
import { theorySources } from './theory.mjs';
import { publicationSources } from './publication.mjs';

const repo = fileURLToPath(new URL('..', import.meta.url));
const read = (file) => fs.readFileSync(path.join(repo, file));
const readText = (file) => read(file).toString('utf8');
const sha256 = (file) => createHash('sha256').update(read(file)).digest('hex');
const application = parseRel(readText('encounter/application.rel'));
const notices = 'legal/publication.xml';
const ledger = 'encounter/stewardship.rel';
const records = parseRel(readText(ledger), ledger);
const sources = readSourceFiles(repo);
const bundled = new Map(sources.map(({ path, text }) => [path, text]));

const canonicalTerms = new Map([
  [notices, '30b8119ef38cb15b3c19e9125b4d433539b58b8658186d4394ea76ed0d21fdba'],
  ['docs/fonts/Allura-OFL.txt', 'c8cb4c94a558b6cb82ac5dc981a73a0b8aee35a5c52c8a7832fc0280c289ad49'],
  ['docs/fonts/Cinzel-OFL.txt', 'f2b3029aba64c378bf0963b62945eee15e564fe4330b934c8f2eb058282b5e83'],
  ['legal/third-party/CC-BY-SA-4.0.txt', '33e4ab0c3f8d238c2e6d237db887c15659ed566df25f3f7425a8adca02dcfe39'],
  ['legal/third-party/GPL-3.0-or-later.txt', 'e57f1c320b8cf8798a7d2ff83a6f9e06a33a03585f6e065fea97f1d86db84052'],
]);
const requiredSources = [
  ...theorySources, ...publicationSources, 'theory/theory.rel', 'theory/links.rel',
  'encounter/application.rel', 'encounter/enc.mjs', 'encounter/run.mjs', ledger,
  'lean/Audit.lean', 'lean/FrontierParity.lean', 'lean/CareParity.lean', 'lean/Sharing.lean', 'lean/SharingParity.lean', 'lean/audit.rel', 'lean-toolchain',
  'tools/frontier-parity.mjs', 'tools/care-parity.mjs',
  'tools/site.mjs', 'tools/source.mjs', 'tools/publication.mjs', 'tools/stewardship.mjs', 'tools/theory.mjs', 'tools/verify.mjs',
  '.github/workflows/pages.yml',
  ...application.filter(([s, p]) => s === 'application' && p === 'module')
    .map(([, , module]) => `encounter/${module}`),
];

function one(subject, predicate) {
  const matches = records.filter(([s, p]) => s === subject && p === predicate);
  return matches.length === 1 ? matches[0][2] : undefined;
}

function admitted(subject, files) {
  const evidence = one(subject, 'rights-evidence');
  return one(subject, 'release-rights') === 'admitted'
    && Boolean(evidence?.trim() && bundled.get(notices)?.includes(evidence))
    && files.every((file) => fs.existsSync(path.join(repo, file)) && one(file, 'sha256') === sha256(file));
}

const evidence = {
  sourceAvailable: requiredSources.every((file) => bundled.get(file)?.trim())
    && fs.existsSync(path.join(repo, 'docs/source.html'))
    && sourceCatalogueMatches(repo, sources, readText('docs/source.html')),
  termsAvailable: Boolean(bundled.get(notices)?.trim())
    && [...canonicalTerms].every(([file, digest]) => bundled.has(file) && sha256(file) === digest),
  runtimeRights: admitted('encounter-runtime', ['encounter/enc.mjs']),
  artworkRights: admitted('artwork', ['docs/hero.jpg', 'docs/social.jpg']),
};

const release = process.argv.includes('--release');
const predicate = release ? 'stewardship-release' : 'stewardship-package';
const entries = application.filter(([s, p]) => s === 'application' && p === predicate);
if (entries.length !== 1) throw new Error(`Exactly one application ${predicate} entry is required`);
const result = spawnSync(process.execPath, [
  'encounter/run.mjs', entries[0][2], JSON.stringify(evidence),
], { cwd: repo, encoding: 'utf8' });
if (result.status !== 0) {
  console.error(result.error?.message || result.stderr || result.stdout);
  process.exit(1);
}
const verdict = JSON.parse(result.stdout.slice(result.stdout.indexOf('\n') + 1));
console.log(`stewardship ${release ? 'release' : 'package'}: ${verdict.verdict}`
  + (verdict.refused.length ? ` | ${verdict.refused.join(' | ')}` : ''));
process.exit(verdict.verdict === 'admit' ? 0 : 1);
