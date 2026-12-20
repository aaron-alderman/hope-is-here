// Generate the GitHub Pages app and its inspectable source from the project files.
// Usage: node tools/site.mjs [--check]
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { readTheory } from './theory.mjs';
import { readPublication, renderPublication } from './publication.mjs';
import { readSourceFiles, renderSourceCatalog, sourceHref } from './source.mjs';
import { readQaReplay } from './qa-replay.mjs';
import { readEncounterGuide } from './encounter-guide.mjs';

const repo = fileURLToPath(new URL('..', import.meta.url));
const sourceFiles = readSourceFiles(repo);
const sourceByPath = new Map(sourceFiles.map((file) => [file.path, file]));
const doc = readTheory(repo);
const all = (tag) => doc.children.filter((n) => n.tag === tag);
const encounterProofs = new Map();
for (const { attrs } of all('module')) {
  const modulePath = `encounter/${attrs.file}`;
  const file = sourceByPath.get(modulePath);
  if (!file) throw new Error(`Missing source for Encounter module ${modulePath}`);
  for (const [, name] of file.text.matchAll(/^process\s+([A-Za-z_][\w.]*)\s*:/gm)) {
    encounterProofs.set(name, file.path);
  }
}
const BASE = 'https://aaron-alderman.github.io/hope-is-here/';
const REPO = 'https://github.com/aaron-alderman/hope-is-here';
const esc = (s) => String(s ?? '').replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
const byId = Object.fromEntries(doc.children.filter((n) => n.attrs.id).map((n) => [n.attrs.id, n]));
const glossaryDestination = ({ href, reference }) => href ?? byId[reference].attrs.url;
const renderProse = (value, mentions) => {
  const prose = value.trim().replace(/\s+/g, ' ');
  if (!mentions) return esc(prose);
  const entries = mentions.split(/\s+/).map((id) => byId[id].attrs);
  const destinations = new Map(entries.map((term) => [term.title.toLowerCase(),
    term.definitionFirst === 'true' ? `glossary.html#${term.id}` : glossaryDestination(term)]));
  const alternatives = entries.map(({ title }) => title).sort((a, b) => b.length - a.length).map(RegExp.escape);
  const pattern = new RegExp(`\\b(${alternatives.join('|')})\\b`, 'gi');
  return prose.split(pattern).map((part, i) => i % 2
    ? `<a href="${esc(destinations.get(part.toLowerCase()))}">${esc(part)}</a>` : esc(part)).join('');
};
const text = (n) => renderProse(n.text, n.attrs.mentions);
const paras = (n) => n.children.filter((c) => c.tag === 'p').map((c) => `<p>${renderProse(c.text, n.attrs.mentions)}</p>`).join('');
const badge = (k) => `<span class="kind k-${esc(k)}">${esc(k)}</span>`;
const proofs = (n) => {
  const ps = n.children.filter((c) => c.tag === 'proof');
  if (!ps.length) return '';
  return `<div class="proofs">${ps.map((c) => {
    const [scheme, name] = c.attrs.ref.split(/:(.+)/);
    const file = scheme === 'lean' ? `lean/${name.split('.')[0]}.lean` : encounterProofs.get(name);
    if (!sourceByPath.has(file)) throw new Error(`Missing source for proof reference ${c.attrs.ref}`);
    return `<a class="proof" href="${sourceHref(file)}" title="${esc(c.attrs.ref)}">${scheme === 'lean' ? 'Lean' : 'Encounter'} · ${esc(name.split('.').slice(1).join('.') || name)}</a>`;
  }).join('')}</div>`;
};
const section = (id) => { const s = byId[id]; return s ? `<h2 id="${id}">${esc(s.attrs.title)}</h2>${paras(s)}` : ''; };
const table = (head, rows) => `<div class="table"><table><thead><tr>${head.map((h) => `<th>${esc(h)}</th>`).join('')}</tr></thead><tbody>${rows.map((r) => `<tr>${r.map((c) => `<td>${c}</td>`).join('')}</tr>`).join('')}</tbody></table></div>`;
const walkthroughTable = (heading, head, rows) => `<div class="table walkthrough-table">
<table role="table" aria-labelledby="${esc(heading)}">
<thead role="rowgroup"><tr role="row">${head.map((label) => `<th role="columnheader" scope="col">${esc(label)}</th>`).join('')}</tr></thead>
<tbody role="rowgroup">${rows.map(([title, ...outcomes]) => `<tr role="row">
<th role="rowheader" scope="row">${title}</th>${outcomes.map((value, i) =>
  `<td role="cell"><span class="walkthrough-label" aria-hidden="true">${esc(head[i + 1])}</span>${value}</td>`).join('')}
</tr>`).join('')}</tbody></table></div>`;

function renderCareComparison() {
  const examples = all('careExample');
  const cases = all('careCase');
  const variants = cases.map(({ attrs }) => attrs.variant);
  if (examples.length !== 2 || !cases.length || new Set(variants).size !== variants.length
    || cases.some(({ attrs }) => !['admit', 'refuse'].includes(attrs.expected))) {
    throw new Error('The care comparison needs two examples and unique cases with explicit expected verdicts');
  }
  const input = { examples: examples.map(({ attrs }) => attrs), variants };
  const executed = spawnSync(process.execPath, [
    'encounter/run.mjs', 'fixture.organizationalCareMatrix', JSON.stringify(input),
  ], { cwd: repo, encoding: 'utf8' });
  if (executed.status !== 0) throw new Error(executed.error?.message || executed.stderr || executed.stdout);
  const results = JSON.parse(executed.stdout.slice(executed.stdout.indexOf('\n') + 1));
  if (results.length !== cases.length) throw new Error('Incomplete Encounter care comparison');
  const rows = cases.map((item, index) => {
    const { id, title, expected } = item.attrs;
    const row = results[index];
    if (!Array.isArray(row) || row.length !== examples.length) throw new Error(`Incomplete Encounter results for ${id}`);
    const cells = row.map((outcome, column) => {
      const passed = outcome.verdict === 'admit';
      if (outcome.verdict !== expected || !Array.isArray(outcome.refused) || passed !== (outcome.refused.length === 0)) {
        throw new Error(`Unexpected Encounter result for ${id} and ${examples[column].attrs.id}`);
      }
      return `<td><span class="kind ${passed ? 'k-established' : 'k-obstruction'}">${passed ? 'Pass' : 'Fail'}</span>${
        passed ? '' : `<ul class="care-refusals">${outcome.refused.map((reason) => `<li>${esc(reason)}</li>`).join('')}</ul>`}</td>`;
    });
    return `<tr id="${esc(id)}"><th scope="row"><strong>${esc(title)}</strong><span class="care-note">${text(item)}</span></th>${cells.join('')}</tr>`;
  });
  return `${section('s-care-comparison')}
<div class="table"><table class="care-comparison" aria-labelledby="s-care-comparison">
<thead><tr><th scope="col">Encounter trace</th>${examples.map((example) => `<th scope="col" id="${esc(example.attrs.id)}"><strong>${esc(example.attrs.title)}</strong><span class="care-note">${text(example)}</span></th>`).join('')}</tr></thead>
<tbody>${rows.join('\n')}</tbody></table></div>
<p class="src2"><a href="${sourceHref('theory/proofs.xml')}">Walkthrough XML</a> · <a href="${sourceHref('encounter/test/proof.encounter')}">Encounter fixture</a></p>`;
}

function renderDisputedCareReview() {
  const executed = spawnSync(process.execPath, ['encounter/run.mjs', 'fixture.disputedCareWalkthrough'],
    { cwd: repo, encoding: 'utf8' });
  if (executed.status !== 0) throw new Error(executed.error?.message || executed.stderr || executed.stdout);
  const { before, selfReview, objectionIntake, corrected } = JSON.parse(executed.stdout.slice(executed.stdout.indexOf('\n') + 1));
  if (objectionIntake !== 'pending-verification' || selfReview !== 'refused' || corrected.disposition !== 'corrected') {
    throw new Error('Unexpected disputed care review');
  }

  const { accounts, decisions } = corrected.snapshot;
  const original = decisions.find(({ id }) => id === corrected.current.supersedes);
  if (!original || original.id !== before.decisions[0]?.id || accounts.length !== 2) throw new Error('Incomplete dispute history');
  const names = new Map([[original.id, 'Original finding'],
    ...corrected.dependencies.map(({ record }) => [record.id, record.title])]);
  const rows = corrected.dependencies.map(({ record, status }) => [
    esc(record.title), esc(record.dependsOn.map((id) => names.get(id) ?? id).join(', ') || 'No link to the finding'),
    status === 'reopened' ? 'Reopened for review' : 'Unchanged',
  ]);
  return `${section('s-disputed-care-review')}
<h3>Both accounts stay on the record</h3>
${accounts.map(({ by, account }) => `<p><strong>${esc(by)}.</strong> ${esc(account)}</p>`).join('\n')}
<h3>What changed</h3>
<p><strong>Original finding, retained.</strong> ${esc(original.reason)}</p>
<p><strong>Objection accepted for review.</strong> Riley’s account was attached to the finding. The finding stayed in place while the objection waited for review.</p>
<p><strong>Self-review refused.</strong> Encounter refused ${esc(original.by)}’s attempt to resolve the dispute.</p>
<p><strong>Current finding, recorded by ${esc(corrected.current.by)}.</strong> ${esc(corrected.current.reason)}</p>
<h3>What reopened</h3>
${walkthroughTable('s-disputed-care-review', ['Decision', 'What it depended on', 'After the correction'], rows)}
${section('s-disputed-care-checks')}
${section('s-disputed-care-limits')}
<p class="src2"><a href="evidence-technical.html#proof-disputed-care-correction">See the Encounter checks</a></p>`;
}

function renderQaReplay() {
  const { rows, oldSnapshot } = readQaReplay();
  return `${walkthroughTable('s-qa-correction-replay', ['Release', 'Count after each submission', 'Audit decisions'],
    rows.map(({ version, tallies, decisions }) => [
      esc(version), esc(tallies.split(',').join(' → ')), esc(decisions.split(',').join(', ')),
    ]))}
<p>Old tally without its observation history · <code>${esc(oldSnapshot)}</code></p>
<p class="src2"><a href="${sourceHref('encounter/qa/replay.rel')}">Replay inputs and expected results</a> · <a href="${sourceHref('encounter/qa/replay-result.rel')}">Recorded run</a> · <a href="${sourceHref('tools/qa-replay.mjs')}">Run the replay tool</a></p>`;
}

function renderResponsibleHelp() {
  const cases = all('helpCase');
  const responses = new Map(all('helpResponse').map(({ attrs }) => [attrs.response, attrs.title]));
  const contexts = cases.map(({ attrs }) => ({ capacity: attrs.capacity, burden: attrs.burden }));
  const executed = spawnSync(process.execPath, [
    'encounter/run.mjs', 'fixture.parentChildHelpMatrix',
    JSON.stringify({ contexts, responses: [...responses.keys()] }),
  ], { cwd: repo, encoding: 'utf8' });
  if (executed.status !== 0) throw new Error(executed.error?.message || executed.stderr || executed.stdout);
  const allowed = JSON.parse(executed.stdout.slice(executed.stdout.indexOf('\n') + 1));
  if (allowed.length !== cases.length) throw new Error('Incomplete Encounter responsible-help comparison');
  const rows = cases.map((item, i) => {
    const { title, expected } = item.attrs;
    if (!Array.isArray(allowed[i]) || allowed[i].join(' ') !== expected ||
        allowed[i].some((response) => !responses.has(response))) {
      throw new Error(`Unexpected Encounter responsible-help verdict for ${item.attrs.id}`);
    }
    return [`<strong>${esc(title)}</strong><br>${text(item)}`,
      allowed[i].map((response) => esc(responses.get(response))).join('<br>')];
  });
  return `${section('s-responsible-help')}
${table(['Situation', 'Responses that pass in Encounter'], rows)}
${section('s-responsible-help-checks')}
${section('s-responsible-help-judgement')}
<p class="src2"><a href="evidence.html#proof-responsible-help">What the proofs cover</a> · <a href="${sourceHref('theory/proofs.xml')}">Case XML</a> · <a href="${sourceHref('encounter/modules/care.encounter')}">Encounter rules</a></p>`;
}

function renderChurchAIHelp() {
  const cases = all('churchHelpCase');
  const executed = spawnSync(process.execPath, [
    'encounter/run.mjs', 'fixture.churchAIHelpMatrix',
    JSON.stringify({ cases: cases.map(({ attrs }) => attrs) }),
  ], { cwd: repo, encoding: 'utf8' });
  if (executed.status !== 0) throw new Error(executed.error?.message || executed.stderr || executed.stdout);
  const results = JSON.parse(executed.stdout.slice(executed.stdout.indexOf('\n') + 1));
  if (results.length !== cases.length) throw new Error('Incomplete Church handover comparison');
  const rows = cases.map((item, i) => {
    const { title, mode, expected } = item.attrs;
    if (results[i].verdict !== expected || results[i].mode !== mode) {
      throw new Error(`Unexpected Church handover verdict for ${item.attrs.id}`);
    }
    const allowed = expected === 'admit';
    return [`<strong>${esc(title)}</strong><br>${text(item)}`,
      `<span class="kind ${allowed ? 'k-established' : 'k-obstruction'}">${allowed ? 'Pass' : 'Refused'}</span>`];
  });
  return `${section('s-church-ai-handover')}
${pageMenu('Handover evidence', [['#s-church-rehearsal', 'Observed rehearsal'], ['#s-church-human-trial', 'Witnessed human trial still needed']])}
${section('s-church-rehearsal')}
${table(['Case', 'Encounter decision'], rows)}
${section('s-church-human-trial')}
<p class="src2"><a href="evidence.html#proof-church-ai-help">Lean and Encounter proofs</a> · <a href="${sourceHref('theory/proofs.xml')}">Case XML</a></p>`;
}

function renderAddressability() {
  const executed = spawnSync(process.execPath, ['encounter/run.mjs', 'fixture.addressabilityWalkthrough'],
    { cwd: repo, encoding: 'utf8' });
  if (executed.status !== 0) throw new Error(executed.error?.message || executed.stderr || executed.stdout);
  const { repair, workBoards } = JSON.parse(executed.stdout.slice(executed.stdout.indexOf('\n') + 1));
  const cases = all('addressableCase');
  if (cases.length !== repair.length) throw new Error('Addressable walkthrough case count differs from Encounter');
  const repairRows = cases.map((item, index) => {
    const decision = repair[index];
    if (decision.variant !== item.attrs.variant || decision.verdict !== item.attrs.expected) {
      throw new Error(`Unexpected binding decision for ${item.attrs.variant}`);
    }
    return [esc(item.attrs.title), decision.connection ? 'Bound' : 'Refused', text(item)];
  });
  const handles = (rows) => rows.map(({ handle }) => esc(handle)).join(', ');
  const workRows = [
    ['Original graph', handles(workBoards.impact)],
    ['Remove Harborboard’s direct link', handles(workBoards.withoutDirect)],
    ['Remove Harborboard’s remaining path', handles(workBoards.withoutHarborboard)],
  ];
  return `${section('s-addressability')}
${section('s-addressable-repair')}
${walkthroughTable('s-addressable-repair', ['Offer', 'Encounter decision', 'Reason'], repairRows)}
<p class="src2"><a href="#s-cafe-binding-lifecycle">Follow the machine replacement and the old training take</a></p>
${section('s-addressable-work-boards')}
${walkthroughTable('s-addressable-work-boards', ['Change', 'What needs reassessment'], workRows)}
${section('s-addressability-limits')}
<p class="src2"><a href="evidence-technical.html#proof-addressable-binding">Binding proofs</a> · <a href="evidence-technical.html#proof-addressable-impact">Impact and retention proofs</a> · <a href="${sourceHref('encounter/modules/addressability.encounter')}">Encounter rules</a> · <a href="${sourceHref('lean/Addressability.lean')}">Lean source</a></p>`;
}

function renderCafeBindingLifecycle() {
  const load = (coverage) => {
    const run = spawnSync(process.execPath, ['encounter/run.mjs', 'fixture.cafeLifecycle', JSON.stringify({ coverage })],
      { cwd: repo, encoding: 'utf8' });
    if (run.status !== 0) throw new Error(run.error?.message || run.stderr || run.stdout);
    return JSON.parse(run.stdout.slice(run.stdout.indexOf('\n') + 1)).rows;
  };
  const labels = {
    committed: 'Saved', replayed: 'Original receipt returned', 'save-failed': 'Save failed',
    'operation-conflict': 'Operation ID already used', stale: 'Earlier revision refused', 'in-use': 'Version still in use',
    unauthorized: 'Approval refused', 'coverage-unknown': 'Reference coverage incomplete',
  };
  const steps = load(true);
  const cases = all('cafeLifecycleCase');
  if (steps.length !== cases.length) throw new Error('Café lifecycle cases differ from Encounter');
  const rows = cases.map((item, index) => {
    const step = steps[index];
    if (step.verdict !== item.attrs.expected) throw new Error(`Unexpected café decision for ${item.attrs.id}`);
    const { revision, binding, take } = step.state;
    const training = take ? `${esc(take.target.version)} (${take.active ? 'pinned' : 'released'})` : '—';
    return [esc(item.attrs.title), esc(labels[step.verdict]), esc(revision),
      esc(binding?.target.version ?? '—'), training, text(item)];
  });
  const unplugIndex = cases.findIndex(({ attrs }) => attrs.id === 'cafe-life-unplug');
  const incomplete = load(false)[unplugIndex];
  if (incomplete?.verdict !== 'coverage-unknown') throw new Error('Café unplug needs complete reference coverage');
  return `${section('s-cafe-binding-lifecycle')}
${walkthroughTable('s-cafe-binding-lifecycle', ['Request', 'Encounter decision', 'Saved revision', 'In the room', 'Training take', 'What happened'], rows)}
${section('s-cafe-unplug-scope')}
<p class="src2"><a href="evidence-technical.html#proof-cafe-binding-lifecycle">Lifecycle proofs</a> · <a href="${sourceHref('lean/BindingLifecycle.lean')}">Lean source</a></p>`;
}

function renderPhotoAlbum() {
  const cases = all('albumCase');
  const executed = spawnSync(process.execPath, [
    'encounter/run.mjs', 'fixture.photoAlbumMatrix',
    JSON.stringify({ cases: cases.map(({ attrs }) => attrs) }),
  ], { cwd: repo, encoding: 'utf8' });
  if (executed.status !== 0) throw new Error(executed.error?.message || executed.stderr || executed.stdout);
  const results = JSON.parse(executed.stdout.slice(executed.stdout.indexOf('\n') + 1));
  if (!Array.isArray(results) || results.length !== cases.length) throw new Error('Incomplete photo album comparison');
  const rows = cases.map((item, i) => {
    const { id, title, expected } = item.attrs;
    const { verdict, audience } = results[i];
    if (!['share', 'keep-private', 'refuse'].includes(expected) || verdict !== expected ||
        (verdict === 'share' ? !['named', 'anyone-with-link'].includes(audience?.kind) : audience !== null)) {
      throw new Error(`Unexpected photo album result for ${id}`);
    }
    let result = 'Sharing blocked';
    if (verdict === 'keep-private') result = 'Stays private';
    if (verdict === 'share') {
      result = audience.kind === 'named' ? `Shares with ${audience.people.join(' and ')} only` : 'Shares with anyone who has the link';
    }
    return [`<strong id="${esc(id)}">${esc(title)}</strong><br>${text(item)}`, esc(result)];
  });
  return `${section('s-photo-album-choices')}
${table(['Choice and permission', 'Encounter decision'], rows)}
<p class="src2"><a href="#s-photo-album-access">What happens when someone opens the album</a> · <a href="evidence-technical.html#proof-photo-album-defaults">What Lean proves about sharing</a> · <a href="${sourceHref('encounter/modules/sharing.encounter')}">Encounter rules</a> · <a href="${sourceHref('lean/Sharing.lean')}">Lean source</a></p>`;
}

function renderPhotoAlbumAccess() {
  const cases = all('albumAccessCase');
  const executed = spawnSync(process.execPath, [
    'encounter/run.mjs', 'fixture.albumAccessMatrix',
    JSON.stringify({ cases: cases.map(({ attrs }) => attrs) }),
  ], { cwd: repo, encoding: 'utf8' });
  if (executed.status !== 0) throw new Error(executed.error?.message || executed.stderr || executed.stdout);
  const results = JSON.parse(executed.stdout.slice(executed.stdout.indexOf('\n') + 1));
  if (!Array.isArray(results) || results.length !== cases.length) throw new Error('Incomplete album access comparison');
  const rows = cases.map((item, i) => {
    const { id, title, expected, savedCopy } = item.attrs;
    const decision = results[i];
    if (!['permit', 'refuse'].includes(expected) || decision.verdict !== expected ||
        decision.savedCopy !== (savedCopy === 'yes' ? 'outside-service' : 'none-reported')) {
      throw new Error(`Unexpected album access result for ${id}`);
    }
    return [`<strong id="${esc(id)}">${esc(title)}</strong><br>${text(item)}`,
      decision.verdict === 'permit' ? 'Allowed' : 'Blocked',
      decision.savedCopy === 'outside-service' ? 'Still outside the service’s control' : 'None reported'];
  });
  return `${section('s-photo-album-access')}
${walkthroughTable('s-photo-album-access', ['New request', 'Encounter decision', 'Earlier saved copy'], rows)}
${section('s-photo-album-live-enforcement')}
<p class="src2"><a href="evidence-technical.html#proof-photo-album-access">What the checks establish</a> · <a href="${sourceHref('encounter/modules/sharing.encounter')}">Encounter rules</a> · <a href="${sourceHref('lean/Sharing.lean')}">Lean source</a></p>`;
}

// facts from the generated REL files
const relText = fs.readFileSync(path.join(repo, 'theory/theory.rel'), 'utf8');
const relDigest = crypto.createHash('sha256').update(relText).digest('hex');
const factCount = relText.split('\n').filter((l) => l.startsWith('(')).length;
const audit = fs.existsSync(path.join(repo, 'lean/audit.rel')) ? fs.readFileSync(path.join(repo, 'lean/audit.rel'), 'utf8') : '';
const theorems = (audit.match(/"a", "theorem"/g) || []).length;
const axiomFree = (audit.match(/"restsOn", "nothing"/g) || []).length;
const leanVersion = (audit.match(/\("lean", "version", "([^"]+)"\)/) || [])[1] || '';
const links = fs.existsSync(path.join(repo, 'theory/links.rel')) ? fs.readFileSync(path.join(repo, 'theory/links.rel'), 'utf8') : '';
const hostCount = new Map(); for (const m of links.matchAll(/\("[^"]+", "host", "([^"]+)"\)/g)) hostCount.set(m[1], (hostCount.get(m[1]) || 0) + 1);
const linkTotal = [...hostCount.values()].reduce((a, b) => a + b, 0);
const citedIn = (links.match(/"citedIn", "([^"]+)"/) || [])[1] || '';
const proofSrc = fs.readFileSync(path.join(repo, 'encounter/test/proof.encounter'), 'utf8');
const proofGroups = (proofSrc.match(/^process proof\.(?!all)/gm) || []).length;
const publication = new Map(readPublication(repo).map((doc) => [doc.attrs.id, doc]));
const publicationSection = (id) => renderPublication(publication.get(id), esc);

const applicationLink = (id, page = '') => `<a href="${page}#${esc(id)}">${esc(byId[id].attrs.title)}</a>`;
const applications = all('application');
const suitePaths = all('suitePath');
const pageMenu = (label, items, current) => `<nav class="page-menu" aria-label="${esc(label)}"><ul>${items.map(([href, name]) =>
  `<li><a href="${esc(href)}"${href === current ? ' aria-current="page"' : ''}>${esc(name)}</a></li>`).join('')}</ul></nav>`;
const readerEntries = all('readerEntry');
const readerByPage = new Map(readerEntries.map((entry) => [entry.attrs.page, entry]));
const readerScenes = all('readerScene');
const scenesFor = (entry) => readerScenes.filter((scene) => scene.attrs.entry === entry.attrs.id);
const readerGuarantees = all('readerGuarantee');
const technicalFile = (file) => file.replace(/\.html$/, '-technical.html');
const readingPassages = all('readingPassage');
const readingLinks = (place, label = 'Continue exploring') =>
  `<nav class="reading-links" aria-label="${esc(label)}"><ul>${readingPassages
    .filter(({ attrs }) => attrs.fromPlace === place)
    .map(({ attrs }) => {
      const { page, anchor } = byId[attrs.toPlace].attrs;
      const entry = readerByPage.get(page);
      const isScene = readerScenes.some((scene) => scene.attrs.id === anchor && scene.attrs.entry === entry?.attrs.id);
      const destination = entry && entry.attrs.id !== anchor && !isScene && page !== 'index.html' ? technicalFile(page) : page;
      return `<li><a href="${esc(destination)}#${esc(anchor)}">${esc(attrs.title)}</a></li>`;
    }).join('')}</ul></nav>`;
const entrySource = (entry) => {
  const { source } = entry.attrs;
  if (source === 'verification.html') return source;
  if (!sourceByPath.has(source)) throw new Error(`Missing specification for ${entry.attrs.page}: ${source}`);
  return sourceHref(source);
};
const depthLinks = (entry, technical = false) => {
  const { page, detail, detailLabel, sourceLabel } = entry.attrs;
  return pageMenu('Reading depth', [
    technical ? [page, 'Back to the plain-language overview'] : [detail, detailLabel],
    [entrySource(entry), sourceLabel],
  ]);
};
const readerAnswer = (entry, heading) => `<${heading}>Our answer</${heading}><p>${esc(entry.attrs.answer)}</p>`;
const readerBody = (entry, { showQuestion = false, related = true } = {}) =>
  `<article class="reader-intro" id="${esc(entry.attrs.id)}">
${showQuestion ? `<h2>${esc(entry.attrs.question)}</h2>` : ''}
${paras(entry)}
${readerAnswer(entry, 'h2')}
<h2>Why do we care?</h2>
<p>${esc(entry.attrs.why)}</p>
</article>
${related && entry.attrs.place ? readingLinks(entry.attrs.place, 'Read a related story') : ''}
${depthLinks(entry)}
${scenesFor(entry).map((scene) =>
  `<article class="reader-intro reader-scene" id="${esc(scene.attrs.id)}">
<h2>${esc(scene.attrs.question)}</h2>
${paras(scene)}
${readerAnswer(scene, 'h3')}
<h3>Why do we care?</h3>
<p>${esc(scene.attrs.why)}</p>
${depthLinks(scene)}
</article>`).join('')}`;

const renderReaderGuarantees = (entry) => {
  const page = technicalFile(entry.attrs.page);
  const readerIds = [entry, ...scenesFor(entry)].map(({ attrs }) => attrs.id);
  const local = readerGuarantees.filter(({ attrs }) => byId[attrs.reader].attrs.detail.split('#')[0] === page);
  const ordered = [
    ...readerIds.map((id) => local.find(({ attrs }) => attrs.reader === id)).filter(Boolean),
    ...local.filter(({ attrs }) => !readerIds.includes(attrs.reader)),
  ];
  return ordered.map(({ attrs }) => {
    const references = (attrs.artifact?.split(/\s+/) ?? []).map((id) =>
      [`evidence-technical.html#${id}`, byId[id].attrs.title]);
    if (attrs.recordHref) references.push([attrs.recordHref, attrs.recordLabel]);
    return `
<section aria-labelledby="${esc(attrs.id)}">
<h2 id="${esc(attrs.id)}">${esc(attrs.title)}</h2>
<h3>Commitment</h3>
<p>${esc(attrs.commitment)}</p>
<h3>What we can show today</h3>
<p>${esc(attrs.verified)}</p>
<ul>${references.map(([href, label]) => `<li><a href="${esc(href)}">${esc(label)}</a></li>`).join('')}</ul>
<h3>What still needs work</h3>
<p>${esc(attrs.pending)}</p>
</section>`;
  }).join('');
};

function renderQuestionIndex() {
  const groups = all('homeQuestionGroup');
  const orderedIds = groups.flatMap(({ attrs }) => attrs.questions.trim().split(/\s+/));
  const questionIds = [...readerEntries, ...readerScenes].map(({ attrs }) => attrs.id);
  if (orderedIds.length !== questionIds.length || questionIds.some((id) => !orderedIds.includes(id))) {
    throw new Error('Every plain-language question must appear on the home page exactly once');
  }
  const link = (id) => {
    const { attrs } = byId[id];
    const href = attrs.entry ? `${byId[attrs.entry].attrs.page}#${id}`
      : attrs.page === 'index.html' ? `#${id}`
      : attrs.page === 'theory.html' ? `theory.html#${id}` : attrs.page;
    return `<li><a href="${esc(href)}">${esc(attrs.question)}</a></li>`;
  };
  return `<nav class="question-index" aria-labelledby="questions">
<h2 id="questions">Start with a question</h2>
<div class="question-groups">${groups.map(({ attrs }) => `<section aria-labelledby="${esc(attrs.id)}">
<h3 id="${esc(attrs.id)}">${esc(attrs.title)}</h3>
<ul>${attrs.questions.trim().split(/\s+/).map(link).join('')}</ul>
</section>`).join('\n')}</div></nav>`;
}

const theoryTopics = all('theoryTopic');
const theoryMenu = (active) => pageMenu('Theory sections', [['theory.html', 'Theory overview'],
  ...theoryTopics.map(({ attrs }) => [attrs.href, attrs.title])], active);
const theoryOverview = () => `<nav class="theory-overview" aria-label="Theory sections">
<ul>${theoryTopics.map((topic) => `<li>
<a href="${esc(topic.attrs.href)}">${esc(topic.attrs.title)}</a><p>${text(topic)}</p></li>`).join('')}</ul>
</nav>`;

const renderApplication = (app) => {
  const { id, title, stage, evidence, related, url } = app.attrs;
  const links = related ? related.split(/\s+/).map((appId) => applicationLink(appId)).join(' · ') : '';
  return `<details class="app" id="${esc(id)}"><summary><strong>${esc(title)}</strong><span>${esc(stage)}</span></summary>
<div class="app-body"><p>${text(app)}</p><p class="src2">Evidence · ${esc(evidence)}${url ? ` · <a href="${esc(url)}">Public source</a>` : ''}</p>
${links ? `<p class="src2">Related · ${links}</p>` : ''}</div></details>`;
};
const renderFamily = (group) => `<section id="${esc(group.attrs.id)}" class="app-family">
<h3>${esc(group.attrs.title)}</h3><p>${text(group)}</p>
<div class="app-list">${applications.filter((app) => app.attrs.group === group.attrs.id).map(renderApplication).join('')}</div></section>`;

const t = doc.attrs;
const thesis = byId.key1;
const desc = 'Explore a proposed “theory of everything”, a physics programme, an operating system, and tools for authoring and inspectable AI. Follow how radical kenosis connects the work and its hope for human flourishing.';

const hero = `<div class="hero-frame">
  <img class="hero" src="hero.jpg" alt="${esc(byId.hero.attrs.alt)}">
  <h1 class="hero-wordmark" aria-label="Hope is here"><span class="script" aria-hidden="true">Hope</span><span class="roman" aria-hidden="true">is here</span></h1>
</div>
`;

const authoredPages = [
  { file: 'index.html', title: 'Home', body: `
<section class="home-opening" aria-labelledby="s-home-purpose">
${section('s-home-purpose')}
${pageMenu('Ways to explore', [['#s-me-and-we', 'Me or me-and-we?'], ['#questions', 'Browse all questions'], ['glossary.html', 'Glossary']])}
</section>
<section class="home-paths" aria-labelledby="s-home-paths">
<h2 id="s-home-paths">Four ways in</h2>
<div class="home-path-grid">${all('homePath').map((item) => {
  const { id, title, href, linkLabel, nextHref, nextLabel } = item.attrs;
  return `<article aria-labelledby="${esc(id)}">
<h3 id="${esc(id)}">${esc(title)}</h3>
<p>${text(item)}</p>
${pageMenu(title, [[href, linkLabel], [nextHref, nextLabel]])}
</article>`;
}).join('\n')}</div>
</section>
<section class="home-connection" aria-labelledby="s-me-and-we">
${section('s-me-and-we')}
${pageMenu('Explore the connection', [['glossary.html#term-me-and-we', 'What me-and-we means'], ['why-technical.html#s-home-confession', 'Where the hope comes from'], ['care-technical.html#s-responsible-help', 'See how help changes as someone learns']])}
</section>
${renderQuestionIndex()}
<section id="s-shared-ground" aria-label="${esc(byId['s-shared-ground'].attrs.title)}">
  ${readerBody(readerByPage.get('index.html'), { showQuestion: true, related: false })}
</section>
` },
  { file: 'glossary.html', title: 'Glossary', body: `
<dl class="glossary">${all('glossaryEntry').sort((a, b) => a.attrs.title.localeCompare(b.attrs.title)).map((item) => {
  const { id, title, linkLabel } = item.attrs;
  return `<div><dt id="${esc(id)}">${esc(title)}</dt><dd><p>${text(item)}</p>
<p><a href="${esc(glossaryDestination(item.attrs))}">${esc(linkLabel)}</a></p></dd></div>`;
}).join('\n')}</dl>
` },
  { file: 'why.html', title: 'Where the Hope Comes From', body: `
<section class="home-purpose" id="s-ancient-hope" aria-label="${esc(byId['s-ancient-hope'].attrs.title)}">
  ${paras(byId['s-ancient-hope'])}
</section>
<div class="home-principles">
${section('s-home-confession')}
${section('s-home-design')}
${section('s-home-evidence')}
</div>
${readingLinks('place-hope')}

<details class="home-reading" id="s-home-synthesis">
  <summary>${esc(byId['s-home-synthesis'].attrs.title)}</summary>
  ${paras(byId['s-home-synthesis'])}
  ${table(['Ancient proposition', 'Contemporary expression'], all('synthesisEntry').map(({ attrs }) =>
    [esc(attrs.proposition), esc(attrs.expression)]))}
  ${section('s-home-witness')}
</details>
<details class="home-reading" id="key1">
  <summary>Original relational conjecture</summary>
  <h2>${esc(thesis.attrs.title)}</h2>
  <p class="src2">${esc(thesis.attrs.author)} · <a href="${esc(thesis.attrs.url)}">${esc(thesis.attrs.date)}, on X</a> ${badge(thesis.attrs.kind)}</p>
  ${paras(thesis)}
  <p class="src2"><a href="model.html#s-burden-accounting">Burden-accounting qualification</a> · <a href="model.html#s-falsification">Test of a shared mechanism</a></p>
  ${section('s-preface')}
  <p>${esc(t.direction)}</p>
</details>
<p class="src2 home-credit">${esc(t.authors)} · Version ${esc(t.version)} · <a href="stewardship.html">Authorship and stewardship</a></p>
` },
  { file: 'theory.html', title: 'Theory', body: `
${theoryMenu('theory-technical.html')}
` },
  { file: 'theory-claims-technical.html', title: 'Claims and commitments', navFile: 'theory.html', body: `
${theoryMenu('theory-claims-technical.html')}
${section('s-programme')}
${pageMenu('On this page', [['#s-kinds', 'How the claims are classified'], ['#s-organizational-care', 'Organizational care and correction']])}
${all('claim').filter((claim) => claim.attrs.id.startsWith('programme-')).map((claim) =>
  `<article class="case-study" id="${esc(claim.attrs.id)}"><h3>${esc(claim.attrs.title)} ${badge(claim.attrs.kind)}</h3>
<p>${text(claim)}</p>
${claim.attrs.source ? `<p class="src2">${esc(claim.attrs.source)}</p>` : ''}
${claim.attrs.test ? `<dl><dt>Test</dt><dd>${esc(claim.attrs.test)}</dd><dt>Refusal</dt><dd>${esc(claim.attrs.kill)}</dd></dl>` : ''}
${proofs(claim)}</article>`).join('')}

${section('s-organizational-care')}
<p class="src2"><a href="evidence.html#proof-organizational-care">Shared Encounter test</a> · <a href="care.html#s-ai-care">AI example and evidence</a> · <a href="corrections.html#s-duty-after-change">Australian family law example and proposed duties</a></p>

${section('s-kinds')}
${table(['Kind', 'Meaning', 'How it moves'], all('kind').map((k) => [badge(k.attrs.id) + (k.attrs.alias ? ` <span class="src2">also: ${esc(k.attrs.alias)}</span>` : ''), text(k), esc(k.attrs.moves)]))}
` },
  { file: 'theory-foundations-technical.html', title: 'Foundations and physics', navFile: 'theory.html', body: `
${theoryMenu('theory-foundations-technical.html')}
${section('s-meta')}
<p class="src2"><a href="${esc(byId['ref-spin23-pages'].attrs.url)}">Explore the Spin23 physics programme</a></p>
${pageMenu('On this page', [['#s-relational-model', 'The relational model'], ['#theory-core-terms', 'Core concepts'], ['#theory-principles', 'Principles'], ['#theory-limit-cases', 'Limits of M11 and M12']])}
<div class="loop">distinctions → admission → relations → motion → histories → detection → records → revised bounds → distinctions</div>
${section('s-relational-model')}
<h2 id="theory-core-terms">Core concepts</h2>
${table(['Primitive', 'Meaning'], all('primitive').map((p) => [esc(p.attrs.id.replace('-rule', '').replace('-p', '')), text(p)]))}
<h2 id="theory-principles">Principles</h2>
<div class="grid">
${all('principle').map((p) => `<div class="card" id="${esc(p.attrs.id)}"><div class="id">${esc(p.attrs.id)}${badge(p.attrs.kind)}</div><h3>${esc(p.attrs.title)}</h3><p>${text(p)}</p>${p.attrs.source ? `<div class="src2">${esc(p.attrs.source)}</div>` : ''}${proofs(p)}${p.attrs.id === 'M12' ? '<p><a href="frontier.html#s-sealing-and-grace">Sealing and grace</a></p>' : ''}</div>`).join('\n')}
</div>
<h2 id="theory-limit-cases">Limits of M11 and M12</h2>
${table(['Principle', 'Is not', 'Because', 'Proved by'], all('distinction').map((d) => [esc(d.attrs.of), esc(d.attrs.from) + (d.attrs.kind ? badge(d.attrs.kind) : ''), text(d), proofs(d)]))}
` },
  { file: 'theory-connections-technical.html', title: 'Connections across fields', navFile: 'theory.html', body: `
${theoryMenu('theory-connections-technical.html')}
${section('s-bridges')}
${table(['From', 'To', 'Kind', 'Bridge', 'Source'], all('bridge').map((b) => [esc(b.attrs.from), esc(b.attrs.to), badge(b.attrs.kind), text(b), esc(b.attrs.source || '')]))}
<h2>Ostrom's design principles and the formation norms</h2>
${table(['Design principle (Ostrom 1990)', 'Formation norm'], all('correspondence').map((c) => [esc(c.attrs.principle), esc(c.attrs.norm)]))}
` },
  { file: 'model.html', title: 'Models and predictions', navFile: 'theory.html', body: `
${theoryMenu('model-technical.html')}
${section('s-candidate')}
${section('s-burden-accounting')}
${section('s-falsification')}
${readingLinks('place-theory-test')}
${table(['Scale', 'Admission', 'Maintenance against loss', 'Record'], all('scale').map((s) => [esc(s.attrs.name), esc(s.attrs.admission), esc(s.attrs.maintenance), esc(s.attrs.record)]))}
<div class="grid">
${all('prediction').map((p) => `<div class="card" id="${esc(p.attrs.id)}"><div class="id">${esc(p.attrs.id)}${badge(p.attrs.kind)}</div><h3>${esc(p.attrs.title)}</h3><p>${text(p)}</p><div class="src2"><b>Test:</b> ${esc(p.attrs.test)}<br><b>Kill:</b> ${esc(p.attrs.kill)}</div></div>`).join('\n')}
</div>

${section('s-remainder')}
<ul>${all('remainder').map((r) => `<li>${text(r)}</li>`).join('')}</ul>

${section('s-levels')}
<p class="src2">${text(byId.choirs)} Source: ${esc(byId.choirs.attrs.source)}.</p>
${table(['Level', 'Choir', 'Name', 'What it is'], all('level').map((l) => [esc(l.attrs.id), `<span class="choir">${esc(l.attrs.choir)}</span>`, esc(l.attrs.name), text(l)]))}
<h3>Four faces at every level</h3>
${table(['Level', 'Update', 'Composition', 'Observation', 'Integrity'], all('face').map((f) => [esc(f.attrs.id.replace('f-', '')), esc(f.attrs.update), esc(f.attrs.composition), esc(f.attrs.observation), esc(f.attrs.integrity)]))}
<h3>Where the systems sit</h3>
${table(['System', 'Level', 'Role'], all('system').map((s) => [text(s), esc(s.attrs.level), esc(s.attrs.relation)]))}
<h3>E8</h3>
<p>Promoting the E8 relation from analogy to conjecture needs ${esc(byId['pr-e8'].attrs.requires)}. ${text(byId['pr-e8'])}</p>

${section('s-covenants')}
${table(['Covenant', 'Terms', 'Breach', 'Sign', 'Text'], all('covenant').map((c) => { const p = byId[c.attrs.like].attrs; return [esc(c.attrs.id), esc(p.terms) + badge(c.attrs.kind), esc(p.breach), esc(c.attrs.sign), esc(c.attrs.text)]; }))}
` },
  { file: 'frontier.html', title: 'Challenges and corrections', navFile: 'theory.html', body: `
${theoryMenu('frontier-technical.html')}
<p class="src2"><a href="#s-qa-real-correction">A real correction from the v0.4.7 review</a> · <a href="#s-qa-correction-downstream">What changed</a> · <a href="#s-qa-correction-review">Who can sign off</a></p>
${section('s-frontier')}
${table(['Evidence', 'What it can do', 'Proved by'], all('evidence').map((e) => [esc(e.attrs.id.replace('e-', '')), esc(e.attrs.does), proofs(e)]))}
${section('s-l1-correction')}
<p class="src2"><a href="evidence-technical.html#s-intake-checks">v0.4.8 QA fixes and what the checks establish</a></p>
${readingLinks('place-frontier')}
${section('s-qa-real-correction')}
${section('s-qa-correction-downstream')}
${section('s-qa-correction-review')}
${section('s-qa-correction-replay')}
${renderQaReplay()}
<p class="src2"><a href="${REPO}/commit/ac46d5e25387a8d4c877521f8fc18ddd7cdeb31453d752e622b927b38a6b744a">Original v0.4.7 source</a> · <a href="${REPO}/releases/tag/v0.4.8">v0.4.8 correction</a> · <a href="evidence-technical.html#proof-frontier-replay">Encounter and Lean checks</a></p>
${renderDisputedCareReview()}

${section('s-distributed-admission')}

${section('s-sealing-and-grace')}
${pageMenu('Continue reading', [['corrections.html', 'Corrections and remedies']])}
` },
  { file: 'corrections.html', title: 'Corrections and Remedies', body: `

${section('s-ombuds')}
${section('s-duty-after-change')}
<p class="src2"><a href="${esc(byId['ref-au-family-law-2024'].attrs.url)}">Australian court guidance</a> · <a href="${esc(byId['ref-au-family-law-review'].attrs.url)}">Statutory review provision</a></p>
${section('s-duty-to-remedy')}
<p class="src2"><a href="${esc(byId['ref-au-parenting-order-remedy'].attrs.url)}">Australian court guidance on changing parenting orders</a></p>
${section('s-remedy-deadlines')}
<p><a href="evidence.html#proof-kenotic-records">Three tested cases</a> · <a href="evidence.html#proof-rule-change-follow-up">Test of proactive follow-up</a> · <a href="evidence.html#proof-duty-to-remedy">Test of a remedy without an appeal</a> · <a href="evidence.html#proof-remedy-deadlines">Test of automatic escalation</a></p>
` },
  { file: 'walkthrough.html', title: 'Walkthrough', body: `
${section('s-walkthrough')}
${pageMenu('Explore the application relationships', suitePaths.map((route) => ['#' + route.attrs.id, route.attrs.title]))}
${suitePaths.map((route) => {
  const { id, title, applications: appIds, handoff, status } = route.attrs;
  return `<article class="case-study" id="${esc(id)}"><h3>${esc(title)}</h3><p>${text(route)}</p>
<dl><dt>What carries forward</dt><dd>${esc(handoff)}</dd><dt>Evidence and scope</dt><dd>${esc(status)}</dd></dl>
<p class="src2">${appIds.split(/\s+/).map((appId) => applicationLink(appId, 'applications.html')).join(' · ')}</p></article>`;
}).join('')}
${readingLinks('place-applications')}
<p class="src2"><a href="applications.html">Full application catalogue</a></p>
` },
  { file: 'method.html', title: 'Encounter and the Lightning Method', body: `

${section('s-authoring')}
<p class="src2"><a href="#s-addressable-repair">Repair Café binding</a> · <a href="#s-cafe-binding-lifecycle">Machine replacement and the old training take</a> · <a href="#s-addressable-work-boards">Work Boards dependency check</a></p>
${renderAddressability()}
${renderCafeBindingLifecycle()}
${section('s-no-hidden-defaults')}
<p class="src2"><a href="${sourceHref('encounter/modules/aster.encounter')}">Check for permission to use a tool</a> · <a href="care.html#s-church-ai-handover">Task-specific permission in the Church on the Air case</a></p>
${renderPhotoAlbum()}
${renderPhotoAlbumAccess()}
<ol class="method-steps">${all('methodStep').map((step) =>
  `<li id="${esc(step.attrs.id)}"><strong>${esc(step.attrs.title)}</strong><p>${text(step)}</p></li>`).join('')}</ol>
<h3>Worked applications</h3>
${all('caseStudy').map((example) => `<article class="case-study" id="${esc(example.attrs.id)}">
<h3>${esc(example.attrs.title)}</h3><p>${text(example)}</p><dl>
<dt>Context</dt><dd>${esc(example.attrs.context)}</dd><dt>Capabilities</dt><dd>${esc(example.attrs.capabilities)}</dd>
<dt>Composition</dt><dd>${esc(example.attrs.composition)}</dd>
</dl><p class="src2">${applicationLink(example.attrs.application, 'applications.html')} · ${esc(example.attrs.evidence)}</p></article>`).join('')}
${publicationSection('compiler-guide')}
${readingLinks('place-authoring')}
` },
  { file: 'authoring.html', title: 'Authoring', body: `
${publicationSection('authoring-overview')}
${pageMenu('Authoring sections', [
  ['authoring-introduction.html', 'Introduction to Authoring'],
  ['authoring-languages.html', 'Encounter, XML, REL and Lean'],
  ['applications.html', 'Application Suite'],
])}
` },
  { file: 'authoring-introduction.html', title: 'Introduction to Authoring', body: publicationSection('authoring-intro') },
  { file: 'authoring-languages.html', title: 'Encounter, XML, REL and Lean', body: publicationSection('authoring-languages') },
  { file: 'applications.html', title: 'Application Catalogue', body: `

${section('s-applications')}
${pageMenu('Application families', all('appGroup').map((group) => ['#' + group.attrs.id, group.attrs.title]))}
${all('appGroup').map(renderFamily).join('')}
` },
  { file: 'care.html', title: 'Care, Kingdom and The Field', body: `

${section('s-ai-care')}
<p class="src2"><a href="#s-church-ai-handover">Church on the Air handover</a></p>
${renderChurchAIHelp()}
${readingLinks('place-church')}
<p class="src2"><a href="#s-care-comparison">Compare the two Encounter cases</a> · <a href="theory.html#s-organizational-care">The general principle of organizational care</a></p>
${renderCareComparison()}
${section('s-functional-care')}
<p class="src2"><a href="${esc(byId['ref-shared-hundred-agents'].attrs.url)}">The hundred-agent thought experiment</a> · <a href="${esc(byId['ref-shared-care-model'].attrs.url)}">The relational care and trust discussion</a></p>
${renderResponsibleHelp()}
<p class="src2"><a href="frontier-technical.html#s-disputed-care-review">When two people disagree about whether help respected a choice</a></p>
${readingLinks('place-parent')}

${section('s-kingdom')}
<p><a href="${esc(byId['ref-1-samuel-8'].attrs.url)}">Read 1 Samuel 8</a> ·
${applicationLink('app-kingdom', 'applications.html')} · ${applicationLink('app-the-field', 'applications.html')} ·
<a href="${esc(byId['ref-field-v2'].attrs.url)}">Published household model</a> · <a href="#s-ai-care">FKC and AI Care</a></p>

` },
  { file: 'captures.html', title: 'Application Evidence', body: `
<h2 id="s-application-evidence">Explore the applications</h2>
<p><a href="walkthrough.html">See how the applications fit together</a> or <a href="evidence.html">inspect the proofs and verification</a>.</p>
` },
  { file: 'public-work.html', title: 'Public Trail and References', body: `
${section('s-public-evidence')}
<ul class="refs">${all('publicMilestone').map((milestone) => {
  const { id, date, title, reference, artifact } = milestone.attrs;
  const record = byId[reference];
  const supporting = byId[artifact];
  return `<li id="${esc(id)}"><b>${esc(title)}</b> · ${esc(date)}<br>${text(milestone)}
<div class="src2"><a href="${esc(record.attrs.url)}">Post on X</a>${supporting ?
    ` · <a href="${esc(supporting.attrs.url ?? 'evidence.html#' + artifact)}">${esc(supporting.attrs.title)}</a>` : ''}</div></li>`;
}).join('')}</ul>

<h2 id="references">References</h2>
<h3>Direct references</h3>
<ul class="refs">${all('reference').filter((r) => r.attrs.group === 'direct').map((r) => `<li><b><a href="${esc(r.attrs.url)}">${esc(r.attrs.title)}</a></b>${r.attrs.author ? ` · ${esc(r.attrs.author)}` : ''}<br>${text(r)}<div class="u">${esc(r.attrs.url)}</div></li>`).join('')}</ul>
<h3>Aaron's work</h3>
<ul class="refs">${all('reference').filter((r) => r.attrs.group === 'self').map((r) => `<li><b><a href="${esc(r.attrs.url)}">${esc(r.attrs.title)}</a></b>${text(r) ? `<br>${text(r)}` : ''}<div class="u">${esc(r.attrs.url)}</div></li>`).join('')}</ul>
<h3>Cited by the Spin23 corpus</h3>
<p>${linkTotal.toLocaleString('en')} external links from ${hostCount.size} hosts, harvested from ${esc(citedIn)} into <a href="${sourceHref('theory/links.rel')}">theory/links.rel</a>. The most cited hosts:</p>
<div class="hosts">${[...hostCount].sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : 1)).slice(0, 30).map(([h, n]) => `<div><span>${esc(h)}</span> ${n}</div>`).join('')}</div>
` },
  { file: 'assurance.html', title: 'Assurance', body: `
${pageMenu('What can I check?', [
  ['#assurance-permission', 'Permission and boundaries'],
  ['#assurance-care', 'Care and handover'],
  ['#assurance-corrections', 'Challenges and corrections'],
  ['#assurance-reproduction', 'Reproduction and proofs'],
  ['#assurance-research', 'Claims and research'],
])}
${['permission', 'care', 'corrections', 'reproduction', 'research'].map(
  (topic) => publicationSection('assurance-' + topic)).join('\n')}
` },
  { file: 'evidence.html', title: 'Proofs and Verification', body: `
<p class="src2"><a href="assurance.html#assurance-reproduction">Assurance overview and ways to check</a></p>
<p class="src2"><a href="#proof-church-ai-help">Church on the Air handover proofs</a> · <a href="care.html#s-church-human-trial">Witnessed human trial still needed</a></p>
<p class="src2"><a href="#proof-responsible-help">Parent–child case proofs</a> · <a href="care.html#s-responsible-help-judgement">What still needs human judgement</a></p>
${section('s-intake-checks')}
${pageMenu('Evidence intake proofs', [['#proof-experiment-intake', 'QA-001 and QA-004 · experiments and findings'], ['#proof-frontier-replay', 'QA-002 and QA-003 · replay and snapshot validation'], ['#s-independent-verification', 'What still needs independent verification']])}
${section('s-independent-verification')}
<p class="src2"><a href="frontier-technical.html#s-qa-real-correction">QA-005 follow-up · a real correction and its review status</a> · <a href="frontier-technical.html#s-disputed-care-review">The fictional disputed-care walkthrough</a></p>
${readingLinks('place-verification')}
${section('s-proofs')}
<div class="grid">${all('proofClaim').map((claim) => `<article class="card proof-claim" id="${esc(claim.attrs.id)}">
<h3>${esc(claim.attrs.title)}</h3><p class="src2 scope">${esc(claim.attrs.scope)}</p>
<p>${text(claim)}</p>${proofs(claim)}${claim.attrs.id === 'proof-church-ai-help' ? readingLinks('place-proof') : ''}</article>`).join('')}</div>
` },
  { file: 'verification.html', title: 'Verification specification', body: `
${section('s-check')}
<div class="facts">theory/theory.xml  → ${factCount} positive facts (theory/theory.rel)
theory.rel sha256  ${relDigest}
Lean ${esc(leanVersion)}       ${theorems} theorems, no sorry, no declared axioms (${axiomFree} rest on no axioms at all)
Encounter          ${proofGroups} proof groups; declared call edges checked for layering
corpus links       ${linkTotal} (theory/links.rel)

git clone ${REPO}
cd hope-is-here
node tools/verify.mjs</div>
<p class="src2">The release check, <code>node tools/verify.mjs --release</code>, requires Lean ${esc(leanVersion)}. Compare the root digest in <code>seal.rel</code> with the digest in the release notes when available.</p>
<p class="src2"><a href="stewardship.html#christian-stewardship-covenant">Christian Stewardship Covenant</a> · <a href="source.html#licensing">Licensing source</a></p>
` },
  { file: 'stewardship.html', title: 'Stewardship and Authorship', body: `
${publicationSection('christian-stewardship-covenant')}
<p class="src2"><a href="https://github.com/aaron-alderman/spin23-relational-geometry/blob/main/CHRISTIAN_STEWARDSHIP_COVENANT.md">Original covenant</a> · <a href="${sourceHref('legal/publication.xml')}">Publication XML</a></p>
${publicationSection('license')}
${publicationSection('provenance')}
${publicationSection('reader-guide')}
` },
];

const theoryDetailPages = theoryTopics.map(({ attrs }) => attrs.href).filter((href) => href.startsWith('theory-'));
const movedFrom = {
  'theory.html': ['model.html', ...theoryDetailPages],
  'theory-technical.html': theoryDetailPages,
  'frontier.html': ['corrections.html'],
  'applications.html': ['walkthrough.html', 'method.html', 'care.html'],
  'evidence.html': ['captures.html', 'public-work.html', 'stewardship.html', 'verification.html'],
};
if (readerByPage.size !== readerEntries.length ||
    readerEntries.some(({ attrs }) => !authoredPages.some(({ file }) => file === attrs.page))) {
  throw new Error('Each reader entry must name a unique site page');
}
const pages = authoredPages.flatMap((page) => {
  const entry = readerByPage.get(page.file);
  if (!entry || page.file === 'index.html') return [page];
  const basic = { ...page, title: entry.attrs.question, body: readerBody(entry) };
  if (page.file === 'theory.html') {
    basic.title = page.title;
    basic.body = `${theoryOverview()}${readerBody(entry, { showQuestion: true })}`;
  }
  if (page.file === 'evidence.html') {
    basic.body = `<p class="src2"><a href="assurance.html">Explore Assurance by what you want to check</a></p>${basic.body}`;
    basic.body += pageMenu('Worked examples and verification', [
      ['method-technical.html#s-photo-album-access', 'v0.4.10 photo album walkthrough'],
      ['method-technical.html#s-photo-album-live-enforcement', 'What a live photo service still needs to enforce'],
      ['method-technical.html#s-addressability', 'How the Repair Café and Work Boards connect things'],
      ['method-technical.html#s-cafe-binding-lifecycle', 'What happens to the old machine and training take'],
      ['frontier-technical.html#s-qa-real-correction', 'A real correction from the v0.4.7 review'],
      ['frontier-technical.html#s-disputed-care-review', 'v0.4.9 disputed-care walkthrough'],
      ['frontier-technical.html#s-disputed-care-limits', 'What the case still needs verified'],
      ['evidence-technical.html#s-intake-checks', 'v0.4.8 QA fixes and checks'],
      ['evidence-technical.html#s-independent-verification', 'What still needs independent verification'],
    ]);
  }
  if (page.file === 'applications.html') {
    basic.title = 'Application Suite';
    basic.body = `${publicationSection('authoring-suite')}
<p class="src2"><a href="applications-technical.html#s-applications">Browse the full application catalogue</a> · <a href="walkthrough.html">Walk through how the applications fit together</a></p>
${basic.body}`;
  }
  if (page.file === 'method.html') {
    basic.body += pageMenu('Photo album walkthrough', [['method-technical.html#s-photo-album-access', 'See what happens at expiry or after withdrawal']]);
    basic.body += pageMenu('Connecting things people rely on', [
      ['method-technical.html#s-addressability', 'See how the café keeps the right machine version'],
      ['method-technical.html#s-cafe-binding-lifecycle', 'Follow the machine replacement and the old training take'],
    ]);
  }
  if (page.file === 'frontier.html') {
    basic.body += `${section('s-qa-real-correction')}
<p class="src2"><a href="frontier-technical.html#s-qa-correction-downstream">See what changed and who can check it</a> · <a href="frontier-technical.html#s-disputed-care-review">Follow the fictional care dispute</a></p>`;
  }
  if (page.file === 'captures.html') {
    return [{ ...basic, body: `<section id="s-application-evidence">${basic.body}</section>` }];
  }
  return [basic, {
    file: technicalFile(page.file),
    navFile: page.navFile ?? page.file,
    title: page.title,
    body: depthLinks(entry, true) + renderReaderGuarantees(entry) + page.body,
  }];
});
const idsIn = (body) => [...body.matchAll(/\bid="([\w.-]+)"/g)].map(([, id]) => id);
const movedTargets = (page) => {
  const from = page.file;
  const legacy = movedFrom[from] ?? [];
  const destinations = new Set([technicalFile(from),
    ...legacy.flatMap((file) => [file, technicalFile(file)])]);
  if (from === 'evidence-technical.html') destinations.add('verification.html');
  const seen = new Set(idsIn(page.body));
  const redirects = new Map();
  for (const target of pages) {
    if (target.file === from || (from !== 'index.html' && !destinations.has(target.file))) continue;
    for (const id of idsIn(target.body)) {
      if (seen.has(id)) continue;
      seen.add(id);
      redirects.set(id, { href: `${target.file}#${id}`, title: target.title });
    }
  }
  return redirects;
};
const legacyTargets = new Map(pages.map((page) => [page.file, movedTargets(page)]));
const movedAnchors = (page) => [...(legacyTargets.get(page.file) ?? [])].map(([id, target]) =>
  `<p class="moved-anchor" id="${id}"><a href="${esc(target.href)}">Continue in ${esc(target.title)}</a></p>`
).join('');
const navigation = [
  ['Questions', 'index.html', '#questions'], ['Theory', 'theory.html'], ['Authoring', 'authoring.html'],
  ['Assurance', 'assurance.html'], ['About', 'why.html'],
];
const authoringPages = new Set(['authoring-introduction.html', 'authoring-languages.html',
  'applications.html', 'applications-technical.html', 'method.html', 'method-technical.html',
  'walkthrough.html', 'walkthrough-technical.html']);
const assurancePages = new Set(['evidence.html', 'evidence-technical.html', 'verification.html',
  'captures.html', 'public-work.html', 'public-work-technical.html']);
const navParent = (page) => authoringPages.has(page.file) ? 'authoring.html'
  : assurancePages.has(page.file) ? 'assurance.html' : page.navFile;
const authoringMenu = (page) => authoringPages.has(page.file) || page.root ? pageMenu('Authoring sections', [
  ['authoring.html', 'Authoring overview'],
  ['authoring-introduction.html', 'Introduction to Authoring'],
  ['authoring-languages.html', 'Encounter, XML, REL and Lean'],
  ['applications.html', 'Application Suite'],
].map(([file, label]) => [(page.root ?? '') + file, label]), page.file) : '';
const siteNav = (current, group, root = '') => navigation.map(([label, file, fragment = '']) =>
  `<li><a href="${file === current && fragment ? fragment : root + file + fragment}"${file === current ? ' aria-current="page"' : file === group ? ' class="nav-section"' : ''}>${label}</a></li>`
).join('');
const renderPage = (page) => `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(page.file === 'index.html' ? `Hope is here · ${t.title}` : `${page.title} · Hope is here`)}</title>
<meta name="description" content="${esc(desc)}">
<meta property="og:type" content="website">
<meta property="og:title" content="Hope is here">
<meta property="og:description" content="${esc(desc)}">
<meta property="og:url" content="${BASE}${page.file === 'index.html' ? '' : page.file}">
<meta property="og:image" content="${BASE}social.jpg">
<meta property="og:image:width" content="1200">
<meta property="og:image:height" content="630">
<meta property="og:image:alt" content="${esc(byId.social.attrs.alt)}">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:site" content="@TanksAaron">
<meta name="twitter:creator" content="@TanksAaron">
<meta name="twitter:title" content="Hope is here">
<meta name="twitter:description" content="${esc(desc)}">
<meta name="twitter:image" content="${BASE}social.jpg">
<link rel="canonical" href="${BASE}${page.file === 'index.html' ? '' : page.file}">
<style>
@font-face{font-family:Allura;src:url("${page.root ?? ''}fonts/Allura-Regular.ttf") format("truetype");font-weight:400;font-display:swap}
@font-face{font-family:Cinzel;src:url("${page.root ?? ''}fonts/Cinzel-Variable.ttf") format("truetype");font-weight:400 900;font-display:swap}
:root{--night:#070d22;--deep:#0d1838;--ink:#e9ecf5;--dim:#a9b3cf;--gold:#e7c46b;--gold2:#b8913a;--line:rgba(231,196,107,.22);--card:rgba(255,255,255,.035)}
*{box-sizing:border-box}
html{scroll-behavior:smooth}
body{margin:0;background:radial-gradient(ellipse at 50% -10%,#1b2f6b 0%,var(--deep) 38%,var(--night) 75%);color:var(--ink);font:17px/1.62 "Iowan Old Style","Palatino Linotype",Palatino,Georgia,serif;-webkit-font-smoothing:antialiased}
a{color:var(--gold)}a:hover{color:#fff}
code{overflow-wrap:anywhere}
.skip-link{position:fixed;inset-block-start:8px;inset-inline-start:12px;z-index:10;padding:10px 14px;background:var(--night);border:1px solid var(--gold);border-radius:6px;transform:translateY(calc(-100% - 10px))}
.skip-link:focus{transform:none}
.hero-frame{position:relative;display:grid;isolation:isolate;place-items:center;min-height:clamp(215px,29vw,370px);overflow:hidden;border-bottom:1px solid var(--line)}
.hero{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;object-position:50% 42%;z-index:-2}
.hero-frame::before{content:"";position:absolute;inset:0;background:radial-gradient(ellipse at 50% 52%,rgba(5,11,27,.55),transparent 74%),linear-gradient(0deg,rgba(4,9,23,.42),transparent 50%);z-index:-1}
.hero-wordmark{margin:0;padding:26px 16px 12px;display:grid;text-align:center;color:#ffe9ae;text-shadow:0 3px 18px #050c21,0 1px 2px #050c21}
.hero-wordmark .script{font:400 clamp(88px,12vw,157px)/.78 Allura,"Segoe Script",cursive}
.hero-wordmark .roman{font:650 clamp(27px,4.5vw,58px)/1.1 Cinzel,Georgia,serif;text-transform:uppercase;letter-spacing:.17em;padding-left:.17em}
header.lead{max-width:860px;margin:0 auto;padding:34px 24px 22px;text-align:center}
header.lead .paper-title{font-size:clamp(27px,4.5vw,45px);line-height:1.14;margin:0 0 14px;padding:0;border:0;font-weight:600}
nav.toc{position:sticky;top:0;z-index:5;backdrop-filter:blur(8px);background:rgba(7,13,34,.82);border-bottom:1px solid var(--line)}
nav.toc>ul{list-style:none;margin:0 auto;padding:2px 12px;display:flex;flex-wrap:wrap;gap:0 clamp(0px,2vw,18px);justify-content:center;max-width:1080px;font:500 13px/1.4 system-ui,sans-serif}
nav.toc a{display:flex;align-items:center;min-height:44px;padding:0 8px}
.page-menu ul{padding:0;list-style:none;display:flex;flex-wrap:wrap;gap:8px 16px;font:500 14px/1.5 system-ui,sans-serif}
.home-purpose{max-width:31em;margin:30px 0 29px;font-size:clamp(23px,3.5vw,34px);line-height:1.32;color:var(--gold)}
.home-purpose p+p{font-size:clamp(17px,2.4vw,21px);color:var(--ink)}
.reading-links ul{margin:16px 0 21px;padding:0;list-style:none}
.reading-links li{margin:6px 0}
.reading-links a{display:inline-block;padding:4px 0;text-underline-offset:3px}
.reader-intro{max-width:64ch;margin:28px 0 22px}
.reader-intro h2{margin:20px 0 6px;border:0;padding:0;font-size:21px}
.reader-scene{border-top:1px solid var(--line);padding-top:8px}
.reader-scene h3{margin:16px 0 4px;color:var(--ink);font-size:17px}
.home-principles h2,.home-reading h2{margin:18px 0 3px;padding:0;border:0;font-size:18px}
.home-principles p{max-width:65ch;margin:0 0 12px}
.home-reading{border-top:1px solid var(--line);margin-top:10px}
.home-reading summary{cursor:pointer;padding:11px 0;color:var(--gold)}
.home-credit{margin:16px 0 12px}
.home-opening{max-width:66ch;margin:25px 0 20px}
.home-opening h2,.home-paths h2,.home-connection h2{border:0;margin:0 0 12px;padding:0;font-size:clamp(24px,4vw,34px);line-height:1.2;text-wrap:balance}
.home-opening h2{color:var(--gold)}
.home-paths{margin:26px 0}
.home-path-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:16px 32px}
.home-path-grid article{border-top:1px solid var(--line);padding-top:12px}
.home-path-grid h3{margin:0 0 6px;color:var(--ink);font-size:21px;line-height:1.25}
.home-path-grid p{margin-bottom:10px}
.home-path-grid .page-menu ul{margin:0}
.home-connection{max-width:66ch;margin:26px 0 32px;padding-inline-start:16px;border-inline-start:2px solid var(--line)}
.glossary{max-width:66ch;margin:8px 0}
.glossary>div{border-top:1px solid var(--line);padding:14px 0}
.glossary dt{font-size:20px;font-weight:600;color:var(--ink)}
.glossary dd{margin:3px 0 0}
.glossary p{margin:0 0 4px}
.theory-overview ul{list-style:none;padding:0;margin:0;max-width:68ch}
.theory-overview li{border-top:1px solid var(--line);padding:11px 0}
.theory-overview a{font-size:20px;text-underline-offset:3px}
.theory-overview p{margin:2px 0 0}
.theory-overview+.reader-intro{border-top:1px solid var(--line);padding-top:12px}
.question-index h2{border:0;margin:12px 0 13px;padding:0;font-size:clamp(24px,4vw,34px)}
.question-groups{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:16px 38px}
.question-groups section{border-top:1px solid var(--line);padding-top:12px}
.question-groups h3{margin:0 0 5px;color:var(--dim);font:600 14px/1.5 system-ui,sans-serif}
.question-groups ul{list-style:none;margin:0;padding:0}
.question-groups a{display:block;padding:5px 0;line-height:1.45;text-underline-offset:3px}
#s-shared-ground{border-top:1px solid var(--line);margin-top:28px}
nav.toc a{color:var(--dim);text-decoration:none}nav.toc a:hover{color:var(--gold)}
main{max-width:860px;margin:0 auto;padding:8px 24px 80px}
h2{font-size:28px;font-weight:600;margin:64px 0 14px;padding-top:8px;border-top:1px solid var(--line);color:#fff}
h3{font-size:19px;margin:26px 0 6px;color:var(--gold)}
p{margin:0 0 14px}
.grid{display:grid;gap:14px;grid-template-columns:repeat(auto-fill,minmax(250px,1fr));margin:12px 0}
.card{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:16px 18px}
.card h3{margin:0 0 6px;font-size:17px;color:#fff}
.card .id{font:600 12px/1 system-ui,sans-serif;color:var(--gold);letter-spacing:.08em}
.card p{font-size:15.5px;color:#d4d9e8;margin:8px 0 0}
.kind{display:inline-block;font:600 10.5px/1 system-ui,sans-serif;letter-spacing:.08em;text-transform:uppercase;padding:4px 7px;border-radius:999px;border:1px solid currentColor;margin-left:6px;vertical-align:2px}
.k-norm{color:#8fb8ff}.k-established{color:#7fe0a8}.k-result{color:#7fd6e0}.k-conjecture{color:var(--gold)}.k-analogy{color:#d7a6ff}.k-obstruction{color:#ff9a8a}.k-assumption{color:#c8c8c8}.k-indeterminate{color:#9aa3bd}.k-conditional{color:#ffd28a}
.src2{font:500 12.5px/1.4 system-ui,sans-serif;color:var(--dim);margin-top:8px}
.proofs{margin-top:10px;display:flex;flex-wrap:wrap;gap:6px}
.proof{font:500 11.5px/1 ui-monospace,Menlo,Consolas,monospace;padding:5px 8px;border-radius:6px;background:rgba(127,224,168,.1);color:#9be8bb;text-decoration:none;border:1px solid rgba(127,224,168,.25)}
.proof:hover{color:#fff}
.table{overflow-x:auto;margin:12px 0 18px;border:1px solid var(--line);border-radius:10px}
.walkthrough-label{display:none}
table{border-collapse:collapse;width:100%;font-size:15px}
th,td{text-align:left;padding:9px 12px;vertical-align:top;border-bottom:1px solid rgba(255,255,255,.06)}
th{font:600 12px/1.3 system-ui,sans-serif;letter-spacing:.06em;text-transform:uppercase;color:var(--gold);background:rgba(231,196,107,.06)}
.walkthrough-table tbody th{font:inherit;color:var(--ink);letter-spacing:normal;text-transform:none;background:none}
tr:last-child td{border-bottom:0}
.care-comparison{table-layout:fixed}
.care-comparison th{font-size:13px;text-transform:none;letter-spacing:normal}
.care-comparison th,.care-comparison td{overflow-wrap:anywhere}
.care-comparison tbody th{background:none}
.care-note{display:block;margin-top:5px;font:400 12px/1.45 system-ui,sans-serif;color:var(--dim)}
.care-refusals{margin:7px 0 0;padding-left:16px;font:400 12px/1.45 system-ui,sans-serif}
.care-comparison .kind{margin-left:0}
.loop{font:500 14px/1.7 system-ui,sans-serif;color:var(--gold);text-align:center;padding:14px;border:1px dashed var(--line);border-radius:10px;margin:14px 0}
.choir{font-style:italic;color:var(--gold)}
.refs{list-style:none;padding:0;margin:10px 0}
.refs li{padding:12px 0;border-bottom:1px solid rgba(255,255,255,.06)}
.refs li b{font-weight:600}
.refs .u{font:500 12.5px/1.4 ui-monospace,Menlo,Consolas,monospace;color:var(--dim);word-break:break-all}
.hosts{columns:3 180px;font:500 13.5px/1.7 system-ui,sans-serif;color:var(--dim);margin:8px 0 0}
.hosts span{color:var(--ink)}
.facts{font:500 14px/1.8 ui-monospace,Menlo,Consolas,monospace;background:rgba(0,0,0,.3);border:1px solid var(--line);border-radius:10px;padding:16px 18px;overflow-x:auto;white-space:pre}
.method-steps{display:grid;grid-template-columns:repeat(auto-fit,minmax(230px,1fr));gap:12px;margin:20px 0;padding:0;list-style-position:inside}
.method-steps li{padding:13px 16px;border:1px solid var(--line);border-radius:10px;background:var(--card)}
.method-steps li::marker{color:var(--gold);font-weight:600}
.method-steps strong{color:var(--gold);margin-left:.35em}
.method-steps p{margin:6px 0 0;font-size:15px}
.app-list{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,290px),1fr));align-items:start;gap:8px 12px}
.app{border:1px solid var(--line);border-radius:9px;background:var(--card)}
.app:target{border-color:var(--gold)}
.app summary{padding:10px 13px;cursor:pointer}
.app summary span{margin-left:.45em;color:var(--dim);font:500 12px/1.4 system-ui,sans-serif}
.app-body{padding:0 13px 8px}
.app-body p{margin-bottom:8px}
.walkthrough-link a{display:inline-block;padding:9px 14px;border:1px solid var(--line);border-radius:8px}
.case-study{border-top:1px solid var(--line);padding-top:14px;margin-top:20px}
.case-study h3{margin-top:0}
.case-study dl{display:grid;grid-template-columns:minmax(94px,auto) 1fr;gap:6px 14px;margin:10px 0}
.case-study dt{font-weight:600;color:var(--gold)}
.case-study dd{margin:0}
.proof-claim .scope{margin-top:0;color:var(--dim)}
.stewardship{margin-top:54px;padding:22px 25px;border:1px solid var(--line);border-radius:14px;background:var(--card)}
.stewardship h2{border:0;margin-top:0;padding-top:0}
.stewardship li{margin-bottom:5px}
[id]{scroll-margin-top:64px}
.moved-anchor:not(:target){display:none}
nav.toc [aria-current],nav.toc .nav-section,.page-menu [aria-current]{color:var(--gold);text-decoration:underline}
footer{text-align:center;color:var(--dim);font:500 13px/1.6 system-ui,sans-serif;padding:30px 20px 50px;border-top:1px solid var(--line)}
@media (max-width:600px){body{font-size:16px}nav.toc{position:relative}.home-path-grid,.question-groups{grid-template-columns:minmax(0,1fr)}.hero{object-position:47% 42%}.stewardship{padding:18px}[id]{scroll-margin-top:12px}}
@media (max-width:480px){
  .walkthrough-table{overflow:visible}
  .walkthrough-table table,.walkthrough-table tbody,.walkthrough-table tbody tr,.walkthrough-table tbody th,.walkthrough-table td{display:block}
  .walkthrough-table thead{position:absolute;width:1px;height:1px;overflow:hidden;clip-path:inset(50%)}
  .walkthrough-table tbody tr{padding:12px 14px;border-bottom:1px solid var(--line)}
  .walkthrough-table tbody tr:last-child{border-bottom:0}
  .walkthrough-table tbody th,.walkthrough-table td{padding:0;border:0;overflow-wrap:anywhere}
  .walkthrough-table tbody th{font-weight:600}
  .walkthrough-label{display:block;margin-top:7px;color:var(--dim);font:600 12px/1.4 system-ui,sans-serif}
}
@media (prefers-reduced-motion:reduce){html{scroll-behavior:auto}}
${page.root ? `.guide-chapter figure{margin:1rem 0}
.guide-chapter pre{margin:1rem 0;padding:14px;overflow:auto;max-width:100%;border:1px solid var(--line);border-radius:6px;background:var(--card);font-size:.85rem;line-height:1.5}
.guide-chapter pre code{overflow-wrap:normal}
.guide-chapter figcaption,.guide-chapter pre+figcaption{color:var(--dim)}
.guide-chapter dt{font-weight:600;margin-top:.6rem}
.guide-chapter dd{margin-inline-start:1rem}` : ''}
</style>
</head>
<body>
<a class="skip-link" href="#main-content">Skip to content</a>
<nav class="toc" aria-label="Main navigation"><ul>
${siteNav(page.file, navParent(page), page.root)}
</ul></nav>
${page.file === 'index.html' ? hero : `<header class="lead"><h1 class="paper-title">${esc(page.title)}</h1></header>`}
<main id="main-content" tabindex="-1">
${authoringMenu(page)}
${page.body}
${movedAnchors(page)}
</main>
<footer>Hope is here · <a href="${page.root ?? ''}glossary.html">Glossary</a> · <a href="${page.root ?? ''}stewardship.html">Credits and licence</a> · <a href="${page.root ?? ''}source.html">Application source</a> · <a href="${REPO}">Repository</a> · <a href="https://x.com/TanksAaron">@TanksAaron</a></footer>
<script>
function openLinkedSection() {
  const target = document.getElementById(location.hash.slice(1));
  if (target?.classList.contains('moved-anchor')) {
    location.replace(target.querySelector('a').href);
    return;
  }
  const disclosure = target?.closest('details.app, details.home-reading');
  if (disclosure && !disclosure.open) {
    disclosure.open = true;
    if (disclosure !== target) target.scrollIntoView();
  }
}
openLinkedSection();
window.addEventListener('hashchange', openLinkedSection);
</script>
</body>
</html>
`;

// Follow current destinations in authored links while retaining old URL fragments.
const directLinks = (html) => html.replace(/\bhref="([a-z-]+\.html)#([\w.-]+)"/g,
  (original, file, id) => {
    const target = legacyTargets.get(file)?.get(id);
    return target ? `href="${esc(target.href)}"` : original;
  });
const outputs = [
  ...pages.map((page) => [`docs/${page.file}`, directLinks(renderPage(page))]),
  ...readEncounterGuide(repo, esc, pageMenu).map((page) => [`docs/${page.file}`, renderPage(page)]),
  ['docs/source.html', renderSourceCatalog(sourceFiles)],
];
const pageIds = new Map(outputs.map(([file, contents]) => {
  const ids = [...contents.matchAll(/<\w+[^>]*\sid="([^"]+)"/g)].map(([, id]) => id);
  const unique = new Set(ids);
  if (unique.size !== ids.length) throw new Error(`${file} contains duplicate anchors`);
  return [file, unique];
}));
for (const [file, contents] of outputs) {
  for (const [, href] of contents.matchAll(/<(?:a|img|source|video)\s[^>]*?\s?(?:href|src|poster)="([^"]+)"/g)) {
    if (/^(?:[a-z]+:|\/\/)/i.test(href)) continue;
    const [target, fragment] = href.split('#', 2).map(decodeURIComponent);
    const resolved = target ? path.posix.join(path.posix.dirname(file), target) : file;
    if (fragment ? !pageIds.get(resolved)?.has(fragment)
      : !pageIds.has(resolved) && !fs.existsSync(path.join(repo, resolved))) {
      throw new Error(`${file} has a broken local link to ${href}`);
    }
  }
}
const check = process.argv.includes('--check');
let stale = false;
for (const [file, contents] of outputs) {
  const target = path.join(repo, file);
  if (check) {
    const same = fs.existsSync(target) && fs.readFileSync(target, 'utf8') === contents;
    console.log(`site: ${file} ${same ? 'matches' : 'DIFFERS FROM'} a fresh build`);
    stale ||= !same;
  } else {
    fs.writeFileSync(target, contents);
    console.log(`site: wrote ${file} (${Buffer.byteLength(contents).toLocaleString('en')} bytes)`);
  }
}
if (stale) process.exitCode = 1;
