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
const text = (n) => esc(n.text.trim().replace(/\s+/g, ' '));
const paras = (n) => n.children.filter((c) => c.tag === 'p').map((c) => `<p>${esc(c.text.trim().replace(/\s+/g, ' '))}</p>`).join('');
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
const pageMenu = (label, items) => `<nav class="page-menu" aria-label="${esc(label)}"><ul>${items.map(([href, name]) =>
  `<li><a href="${esc(href)}">${esc(name)}</a></li>`).join('')}</ul></nav>`;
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
const desc = 'Aaron Alderman’s collaborative research on admission, Encounter authoring, the Lightning method, and how the application suite fits together. Includes the Christian Stewardship Covenant and inspectable proofs.';

const hero = `<div class="hero-frame">
  <img class="hero" src="hero.jpg" alt="${esc(byId.hero.attrs.alt)}">
  <h1 class="hero-wordmark" aria-label="Hope is here"><span class="script" aria-hidden="true">Hope</span><span class="roman" aria-hidden="true">is here</span></h1>
</div>
<header class="lead">
  <h2 class="paper-title">${esc(t.title)}</h2>
  <p class="by">${esc(t.authors)}</p>
  <p class="direction">${esc(t.direction)}</p>
  <p class="edition">Version ${esc(t.version)} · ${esc(t.date)}</p>
</header>`;

const pages = [
  { file: 'index.html', title: 'Home', body: `
<p class="walkthrough-link"><a href="care.html#s-church-ai-handover">Church on the Air · Can the operator carry on without the AI?</a></p>
<p class="walkthrough-link"><a href="care.html#s-responsible-help">Parent–child case · How responsible help changes with capacity</a></p>
<section class="thesis" id="key1">
  <h2>${esc(thesis.attrs.title)}</h2>
  <div class="src">${esc(thesis.attrs.author)} · <a href="${esc(thesis.attrs.url)}">${esc(thesis.attrs.date)}, on X</a> ${badge(thesis.attrs.kind)}</div>
  ${paras(thesis)}
</section>
<p class="src2">The text above preserves the original conjecture. Read the current <a href="model.html#s-burden-accounting">burden-accounting qualification</a> and <a href="model.html#s-falsification">test of a shared mechanism</a>.</p>

${section('s-preface')}
<p class="walkthrough-link"><a href="walkthrough.html">Explore how the applications fit together →</a></p>
<p class="src2"><a href="evidence.html#s-intake-checks">What v0.4.2 verifies and what still needs independent verification</a></p>
` },
  { file: 'theory.html', title: 'Theory', body: `
${section('s-programme')}
${all('claim').filter((claim) => claim.attrs.id.startsWith('programme-')).map((claim) =>
  `<article class="case-study" id="${esc(claim.attrs.id)}"><h3>${esc(claim.attrs.title)} ${badge(claim.attrs.kind)}</h3>
<p>${text(claim)}</p>
${claim.attrs.source ? `<p class="src2">${esc(claim.attrs.source)}</p>` : ''}
${claim.attrs.test ? `<dl><dt>Test</dt><dd>${esc(claim.attrs.test)}</dd><dt>Refusal</dt><dd>${esc(claim.attrs.kill)}</dd></dl>` : ''}
${proofs(claim)}</article>`).join('')}

${section('s-organizational-care')}
<p class="src2"><a href="evidence.html#proof-organizational-care">Shared Encounter test</a> · <a href="care.html#s-ai-care">AI example and evidence</a> · <a href="corrections.html#s-duty-after-change">Australian family law example and proposed duties</a></p>
${section('s-relational-model')}

${section('s-kinds')}
${table(['Kind', 'Meaning', 'How it moves'], all('kind').map((k) => [badge(k.attrs.id) + (k.attrs.alias ? ` <span class="src2">also: ${esc(k.attrs.alias)}</span>` : ''), text(k), esc(k.attrs.moves)]))}

${section('s-meta')}
<div class="loop">distinctions → admission → relations → motion → histories → detection → records → revised bounds → distinctions</div>
${table(['Primitive', 'Meaning'], all('primitive').map((p) => [esc(p.attrs.id.replace('-rule', '').replace('-p', '')), text(p)]))}
<div class="grid">
${all('principle').map((p) => `<div class="card" id="${esc(p.attrs.id)}"><div class="id">${esc(p.attrs.id)}${badge(p.attrs.kind)}</div><h3>${esc(p.attrs.title)}</h3><p>${text(p)}</p>${p.attrs.source ? `<div class="src2">${esc(p.attrs.source)}</div>` : ''}${proofs(p)}${p.attrs.id === 'M12' ? '<p><a href="frontier.html#s-sealing-and-grace">Sealing and grace</a></p>' : ''}</div>`).join('\n')}
</div>
<h3>What M11 and M12 are not</h3>
${table(['Principle', 'Is not', 'Because', 'Proved by'], all('distinction').map((d) => [esc(d.attrs.of), esc(d.attrs.from) + (d.attrs.kind ? badge(d.attrs.kind) : ''), text(d), proofs(d)]))}

${section('s-bridges')}
${table(['From', 'To', 'Kind', 'Bridge', 'Source'], all('bridge').map((b) => [esc(b.attrs.from), esc(b.attrs.to), badge(b.attrs.kind), text(b), esc(b.attrs.source || '')]))}
<h3>Ostrom's design principles and the formation norms</h3>
${table(['Design principle (Ostrom 1990)', 'Formation norm'], all('correspondence').map((c) => [esc(c.attrs.principle), esc(c.attrs.norm)]))}

${pageMenu('Continue reading', [['model.html', 'Model, predictions and levels'], ['frontier.html', 'Open questions']])}
` },
  { file: 'model.html', title: 'Model and Predictions', body: `
${section('s-candidate')}
${section('s-burden-accounting')}
${section('s-falsification')}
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
  { file: 'frontier.html', title: 'Research Frontier', body: `
${section('s-frontier')}
${table(['Evidence', 'What it can do', 'Proved by'], all('evidence').map((e) => [esc(e.attrs.id.replace('e-', '')), esc(e.attrs.does), proofs(e)]))}
${section('s-l1-correction')}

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
${pageMenu('Continue exploring', [['applications.html', 'Browse the catalogue'], ['method.html', 'Read the authoring method'], ['evidence.html', 'Inspect the proofs']])}
` },
  { file: 'method.html', title: 'Encounter and the Lightning Method', body: `

${section('s-authoring')}
<ol class="method-steps">${all('methodStep').map((step) =>
  `<li id="${esc(step.attrs.id)}"><strong>${esc(step.attrs.title)}</strong><p>${text(step)}</p></li>`).join('')}</ol>
<h3>Worked applications</h3>
${all('caseStudy').map((example) => `<article class="case-study" id="${esc(example.attrs.id)}">
<h3>${esc(example.attrs.title)}</h3><p>${text(example)}</p><dl>
<dt>Context</dt><dd>${esc(example.attrs.context)}</dd><dt>Capabilities</dt><dd>${esc(example.attrs.capabilities)}</dd>
<dt>Composition</dt><dd>${esc(example.attrs.composition)}</dd>
</dl><p class="src2">${applicationLink(example.attrs.application, 'applications.html')} · ${esc(example.attrs.evidence)}</p></article>`).join('')}
${publicationSection('compiler-guide')}
` },
  { file: 'applications.html', title: 'Application Catalogue', body: `

${section('s-applications')}
${pageMenu('Application families', all('appGroup').map((group) => ['#' + group.attrs.id, group.attrs.title]))}
${all('appGroup').map(renderFamily).join('')}
` },
  { file: 'care.html', title: 'Care, Kingdom and The Field', body: `

${section('s-ai-care')}
<p class="src2"><a href="#s-church-ai-handover">Church on the Air handover</a></p>
${renderChurchAIHelp()}
<p class="src2"><a href="#s-care-comparison">Compare the two Encounter cases</a> · <a href="theory.html#s-organizational-care">The general principle of organizational care</a></p>
${renderCareComparison()}
${section('s-functional-care')}
<p class="src2"><a href="${esc(byId['ref-shared-hundred-agents'].attrs.url)}">The hundred-agent thought experiment</a> · <a href="${esc(byId['ref-shared-care-model'].attrs.url)}">The relational care and trust discussion</a></p>
${renderResponsibleHelp()}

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
  { file: 'evidence.html', title: 'Proofs and Verification', body: `
<p class="src2"><a href="#proof-church-ai-help">Church on the Air handover proofs</a> · <a href="care.html#s-church-human-trial">Witnessed human trial still needed</a></p>
<p class="src2"><a href="#proof-responsible-help">Parent–child case proofs</a> · <a href="care.html#s-responsible-help-judgement">What still needs human judgement</a></p>
${section('s-intake-checks')}
${section('s-independent-verification')}
<p class="src2"><a href="frontier.html#s-frontier">Inspect the frontier rules</a> · <a href="model.html#s-falsification">Read the proposed test of a shared mechanism</a></p>
${section('s-proofs')}
<div class="grid">${all('proofClaim').map((claim) => `<article class="card proof-claim" id="${esc(claim.attrs.id)}">
<h3>${esc(claim.attrs.title)}</h3><p class="src2 scope">${esc(claim.attrs.scope)}</p>
<p>${text(claim)}</p>${proofs(claim)}</article>`).join('')}</div>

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

const movedFrom = {
  'theory.html': ['model.html'],
  'frontier.html': ['corrections.html'],
  'applications.html': ['walkthrough.html', 'method.html', 'care.html'],
  'evidence.html': ['captures.html', 'public-work.html', 'stewardship.html'],
};
const movedAnchors = (from) => pages.filter(({ file }) =>
  from === 'index.html' ? file !== from : movedFrom[from]?.includes(file)
).flatMap(({ file, title, body }) =>
  [...body.matchAll(/\bid="([\w.-]+)"/g)].map(([, id]) =>
    `<p class="moved-anchor" id="${id}"><a href="${file}#${id}">Continue in ${esc(title)}</a></p>`)
).join('');
const navigation = [
  ['Home', 'index.html'], ['Walkthrough', 'walkthrough.html'], ['Applications', 'applications.html'],
  ['Research', [['Theory', 'theory.html'], ['Model and predictions', 'model.html'], ['Encounter and Lightning', 'method.html'],
    ['Care, Kingdom and The Field', 'care.html'], ['Frontier', 'frontier.html'], ['Corrections', 'corrections.html']]],
  ['Evidence', [['Proofs and verification', 'evidence.html'], ['Public trail and references', 'public-work.html']]],
  ['About', [['Stewardship and authorship', 'stewardship.html'], ['Application source', 'source.html']]],
];
const siteNav = (current) => {
  const link = (label, file) => `<a href="${file}"${file === current ? ' aria-current="page"' : ''}>${label}</a>`;
  return navigation.map(([label, target]) => typeof target === 'string'
    ? `<li>${link(label, target)}</li>`
    : `<li><details class="nav-group"><summary${target.some(([, file]) => file === current) ? ' class="current-group"' : ''}>${label}</summary>
<ul>${target.map(([name, file]) => `<li>${link(name, file)}</li>`).join('')}</ul></details></li>`).join('');
};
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
@font-face{font-family:Allura;src:url("fonts/Allura-Regular.ttf") format("truetype");font-weight:400;font-display:swap}
@font-face{font-family:Cinzel;src:url("fonts/Cinzel-Variable.ttf") format("truetype");font-weight:400 900;font-display:swap}
:root{--night:#070d22;--deep:#0d1838;--ink:#e9ecf5;--dim:#a9b3cf;--gold:#e7c46b;--gold2:#b8913a;--line:rgba(231,196,107,.22);--card:rgba(255,255,255,.035)}
*{box-sizing:border-box}
html{scroll-behavior:smooth}
body{margin:0;background:radial-gradient(ellipse at 50% -10%,#1b2f6b 0%,var(--deep) 38%,var(--night) 75%);color:var(--ink);font:17px/1.62 "Iowan Old Style","Palatino Linotype",Palatino,Georgia,serif;-webkit-font-smoothing:antialiased}
a{color:var(--gold)}a:hover{color:#fff}
.hero-frame{position:relative;display:grid;isolation:isolate;place-items:center;min-height:clamp(300px,51vw,680px);overflow:hidden;border-bottom:1px solid var(--line)}
.hero{position:absolute;inset:0;width:100%;height:100%;object-fit:cover;object-position:50% 42%;z-index:-2}
.hero-frame::before{content:"";position:absolute;inset:0;background:radial-gradient(ellipse at 50% 52%,rgba(5,11,27,.55),transparent 74%),linear-gradient(0deg,rgba(4,9,23,.42),transparent 50%);z-index:-1}
.hero-wordmark{margin:0;padding:26px 16px 12px;display:grid;text-align:center;color:#ffe9ae;text-shadow:0 3px 18px #050c21,0 1px 2px #050c21}
.hero-wordmark .script{font:400 clamp(107px,16vw,224px)/.78 Allura,"Segoe Script",cursive}
.hero-wordmark .roman{font:650 clamp(33px,6.4vw,88px)/1.1 Cinzel,Georgia,serif;text-transform:uppercase;letter-spacing:.17em;padding-left:.17em}
header.lead{max-width:860px;margin:0 auto;padding:34px 24px 22px;text-align:center}
header.lead .paper-title{font-size:clamp(27px,4.5vw,45px);line-height:1.14;margin:0 0 14px;padding:0;border:0;font-weight:600}
header.lead .by{color:var(--ink);font-size:16px;margin-bottom:8px}
header.lead .direction{max-width:620px;margin:0 auto 8px;color:var(--dim);font-size:15px}
header.lead .edition{margin:0;color:var(--dim);font:500 12px/1.5 system-ui,sans-serif}
nav.toc{position:sticky;top:0;z-index:5;backdrop-filter:blur(8px);background:rgba(7,13,34,.82);border-bottom:1px solid var(--line)}
nav.toc>ul{list-style:none;margin:0 auto;padding:10px 16px;display:flex;flex-wrap:wrap;gap:6px 18px;justify-content:center;max-width:1080px;font:500 13px/1.4 system-ui,sans-serif}
.nav-group{position:relative}
.nav-group summary{cursor:pointer;color:var(--ink)}
.nav-group summary.current-group{color:var(--gold)}
.nav-group ul{list-style:none;margin:8px 0 0;padding:8px;position:absolute;inset-inline-end:0;min-width:206px;background:var(--night);border:1px solid var(--line);border-radius:8px;box-shadow:0 8px 24px #0008}
.nav-group li a{display:block;padding:6px 8px}
.page-menu ul{padding:0;list-style:none;display:flex;flex-wrap:wrap;gap:8px 16px;font:500 14px/1.5 system-ui,sans-serif}
nav.toc a{color:var(--dim);text-decoration:none}nav.toc a:hover{color:var(--gold)}
main{max-width:860px;margin:0 auto;padding:8px 24px 80px}
h2{font-size:28px;font-weight:600;margin:64px 0 14px;padding-top:8px;border-top:1px solid var(--line);color:#fff}
h3{font-size:19px;margin:26px 0 6px;color:var(--gold)}
p{margin:0 0 14px}
.thesis{margin:30px 0 10px;padding:28px 30px;border:1px solid var(--line);border-radius:14px;background:linear-gradient(180deg,rgba(231,196,107,.08),rgba(231,196,107,.02))}
.thesis h2{border:0;margin:0 0 6px;padding:0;font-size:25px}
.thesis .src{font:500 13px/1.4 system-ui,sans-serif;color:var(--dim);margin-bottom:16px}
.thesis p:last-of-type{font-size:21px;color:var(--gold);margin-top:18px}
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
table{border-collapse:collapse;width:100%;font-size:15px}
th,td{text-align:left;padding:9px 12px;vertical-align:top;border-bottom:1px solid rgba(255,255,255,.06)}
th{font:600 12px/1.3 system-ui,sans-serif;letter-spacing:.06em;text-transform:uppercase;color:var(--gold);background:rgba(231,196,107,.06)}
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
nav.toc [aria-current]{color:var(--gold);text-decoration:underline}
footer{text-align:center;color:var(--dim);font:500 13px/1.6 system-ui,sans-serif;padding:30px 20px 50px;border-top:1px solid var(--line)}
@media (max-width:600px){body{font-size:16px}.thesis{padding:20px}nav.toc{position:relative}.nav-group{position:static}.nav-group ul{inset-inline:16px;top:100%;margin:0}.hero{object-position:47% 42%}.stewardship{padding:18px}[id]{scroll-margin-top:12px}}
@media (prefers-reduced-motion:reduce){html{scroll-behavior:auto}}
</style>
</head>
<body>
${page.file === 'index.html' ? hero : `<header class="lead"><h1 class="paper-title">${esc(page.title)}</h1></header>`}
<nav class="toc" aria-label="Reading paths"><ul>
${siteNav(page.file)}
</ul></nav><main>
${page.body}
${movedAnchors(page.file)}
</main>
<footer>Hope is here · <a href="source.html">Application source</a> · <a href="${REPO}">Repository</a> · <a href="https://x.com/TanksAaron">@TanksAaron</a></footer>
<script>
function openLinkedApplication() {
  const target = document.getElementById(location.hash.slice(1));
  if (target?.classList.contains('moved-anchor')) {
    location.replace(target.querySelector('a').href);
    return;
  }
  if (target instanceof HTMLDetailsElement && target.classList.contains('app')) target.open = true;
}
openLinkedApplication();
window.addEventListener('hashchange', openLinkedApplication);
const navGroups = [...document.querySelectorAll('.nav-group')];
document.addEventListener('click', (event) => {
  navGroups.filter((group) => !group.contains(event.target)).forEach((group) => { group.open = false; });
});
document.addEventListener('keydown', (event) => {
  const active = document.activeElement?.closest('.nav-group[open]');
  if (event.key === 'Escape' && active) {
    active.open = false;
    active.querySelector('summary').focus();
  }
});
</script>
</body>
</html>
`;

const outputs = [
  ...pages.map((page) => [`docs/${page.file}`, renderPage(page)]),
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
