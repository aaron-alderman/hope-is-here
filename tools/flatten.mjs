// theory/theory.xml -> theory/theory.rel (positive s/p/o facts, ready for the Temple fact space).
// Refuses, with file and line: unknown elements or attributes, missing required attributes,
// duplicate ids, dangling references, kind rules broken, negative predicates, unknown proofs.
// Usage: node tools/flatten.mjs [--check]   (--check compares with theory.rel instead of writing it)
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { readTheory, theorySources } from './theory.mjs';

const repo = fileURLToPath(new URL('..', import.meta.url));
const doc = readTheory(repo);

// ---------------------------------------------------------------- schema: tag -> [required, optional]
const SCHEMA = {
  theory: [['id', 'version', 'title'], ['date', 'authors', 'direction']],
  section: [['id', 'title'], ['mentions']],
  p: [[], []],
  kind: [['id', 'moves'], ['alias']],
  primitive: [['id'], []],
  principle: [['id', 'kind', 'title'], ['owners', 'source']],
  distinction: [['id', 'of', 'from'], ['kind']],
  bridge: [['id', 'from', 'to', 'kind'], ['source', 'test', 'kill']],
  correspondence: [['id', 'principle', 'norm'], []],
  synthesisEntry: [['id', 'proposition', 'expression'], []],
  claim: [['id', 'kind', 'title'], ['test', 'kill', 'source', 'owners']],
  scale: [['id', 'name', 'admission', 'maintenance', 'record'], []],
  prediction: [['id', 'kind', 'title', 'test', 'kill'], []],
  evidence: [['id', 'does'], []],
  remainder: [['id'], []],
  naming: [['id', 'kind'], ['source']],
  level: [['id', 'n', 'choir', 'name'], []],
  relation: [['id'], []],
  face: [['id', 'level', 'update', 'composition', 'observation', 'integrity'], []],
  profile: [['id', 'level', 'of', 'title'], ['kind']],
  instance: [['id', 'level', 'of', 'title'], ['uses']],
  system: [['id', 'level', 'relation'], []],
  promotion: [['id', 'of', 'requires'], []],
  module: [['file', 'level'], []],
  pattern: [['id'], ['terms', 'breach']],
  covenant: [['id', 'like', 'kind', 'binder', 'sign', 'text'], ['owners', 'exceptions']],
  link: [['s', 'p', 'o'], []],
  proof: [['ref'], []],
  carried: [['module'], []],
  thesis: [['id', 'kind', 'title', 'author', 'date', 'url', 'test', 'kill'], []],
  image: [['id', 'file', 'alt', 'source'], []],
  reference: [['id', 'group', 'url', 'title'], ['author']],
  appGroup: [['id', 'title'], []],
  application: [['id', 'title', 'group', 'stage', 'evidence'], ['related', 'url']],
  methodStep: [['id', 'title'], []],
  caseStudy: [['id', 'title', 'application', 'context', 'capabilities', 'composition', 'evidence'], []],
  suitePath: [['id', 'title', 'applications', 'handoff', 'status'], []],
  publicMilestone: [['id', 'title', 'reference', 'date'], ['artifact']],
  proofClaim: [['id', 'title', 'scope'], []],
  careExample: [['id', 'title', 'scope', 'institution', 'responder', 'action'], []],
  careCase: [['id', 'title', 'variant', 'expected'], []],
  helpCase: [['id', 'title', 'capacity', 'burden', 'expected'], []],
  helpResponse: [['id', 'title', 'response'], []],
  churchHelpCase: [['id', 'title', 'mode', 'variant', 'capacity', 'expected'], []],
  albumCase: [['id', 'title', 'choice', 'permission', 'expected'], ['record']],
  albumAccessCase: [['id', 'title', 'state', 'audience', 'viewer', 'actions', 'action', 'expected'], ['hasLink', 'savedCopy']],
  addressableCase: [['id', 'title', 'variant', 'expected'], []],
  cafeLifecycleCase: [['id', 'title', 'expected'], []],
  readingPlace: [['id', 'page', 'anchor'], []],
  readingPassage: [['id', 'fromPlace', 'toPlace', 'title'], []],
  readerEntry: [['id', 'page', 'question', 'why', 'answer', 'detail', 'detailLabel', 'source', 'sourceLabel'], ['place']],
  readerScene: [['id', 'entry', 'question', 'why', 'answer', 'detail', 'detailLabel', 'source', 'sourceLabel'], []],
  homeQuestionGroup: [['id', 'title', 'questions'], []],
  homePath: [['id', 'title', 'href', 'linkLabel', 'nextHref', 'nextLabel'], ['mentions']],
  theoryTopic: [['id', 'title', 'href'], []],
  glossaryEntry: [['id', 'title', 'linkLabel'], ['href', 'reference', 'definitionFirst']],
  readerGuarantee: [['id', 'reader', 'title', 'commitment', 'verified', 'pending'], ['artifact', 'recordHref', 'recordLabel']],
};
const NESTED = ['p', 'proof', 'carried'];
const CHILDREN = {
  theory: Object.keys(SCHEMA).filter((t) => t !== 'theory' && !NESTED.includes(t)),
  section: ['p'], thesis: ['p'], principle: ['proof'], distinction: ['proof'], evidence: ['proof'], covenant: ['proof'],
  claim: ['proof'], proofClaim: ['proof'], profile: ['carried'], instance: ['carried'], readerEntry: ['p'], readerScene: ['p'],
};
const REFS = { level: ['level'], of: ['level', 'profile', 'principle'], like: ['pattern'], uses: ['profile'], kind: ['kind'], related: ['application'], application: ['application'], applications: ['application'], reference: ['reference'], artifact: ['reference', 'proofClaim'], fromPlace: ['readingPlace'], toPlace: ['readingPlace'], entry: ['readerEntry'], questions: ['readerEntry', 'readerScene'], reader: ['readerEntry', 'readerScene'], mentions: ['glossaryEntry'] };
const FREE_OF = new Set(['promotion']);  // promotion.of names a link subject, not an element

const errs = [];
const fail = (node, msg) => errs.push(`${node.file}:${node.line}: ${msg}`);

// ---------------------------------------------------------------- structure
const ids = new Map();
const walk = (node, parent) => {
  const spec = SCHEMA[node.tag];
  if (!spec) { fail(node, `unknown element <${node.tag}>`); return; }
  if (parent && !(CHILDREN[parent.tag] || []).includes(node.tag)) fail(node, `<${node.tag}> may not appear inside <${parent.tag}>`);
  const [req, opt] = spec;
  for (const a of req) if (!(a in node.attrs)) fail(node, `<${node.tag}> needs ${a}`);
  for (const a of Object.keys(node.attrs)) if (!req.includes(a) && !opt.includes(a)) fail(node, `<${node.tag}> has unknown attribute ${a}`);
  const id = node.attrs.id || (node.tag === 'module' ? node.attrs.file : null);
  if (id) {
    const first = ids.get(id);
    if (first) fail(node, `duplicate id ${id} (first at ${first.file}:${first.line})`);
    else ids.set(id, node);
  }
  for (const c of node.children) walk(c, node);
};
walk(doc, null);

const guaranteesByReader = new Map();
const check = (node) => {
  for (const [a, tags] of Object.entries(REFS)) {
    if (!(a in node.attrs) || (node.tag === 'kind' && a === 'kind') || (a === 'of' && FREE_OF.has(node.tag))) continue;
    if (node.tag === 'module' && a === 'level' && node.attrs.level === 'outside') continue;
    for (const v of node.attrs[a].split(/\s+/)) {
      const t = ids.get(v);
      if (!t || !tags.includes(t.tag)) fail(node, `${a}="${v}" does not name a ${tags.join(' or ')}`);
    }
  }
  if (node.tag === 'carried' && !ids.has(node.attrs.module)) fail(node, `carried module ${node.attrs.module} is not declared as a <module>`);
  if (node.tag === 'module' && !fs.existsSync(path.join(repo, 'encounter', node.attrs.file))) fail(node, `module file encounter/${node.attrs.file} does not exist`);
  if (node.tag === 'image' && !fs.existsSync(path.join(repo, node.attrs.file))) fail(node, `image ${node.attrs.file} does not exist`);
  if (node.tag === 'readingPlace' &&
      (!/^[a-z][a-z-]*\.html$/.test(node.attrs.page ?? '') || !ids.has(node.attrs.anchor))) {
    fail(node, 'a reading place needs a local page and a declared anchor');
  }
  if (node.tag === 'readingPassage' &&
      (!ids.has(node.attrs.fromPlace) || !ids.has(node.attrs.toPlace) || !node.attrs.title?.trim())) {
    fail(node, 'a reading passage needs two named places and a reader-facing label');
  }
  if (node.tag === 'homePath') {
    const { href, linkLabel, nextHref, nextLabel, title } = node.attrs;
    if (![href, nextHref].every((link) => /^[a-z][a-z-]*\.html(?:#[\w.-]+)?$/.test(link ?? '')) ||
        ![node.text, title, linkLabel, nextLabel].every((value) => value?.trim())) {
      fail(node, 'a home path needs an introduction and two labelled local destinations');
    }
  }
  if (node.tag === 'theoryTopic' &&
      (!/^[a-z][a-z-]*-technical\.html$/.test(node.attrs.href ?? '') || !node.text.trim() || !node.attrs.title?.trim())) {
    fail(node, 'a theory topic needs a heading, an introduction and a technical page');
  }
  if (node.tag === 'glossaryEntry') {
    const { href, reference, title, linkLabel, definitionFirst } = node.attrs;
    if ((Boolean(href) === Boolean(reference)) ||
        (href && !/^[a-z][a-z-]*\.html(?:#[\w.-]+)?$/.test(href)) ||
        ![node.text, title, linkLabel].every((value) => value?.trim()) ||
        (definitionFirst !== undefined && definitionFirst !== 'true')) {
      fail(node, 'a glossary entry needs a definition and one labelled destination');
    }
  }
  if (node.tag === 'readerEntry' &&
      (!/^[a-z][a-z-]*\.html$/.test(node.attrs.page ?? '') ||
       (node.attrs.place && ids.get(node.attrs.place)?.tag !== 'readingPlace') ||
       !node.children.some((child) => child.tag === 'p' && child.text.trim()))) {
    fail(node, 'a reader entry needs a local page, an opening paragraph, and a valid reading place when supplied');
  }
  if (node.tag === 'readerScene' &&
      (ids.get(node.attrs.entry)?.tag !== 'readerEntry' ||
       !node.children.some((child) => child.tag === 'p' && child.text.trim()))) {
    fail(node, 'a reader scene needs one reader entry and a story');
  }
  if (node.tag === 'readerGuarantee') {
    const { id, reader, commitment, verified, pending, artifact, recordHref, recordLabel } = node.attrs;
    if (![commitment, verified, pending].every((value) => value?.trim())) {
      fail(node, 'a reader guarantee needs a commitment, evidence status and remaining work');
    }
    if ((!artifact && !recordHref) || (artifact && !artifact.split(/\s+/).every((ref) => ids.get(ref)?.tag === 'proofClaim')) ||
        ((recordHref !== undefined || recordLabel !== undefined) &&
         (!/^[a-z][a-z-]*\.html(?:#[\w.-]+)?$/.test(recordHref ?? '') || !recordLabel?.trim()))) {
      fail(node, 'a reader guarantee needs a proof claim or a labelled local evidence record');
    }
    if (guaranteesByReader.has(reader)) fail(node, `duplicate guarantee for ${reader}`);
    const [detailPage, detailId] = (ids.get(reader)?.attrs.detail ?? '').split('#');
    if (!/^[a-z][a-z-]*-technical\.html$/.test(detailPage) || detailId !== id) {
      fail(node, 'the story’s technical link must point to this guarantee');
    }
    guaranteesByReader.set(reader, node);
  }
  if (node.attrs.url && !/^https:\/\//.test(node.attrs.url)) fail(node, `url must be https: ${node.attrs.url}`);
  if (node.tag === 'application' && ids.get(node.attrs.group)?.tag !== 'appGroup') {
    fail(node, `group="${node.attrs.group}" does not name an application group`);
  }
  if (node.tag === 'proofClaim' && !node.children.some((child) => child.tag === 'proof')) {
    fail(node, 'proof claim needs an audited theorem or a declared Encounter process');
  }
  node.children.forEach(check);
};
check(doc);
for (const node of doc.children) {
  if (['readerEntry', 'readerScene'].includes(node.tag) &&
      (!node.attrs.answer?.trim() || !guaranteesByReader.has(node.attrs.id))) {
    fail(node, 'each reader question needs a plain answer and a linked technical guarantee');
  }
}

// ---------------------------------------------------------------- kind rules (M2, at the fact level)
const needs = { established: ['source'], obstruction: ['source'], conjecture: ['test', 'kill'], result: ['source'], norm: ['owners'] };
for (const n of ids.values()) {
  const k = n.attrs.kind; if (!k || n.tag === 'kind') continue;
  for (const a of needs[k] || []) {
    const ok = a in n.attrs || (k === 'obstruction' && n.children.some((c) => c.tag === 'proof'));
    if (!ok) fail(n, `${n.tag} ${n.attrs.id} is a ${k} and needs ${a}`);
  }
}

// ---------------------------------------------------------------- proof references
const audit = path.join(repo, 'lean/Audit.lean');
const leanNames = fs.existsSync(audit) ? new Set([...fs.readFileSync(audit, 'utf8').matchAll(/#print axioms (\S+)/g)].map((m) => m[1])) : null;
const procNames = new Set();
for (const n of ids.values()) if (n.tag === 'module') {
  const f = path.join(repo, 'encounter', n.attrs.file);
  if (fs.existsSync(f)) for (const m of fs.readFileSync(f, 'utf8').matchAll(/^process ([\w.]+):/gm)) procNames.add(m[1]);
}
const proofCheck = (node) => {
  if (node.tag === 'proof') {
    const [scheme, name] = node.attrs.ref.split(/:(.+)/);
    if (scheme === 'lean') { if (!leanNames) fail(node, 'lean/Audit.lean not found'); else if (!leanNames.has(name)) fail(node, `Lean theorem ${name} is not in the audit`); }
    else if (scheme === 'module') { if (!procNames.has(name)) fail(node, `Encounter process ${name} does not exist`); }
    else fail(node, `unknown proof scheme ${scheme}`);
  }
  node.children.forEach(proofCheck);
};
proofCheck(doc);

// ---------------------------------------------------------------- flatten to positive facts
const facts = [];
const NEG = /^(not|no|non|un)[A-Z_-]|^not$/;
const fact = (s, p, o, node) => { if (NEG.test(p)) fail(node, `predicate ${p} is negative; facts are positive only`); facts.push([s, p, String(o)]); };
const flatten = (node, parentId) => {
  if (node.tag === 'theory') { for (const [a, v] of Object.entries(node.attrs)) if (a !== 'id') fact(node.attrs.id, a, v, node); node.children.forEach((c) => flatten(c, node.attrs.id)); return; }
  if (node.tag === 'link') { fact(node.attrs.s, node.attrs.p, node.attrs.o, node); return; }
  if (node.tag === 'proof') { fact(parentId, 'provedBy', node.attrs.ref, node); return; }
  if (node.tag === 'carried') { fact(parentId, 'carriedBy', node.attrs.module, node); return; }
  if (node.tag === 'module') { fact(node.attrs.file, 'a', 'module', node); fact(node.attrs.file, 'level', node.attrs.level, node); return; }
  const id = node.attrs.id;
  fact(id, 'a', node.tag, node);
  const inherited = node.attrs.like ? Object.fromEntries(Object.entries(ids.get(node.attrs.like)?.attrs || {}).filter(([a]) => a !== 'id')) : {};
  for (const [a, v] of Object.entries({ ...inherited, ...node.attrs })) {
    if (a === 'id') continue;
    if (a === 'uses' || a === 'related' || a === 'applications') v.split(/\s+/).forEach((u) => fact(id, a, u, node));
    else fact(id, a, v, node);
  }
  const text = node.text.trim().replace(/\s+/g, ' ');
  if (text) fact(id, 'text', text, node);
  let k = 0;
  for (const c of node.children) {
    if (c.tag === 'p') fact(id, `p${++k}`, c.text.trim().replace(/\s+/g, ' '), c);
    else flatten(c, id);
  }
};
flatten(doc, null);
for (const n of ids.values()) if (n.tag === 'module') facts.push(['module.level', n.attrs.file, n.attrs.level]);

if (errs.length) { console.log(`theory.xml: ${errs.length} refusal(s)`); errs.forEach((e) => console.log('  ' + e)); process.exit(1); }

const q = (s) => JSON.stringify(s);
const body = facts.map((f) => `(${f.map(q).join(', ')})`).join('\n') + '\n';
const out = `# Generated from ${theorySources.join(', ')} by tools/flatten.mjs. Do not edit; edit the XML.\n` + body;
const digest = crypto.createHash('sha256').update(out).digest('hex');
const target = path.join(repo, 'theory/theory.rel');
if (process.argv.includes('--check')) {
  const same = fs.existsSync(target) && fs.readFileSync(target, 'utf8') === out;
  console.log(`theory.xml: ${facts.length} facts; ${same ? 'matches' : 'DIFFERS FROM'} theory.rel; sha256 ${digest}`);
  process.exit(same ? 0 : 1);
}
fs.writeFileSync(target, out);
console.log(`theory.xml: admitted. ${ids.size} subjects, ${facts.length} facts, 0 refusals. sha256 ${digest}`);
