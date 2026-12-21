import fs from 'node:fs';
import path from 'node:path';
import { parseRel } from '../encounter/enc.mjs';

const inventory = 'encounter/site/catalogue-records.rel';
const utf8 = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true });
const entities = {
  amp: '&', lt: '<', gt: '>', quot: '"', apos: "'", '#39': "'", '#x27': "'",
};

export function decodeMarkup(value) {
  return value.replace(/&(amp|lt|gt|quot|apos|#39|#x27);/g, (_, atom) => entities[atom]);
}

function catalogueFacts(repo) {
  return parseRel(fs.readFileSync(path.join(repo, inventory), 'utf8')
    .split('\n').filter((line) => !line.startsWith('//')).join('\n'), inventory);
}

export function readSourceFiles(repo) {
  const facts = catalogueFacts(repo);
  const root = fs.realpathSync(repo);
  const groups = facts.filter(([s, p]) => s === '//catalogue' && p === 'section');
  const paths = new Set();
  return groups.flatMap(([, , group]) => facts.filter(([s, p]) => s === group && p === 'file').map(([, , file]) => {
    if (paths.has(file) || file.split('/').some((piece) => !piece || piece === '..' || piece === '.')) {
      throw new Error('Invalid catalogue path ' + file);
    }
    const candidate = path.join(root, file);
    const resolved = fs.realpathSync(candidate);
    if (!fs.lstatSync(candidate).isFile() || path.relative(root, resolved).split(path.sep)[0] === '..' || path.isAbsolute(path.relative(root, resolved))) {
      throw new Error('Catalogue source is outside its declared root or is not a regular file: ' + file);
    }
    paths.add(file);
    return { group, path: file, text: utf8.decode(fs.readFileSync(resolved)) };
  }));
}

export function sourceCatalogueMatches(repo, files, html) {
  const facts = catalogueFacts(repo);
  const groups = facts.filter(([s, p]) => s === '//catalogue' && p === 'section')
    .map(([, , id]) => id).filter((id) => files.some((file) => file.group === id));
  const titles = new Map(facts.filter(([, p]) => p === 'title').map(([s, , o]) => [s, o]));
  const sections = [...html.matchAll(/<section id="([^"]+)">\s*<h2>([^<]+)<\/h2>([\s\S]*?)<\/section>/g)];
  if (sections.length !== groups.length) return false;
  const countDetails = [...html.matchAll(/<details\b/g)].length;
  if (countDetails !== files.length) return false;

  return sections.every(([, id, title, body], i) => {
    if (id !== groups[i] || decodeMarkup(title) !== titles.get(id)) return false;
    const expected = files.filter((file) => file.group === id);
    const entries = [...body.matchAll(/<details id="([^"]+)">\s*<summary><code>([^<]+)<\/code><\/summary>\s*<pre><code>([\s\S]*?)<\/code><\/pre>\s*<\/details>/g)];
    if (entries.length !== expected.length || !entries.every(([, id, label, contents], j) =>
      decodeMarkup(id) === 'source-' + expected[j].path && decodeMarkup(label) === expected[j].path
      && decodeMarkup(contents) === expected[j].text)) return false;
    const found = [...body.matchAll(/<a\b([^>]+)>([^<]+)<\/a>/g)].flatMap(([, markup, label]) => {
      const attrs = Object.fromEntries([...markup.matchAll(/([\w-]+)="([^"]*)"/g)].map(([, key, value]) => [key, value]));
      return attrs.class === 'former-source' ? [[attrs.href, attrs.id, label]] : [];
    });
    const names = expected.flatMap((file) => facts.filter(([s, p]) => s === file.path && p === 'formerName')
      .map(([, , alias]) => ['#' + encodeURIComponent('source-' + file.path), 'source-' + alias, 'Open ' + file.path]));
    return found.length === names.length && found.every((entry, j) =>
      entry.every((value, k) => typeof value === 'string' && decodeMarkup(value) === names[j][k]));
  });
}
