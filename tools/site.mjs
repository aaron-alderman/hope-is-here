// Inspect the Encounter-built site and its embedded source before admission.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseXml } from './xml.mjs';
import { decodeMarkup, readSourceFiles, sourceCatalogueMatches } from './source.mjs';

const repo = fileURLToPath(new URL('..', import.meta.url));
const docs = path.join(repo, 'docs');
const read = (file) => fs.readFileSync(path.join(repo, file), 'utf8');
const definitions = ['landing', 'theory', 'authoring', 'method', 'assurance'].map((name) => 'theory/' + name + '-pages.xml');
const routes = definitions.flatMap((file) => parseXml(read(file), file, { mixedContent: true }).children
  .filter((node) => node.tag === 'page').map((node) => node.attrs.file));
routes.push('source.html', ...fs.readdirSync(path.join(docs, 'encounter-guide/help'))
  .filter((name) => name.endsWith('.xml')).sort().map((name) => 'encounter-guide/docs/' + name.replace(/\.xml$/, '.html')));
if (new Set(routes).size !== routes.length) throw new Error('Duplicate declared site route');
const rendered = new Map(routes.map((file) => [file, read('docs/' + file)]));
const anchors = new Map([...rendered].map(([file, html]) => {
  const ids = [...html.matchAll(/<\w+[^>]*\sid="([^"]+)"/g)].map((match) => decodeMarkup(match[1]));
  const unique = new Set(ids);
  if (unique.size !== ids.length) throw new Error(file + ' contains duplicate anchors');
  return [file, unique];
}));
for (const [file, html] of rendered) {
  for (const [, value] of html.matchAll(/<(?:a|img|source|video)\s[^>]*?\s?(?:href|src|poster)="([^"]+)"/g)) {
    const href = decodeMarkup(value);
    if (/^(?:[a-z]+:|\/\/)/i.test(href)) continue;
    const [target, fragment] = href.split('#', 2).map(decodeURIComponent);
    const resolved = target ? path.posix.normalize(path.posix.join(path.posix.dirname(file), target)) : file;
    if (resolved.startsWith('../') || resolved === '..' ||
      (fragment ? !anchors.get(resolved)?.has(fragment)
        : !rendered.has(resolved) && !fs.existsSync(path.join(docs, resolved)))) {
      throw new Error(file + ' has a broken local link to ' + href);
    }
  }
}
if (!sourceCatalogueMatches(repo, readSourceFiles(repo), rendered.get('source.html'))) {
  throw new Error('The source catalogue differs from its declared source files or aliases');
}
console.log('site: checked ' + rendered.size + ' Encounter-built routes and the embedded source catalogue');
