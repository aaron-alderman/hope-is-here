import fs from 'node:fs';
import path from 'node:path';
import { parseXml } from './xml.mjs';

const packageSite = 'https://appdev.sourcerytech.com.au/game/encounter-packages/';
// These items ship with the wider toolchain, outside the bundled guide.
const packageLinks = new Set([
  'process-source-v1.html', 'process-source-v2.html', 'std-1.0.2.html',
  '../downloads/registry-client-linux-x64.zip',
  '../downloads/encounter-packages-windows-x64-1.0.2.zip',
  '../downloads/encounter-project-inventory-import-offline.html',
  '../downloads/encounter-project-inventory-import-offline.html.sha256',
]);
const elements = {
  para: 'p', code: 'code', filename: 'code', phrase: 'span', figure: 'figure',
  orderedlist: 'ol', itemizedlist: 'ul', thead: 'thead', tbody: 'tbody',
  tr: 'tr', th: 'th', td: 'td', variablelist: 'dl', varlistentry: 'div', term: 'dt',
};
const plain = (node) => node.content.map((part) => typeof part === 'string' ? part : plain(part)).join('');

export function readEncounterGuide(repo, escape, menu) {
  const sourceDir = path.join(repo, 'docs/encounter-guide/help');
  return fs.readdirSync(sourceDir).filter((name) => name.endsWith('.xml')).sort().map((name) => {
    const article = parseXml(fs.readFileSync(path.join(sourceDir, name), 'utf8'), name, { mixedContent: true });
    if (article.tag !== 'article') throw new Error(`Expected DocBook article in ${name}`);
    const info = article.children.find((child) => child.tag === 'info');
    const title = plain(info.children.find((child) => child.tag === 'title')).trim();
    const file = name.replace(/\.xml$/, '.html');
    const render = (node, parent = '', level = 2) => {
      const attrs = node.attrs;
      const id = attrs['xml:id'] ? ` id="${escape(attrs['xml:id'])}"` : '';
      const inner = node.content.map((part) =>
        typeof part === 'string' ? escape(part) : render(part, node.tag, level + (node.tag === 'section' ? 1 : 0))).join('');
      if (node.tag === 'section') return `<section${id}>${inner}</section>`;
      if (node.tag === 'title') {
        if (parent === 'figure') return `<figcaption>${inner}</figcaption>`;
        const heading = `h${Math.min(6, level - 1)}`;
        return `<${heading}>${inner}</${heading}>`;
      }
      if (node.tag === 'link') {
        const href = attrs['xlink:href'];
        if (!/^(?:https:\/\/|#|(?:\.\.\/downloads\/)?[\w.-]+(?:#[\w.-]+)?$)/.test(href)) {
          throw new Error(`Unsupported guide link in ${name}: ${href}`);
        }
        const target = packageLinks.has(href) ? new URL(href, packageSite + 'docs/').href : href;
        return `<a href="${escape(target)}">${inner}</a>`;
      }
      if (node.tag === 'listitem') {
        const tag = parent === 'varlistentry' ? 'dd' : 'li';
        return `<${tag}>${inner}</${tag}>`;
      }
      if (node.tag === 'emphasis') {
        const tag = attrs.role === 'bold' ? 'strong' : 'em';
        return `<${tag}>${inner}</${tag}>`;
      }
      if (['programlisting', 'screen', 'literallayout'].includes(node.tag)) {
        const label = attrs.language ? `${attrs.language} source` : node.tag === 'screen' ? 'Example output' : 'Example';
        return `<pre tabindex="0" aria-label="${escape(label)}"><code>${inner}</code></pre>`;
      }
      if (node.tag === 'informaltable') return `<div class="table"><table>${inner}</table></div>`;
      const tag = elements[node.tag];
      if (!tag) throw new Error(`Unsupported DocBook element in ${name}: ${node.tag}`);
      const scope = attrs.scope ? ` scope="${escape(attrs.scope)}"` : '';
      const colspan = attrs.colspan ? ` colspan="${escape(attrs.colspan)}"` : '';
      return `<${tag}${id}${scope}${colspan}>${inner}</${tag}>`;
    };
    const sections = article.children.filter((child) => child.tag === 'section');
    const sectionLinks = sections.map((section) => [
      '#' + section.attrs['xml:id'], plain(section.children.find((child) => child.tag === 'title')).trim(),
    ]);
    const body = `<div class="guide-chapter">
<p class="src2"><a href="encounter-guide.html"${file === 'encounter-guide.html' ? ' aria-current="page"' : ''}>Encounter Language Guide</a> · <a href="../help/${escape(name)}" download>Download chapter XML</a></p>
${menu('On this page', sectionLinks)}
${sections.map((section) => render(section)).join('\n')}
</div>`;
    return { file: 'encounter-guide/docs/' + file, title, body, root: '../../', navFile: 'authoring.html' };
  });
}
