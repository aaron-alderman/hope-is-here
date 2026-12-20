// A strict parser for the XML subset the project uses: elements, quoted attributes,
// text, comments and the XML declaration. No DTDs, no CDATA, no entities beyond the five standard ones.
// Every node keeps its line so errors can name file and line.

const ENT = { '&amp;': '&', '&lt;': '<', '&gt;': '>', '&quot;': '"', '&apos;': "'" };
const unescape = (s) => s.replace(/&(amp|lt|gt|quot|apos);/g, (m) => ENT[m]);

export class XmlError extends Error {
  constructor(msg, file, line) { super(`${file}:${line}: ${msg}`); this.file = file; this.line = line; }
}

export function parseXml(src, file = 'theory.xml', { mixedContent = false } = {}) {
  let i = 0, line = 1;
  const err = (m) => { throw new XmlError(m, file, line); };
  const adv = (n) => { for (let k = 0; k < n; k++) if (src[i + k] === '\n') line++; i += n; };
  const root = { tag: '#root', attrs: {}, children: [], text: '', line: 1 };
  const stack = [root];
  while (i < src.length) {
    if (src.startsWith('<?', i)) { const j = src.indexOf('?>', i); if (j < 0) err('unclosed declaration'); adv(j + 2 - i); continue; }
    if (src.startsWith('<!--', i)) { const j = src.indexOf('-->', i); if (j < 0) err('unclosed comment'); adv(j + 3 - i); continue; }
    if (src.startsWith('<!', i)) err('DTDs and CDATA are not admitted');
    if (src.startsWith('</', i)) {
      const m = /^<\/([A-Za-z][\w.-]*)\s*>/.exec(src.slice(i)); if (!m) err('malformed closing tag');
      const top = stack.pop(); if (!top || top.tag !== m[1]) err(`closing </${m[1]}> does not match <${top ? top.tag : '?'}>`);
      adv(m[0].length); continue;
    }
    if (src[i] === '<') {
      const m = /^<([A-Za-z][\w.-]*)((?:\s+[A-Za-z][\w.:-]*\s*=\s*(?:"[^"]*"|'[^']*'))*)\s*(\/?)>/.exec(src.slice(i));
      if (!m) err('malformed tag');
      const node = { tag: m[1], attrs: {}, children: [], text: '', line, file };
      const re = /([A-Za-z][\w.:-]*)\s*=\s*(?:"([^"]*)"|'([^']*)')/g; let a;
      while ((a = re.exec(m[2]))) { if (a[1] in node.attrs) err(`attribute ${a[1]} given twice`); node.attrs[a[1]] = unescape(a[2] ?? a[3]); }
      const parent = stack.at(-1);
      parent.children.push(node);
      if (mixedContent) {
        node.content = [];
        parent.content?.push(node);
      }
      adv(m[0].length);
      if (!m[3]) stack.push(node);
      continue;
    }
    const j = src.indexOf('<', i); const end = j < 0 ? src.length : j;
    const t = src.slice(i, end);
    if (mixedContent) stack.at(-1).content?.push(unescape(t));
    if (t.trim()) { if (stack.length === 1) err('text outside the root element'); stack[stack.length - 1].text += unescape(t); }
    adv(end - i);
  }
  if (stack.length !== 1) err(`<${stack[stack.length - 1].tag}> is never closed`);
  if (root.children.length !== 1) err('exactly one root element is required');
  return root.children[0];
}
