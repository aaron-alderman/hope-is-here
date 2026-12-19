import fs from 'node:fs';
import path from 'node:path';

const GROUPS = [
  { id: 'theory', title: 'Theory', directory: 'theory' },
  { id: 'encounter', title: 'Encounter', directory: 'encounter' },
  { id: 'lean', title: 'Lean', directory: 'lean', files: ['lean-toolchain'] },
  { id: 'build', title: 'Build and verification', directory: 'tools', files: [
    '.github/workflows/pages.yml',
  ] },
  { id: 'licensing', title: 'Licensing and covenant', directory: 'legal', files: [
    'docs/fonts/Allura-OFL.txt', 'docs/fonts/Cinzel-OFL.txt',
  ] },
];
const SOURCE_EXTENSION = /\.(encounter|lean|lock|mjs|rel|rs|toml|txt|xml)$/;
const GENERATED_DIRECTORIES = new Set(['node_modules', 'target']);
const utf8 = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true });

function listSourcePaths(repo, directory) {
  const paths = [];
  const absolute = path.join(repo, directory);
  if (!fs.existsSync(absolute)) return paths;
  for (const entry of fs.readdirSync(absolute, { withFileTypes: true })) {
    if (entry.name.startsWith('.') || GENERATED_DIRECTORIES.has(entry.name)) continue;
    const relative = `${directory}/${entry.name}`;
    if (entry.isDirectory()) paths.push(...listSourcePaths(repo, relative));
    if (entry.isFile() && SOURCE_EXTENSION.test(entry.name)) paths.push(relative);
  }
  return paths.sort();
}

export function readSourceFiles(repo) {
  return GROUPS.flatMap((group) => {
    const paths = [
      ...(group.files ?? []).filter((file) => fs.lstatSync(path.join(repo, file), { throwIfNoEntry: false })?.isFile()),
      ...listSourcePaths(repo, group.directory),
    ];
    return paths.map((file) => ({
      group: group.id,
      path: file,
      text: utf8.decode(fs.readFileSync(path.join(repo, file))),
    }));
  });
}

const escapeHtml = (value) => value.replace(/[&<>"']/g, (ch) => ({
  '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;',
})[ch]);
const sourceId = (file) => `source-${file}`;
const formerNames = {
  'legal/publication.xml': ['LICENSE.md', 'CHRISTIAN_STEWARDSHIP_COVENANT.md', 'THIRD_PARTY_NOTICES.md'],
  'theory/reader.xml': ['README.md', 'encounter/COMPILER.md'],
};

export function sourceHref(file) {
  return `source.html#${encodeURIComponent(sourceId(file))}`;
}

export function renderSourceCatalog(files) {
  const groups = GROUPS.map(({ id, title }) => ({
    id, title, files: files.filter((file) => file.group === id),
  })).filter((group) => group.files.length);
  const contents = groups.map((group) => `<section id="${group.id}">
<h2>${group.title}</h2>
${group.files.map((file) => `${(formerNames[file.path] ?? []).map((name) =>
  `<a class="former-source" id="${escapeHtml(sourceId(name))}" href="#${encodeURIComponent(sourceId(file.path))}">Open ${escapeHtml(file.path)}</a>`).join('')}
<details id="${escapeHtml(sourceId(file.path))}">
<summary><code>${escapeHtml(file.path)}</code></summary>
<pre><code>${escapeHtml(file.text)}</code></pre>
</details>`).join('\n')}
</section>`).join('\n');

  return `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Source · Hope is here</title>
<style>
:root{color-scheme:dark;--ink:#e9ecf5;--dim:#a9b3cf;--gold:#e7c46b;--line:#455070}
*{box-sizing:border-box}
body{margin:0;background:radial-gradient(ellipse at 50% 0%,#162653,#070d22 65%);color:var(--ink);font:16px/1.55 system-ui,sans-serif}
main{max-width:1080px;margin:0 auto;padding:36px clamp(16px,4vw,48px) 64px}
a{color:var(--gold)}
a:focus-visible,summary:focus-visible{outline:2px solid var(--gold);outline-offset:4px}
h1,h2{font-family:Georgia,serif;font-weight:500}
h1{font-size:clamp(30px,6vw,50px);line-height:1.12;margin:18px 0 8px}
h2{margin:36px 0 12px;font-size:25px}
p{color:var(--dim);margin:0 0 20px}
nav{display:flex;flex-wrap:wrap;gap:8px 18px}
details{margin:8px 0;border:1px solid var(--line);border-radius:8px;background:#101a33}
details:target{border-color:var(--gold)}
.former-source:not(:target){display:none}
summary{padding:9px 13px;cursor:pointer;overflow-wrap:anywhere}
code{font:14px/1.5 ui-monospace,Consolas,monospace}
pre{margin:0;padding:14px;overflow:auto;max-height:65vh;background:#080f23;border-top:1px solid var(--line)}
</style>
</head>
<body>
<main>
<header>
<nav aria-label="Back to the site"><a href="index.html">Hope is here</a><a href="walkthrough.html">Walkthrough</a><a href="evidence.html">Proofs</a><a href="stewardship.html">Stewardship</a></nav>
<h1>Application source</h1>
<p>Inspect the files that define the theory, run its models and proofs, and check publication.</p>
<nav aria-label="Source sections">${groups.map(({ id, title }) => `<a href="#${id}">${title}</a>`).join(' ')}</nav>
</header>
${contents}
</main>
<script>
function openSource() {
  try {
    const target = document.getElementById(decodeURIComponent(location.hash.slice(1)));
    if (target instanceof HTMLDetailsElement) target.open = true;
  } catch (error) {
    if (!(error instanceof URIError)) throw error;
  }
}
openSource();
window.addEventListener('hashchange', openSource);
</script>
</body>
</html>
`;
}
