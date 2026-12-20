import fs from 'node:fs';
import path from 'node:path';
import { parseXml } from './xml.mjs';

export const publicationSources = ['legal/publication.xml', 'theory/reader.xml', 'theory/site-structure.xml'];

export function readPublication(repo) {
  return publicationSources.flatMap((file) => {
    const doc = parseXml(fs.readFileSync(path.join(repo, file), 'utf8'), file);
    if (doc.tag !== 'documents' || doc.children.some((node) => node.tag !== 'document')) {
      throw new Error(`${file} must contain publication documents`);
    }
    return doc.children;
  });
}

const elements = {
  heading: 'h3', p: 'p', ul: 'ul', li: 'li', quote: 'blockquote',
  table: 'table', row: 'tr', th: 'th', td: 'td',
  strong: 'strong', code: 'code', em: 'em',
};

function renderNode(node, escape) {
  if (node.tag === 't') return escape(node.attrs.value);
  if (node.tag === 'a') {
    const { href } = node.attrs;
    if (!/^(https:\/\/|#|(?:[\w-]+\/)*[\w-]+\.html(?:#|$))/.test(href)) {
      throw new Error(`Unsupported publication link ${href}`);
    }
    return `<a href="${escape(href)}">${escape(node.text)}</a>`;
  }
  const tag = elements[node.tag];
  if (!Object.hasOwn(elements, node.tag)) throw new Error(`Unsupported publication element ${node.tag}`);
  const id = node.attrs.id ? ` id="${escape(node.attrs.id)}"` : '';
  const body = escape(node.text.trim()) + node.children.map((child) => renderNode(child, escape)).join('');
  const element = `<${tag}${id}>${body}</${tag}>`;
  return tag === 'table' ? `<div class="table">${element}</div>` : element;
}

export function renderPublication(doc, escape) {
  const id = escape(doc.attrs.id);
  const title = escape(doc.attrs.title);
  const body = doc.children.map((node) => renderNode(node, escape)).join('\n');
  return `<section aria-labelledby="${id}"><h2 id="${id}">${title}</h2>${body}</section>`;
}
