"""Add reviewed Latin canon spans from the 2015 marriage procedure instrument."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from bs4 import BeautifulSoup
from edition_registry import digest, normalize

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / 'data/editions/registry.json'
SOURCE = ROOT / 'data/raw/instruments/mitis_iudex_2015_la.html'
URL = 'https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html'
MARKER = re.compile(r'^Can\.\s*(16(?:7[1-9]|8\d|9[01]))\s*\.?\s*')


def build() -> dict:
    raw = SOURCE.read_bytes()
    blocks = [normalize(p.get_text(' ', strip=True))
              for p in BeautifulSoup(raw.decode('utf-8'), 'html.parser').select('p')]
    starts = [(i, int(match[1]), match.end()) for i, text in enumerate(blocks)
              if (match := MARKER.match(text))]
    if [number for _, number, _ in starts] != list(range(1671, 1692)):
        raise ValueError('Mitis Latin canon markers missing, repeated, or reordered')
    registry = json.loads(REGISTRY.read_text(encoding='utf-8'))
    source_entry = {
        'url': URL, 'cache_path': 'data/raw/instruments/mitis_iudex_2015_la.html',
        'sha256': hashlib.sha256(raw).hexdigest(), 'page_language': 'la', 'encoding': 'utf-8'}
    existing = registry['sources'].get('mitis_iudex_2015_la')
    if existing and existing['sha256'] != source_entry['sha256']:
        raise ValueError('Locked Mitis Latin source changed; review before regenerating')
    registry['sources']['mitis_iudex_2015_la'] = source_entry
    for position, (start, number, offset) in enumerate(starts):
        stop = starts[position + 1][0] if position + 1 < len(starts) else 83
        spans = []
        pieces = []
        for index in range(start, stop):
            value = blocks[index]
            if index == start:
                value = value[offset:]
            elif value.startswith('Art. '):
                continue
            if not value:
                continue
            left = offset if index == start else 0
            spans.append({'paragraph_index': index, 'start': left, 'end': len(blocks[index]),
                          'sha256': digest(value)})
            pieces.append(value)
        text = ' '.join(pieces)
        if not text.endswith('.') or re.search(r'\bCan\.\s*16\d\d', text):
            raise ValueError(f'Mitis Latin canon {number} boundary needs review')
        version = next(v for v in registry['versions']
                       if v['id'] == f'CIC:{number}:whole:mitis_iudex_2015')
        version['witnesses'] = [w for w in version['witnesses'] if w['language'] != 'la']
        version['witnesses'].insert(0, {'source_id': 'mitis_iudex_2015_la',
                                        'language': 'la', 'slices': spans,
                                        'text_sha256': digest(text)})
    registry['instruments']['mitis_iudex_2015']['date_evidence'] = [
        item for item in registry['instruments']['mitis_iudex_2015']['date_evidence']
        if item['source_id'] != 'mitis_iudex_2015_la']
    registry['instruments']['mitis_iudex_2015']['date_evidence'].append({
        'source_id': 'mitis_iudex_2015_la',
        'slice': {'paragraph_index': 26, 'start': 0, 'end': len(blocks[26]),
                  'sha256': digest(blocks[26])}})
    REGISTRY.write_text(json.dumps(registry, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    return {'latin_canons': len(starts)}


if __name__ == '__main__':
    print(json.dumps(build(), indent=2))
