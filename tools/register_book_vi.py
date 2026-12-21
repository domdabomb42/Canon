"""Register the 2021 Book VI PDF witnesses with checked per-canon page spans.

This is a source extraction, not a legal consolidation or translation review.
Run after acquiring the three locked Vatican files in data/raw/instruments.
"""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from bs4 import BeautifulSoup
from pypdf import PdfReader

from edition_registry import digest, normalize

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / 'data/editions/registry.json'
URLS = {
    'pascite_2021_constitution_la': 'https://www.vatican.va/content/francesco/la/apost_constitutions/documents/papa-francesco_costituzione-ap_20210523_pascite-gregem-dei.html',
    'pascite_2021_la': 'https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.pdf',
    'pascite_2021_en': 'https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6_en.pdf',
}
MARKER = re.compile(r'\bCan\.\s*(13\d\d)\s*[^\w\d\s]')


def source_bytes(identifier: str) -> bytes:
    extension = '.html' if identifier.endswith('constitution_la') else '.pdf'
    return (ROOT / 'data/raw/instruments' / (identifier + extension)).read_bytes()


def pages(identifier: str) -> list[str]:
    path = ROOT / 'data/raw/instruments' / (identifier + '.pdf')
    texts = [page.extract_text() for page in PdfReader(path).pages]
    if identifier.endswith('_la'):
        texts = [re.sub(r'^\s*___\s*\d+\s*', '', text) for text in texts]
    return [normalize(text) for text in texts]


def canon_spans(identifier: str) -> dict[int, tuple[list[dict], str]]:
    blocks = pages(identifier)
    starts = [(page, match.start(), match.end(), int(match[1]))
              for page, block in enumerate(blocks) for match in MARKER.finditer(block)]
    numbers = [number for _, _, _, number in starts]
    if numbers != list(range(1311, 1400)):
        raise ValueError(f'{identifier}: missing, duplicate, or reordered canon markers: {numbers}')
    result = {}
    for index, (page, _, begin, number) in enumerate(starts):
        next_page, next_start = ((starts[index + 1][0], starts[index + 1][1])
                                 if index + 1 < len(starts) else (len(blocks) - 1, len(blocks[-1])))
        segments = [(p, begin if p == page else 0,
                     next_start if p == next_page else len(blocks[p]))
                    for p in range(page, next_page + 1)]
        # Chapter and title headings between canons are outside the provision.
        # Every registered provision ends at its final full stop.
        for position in range(len(segments) - 1, -1, -1):
            last_page, last_start, last_end = segments[position]
            stop = blocks[last_page].rfind('.', last_start, last_end)
            if stop >= last_start:
                segments = segments[:position + 1]
                segments[-1] = (last_page, last_start, stop + 1)
                break
        else:
            raise ValueError(f'{identifier} canon {number}: no terminal full stop')
        spans = []
        pieces = []
        for p, start, end in segments:
            if start == end:
                continue
            piece = blocks[p][start:end]
            spans.append({'paragraph_index': p, 'start': start, 'end': end,
                          'sha256': digest(piece)})
            pieces.append(piece)
        witness_text = ' '.join(pieces)
        if not witness_text or not witness_text.endswith('.'):
            raise ValueError(f'{identifier} canon {number}: empty or unterminated')
        if MARKER.search(witness_text):
            raise ValueError(f'{identifier} canon {number}: contains next canon')
        result[number] = (spans, witness_text)
    return result


def build() -> dict:
    registry = json.loads(REGISTRY.read_text(encoding='utf-8'))
    for identifier, url in URLS.items():
        extension = '.html' if identifier.endswith('constitution_la') else '.pdf'
        entry = {'url': url, 'cache_path': f'data/raw/instruments/{identifier}{extension}',
                 'sha256': hashlib.sha256(source_bytes(identifier)).hexdigest(),
                 'page_language': 'en' if identifier.endswith('_en') else 'la',
                 'encoding': 'utf-8'}
        if extension == '.pdf':
            entry['format'] = 'pdf'
            if identifier.endswith('_la'):
                entry['strip_latin_page_numbers'] = True
        existing = registry['sources'].get(identifier)
        if existing and existing['sha256'] != entry['sha256']:
            raise ValueError(f'{identifier}: locked source changed; review before regenerating')
        registry['sources'][identifier] = entry
    html = source_bytes('pascite_2021_constitution_la').decode('utf-8')
    paragraphs = [normalize(p.get_text(' ', strip=True))
                  for p in BeautifulSoup(html, 'html.parser').select('p')]
    date_text = paragraphs[18]
    replacement_text = paragraphs[19]
    if 'VIII mensis Decembris' not in date_text or 'abrogetur' not in replacement_text:
        raise ValueError('Pascite decree paragraphs moved; review source boundaries')
    def evidence(index: int, value: str) -> dict:
        return {'source_id': 'pascite_2021_constitution_la',
                'slice': {'paragraph_index': index, 'start': 0, 'end': len(value),
                          'sha256': digest(value)}}
    registry['instruments']['pascite_gregem_dei_2021'] = {
        'effective_date': '2021-12-08',
        'date_basis': 'explicit_calendar_date_in_constitution',
        'promulgation_date': None,
        'date_evidence': [evidence(18, date_text)]}
    latin = canon_spans('pascite_2021_la')
    english = canon_spans('pascite_2021_en')
    old = [v for v in registry['versions'] if v['instrument_id'] != 'pascite_gregem_dei_2021']
    for number in range(1311, 1400):
        witnesses = []
        for language, identifier, source in (('la', 'pascite_2021_la', latin),
                                             ('en', 'pascite_2021_en', english)):
            spans, text = source[number]
            witnesses.append({'source_id': identifier, 'language': language,
                              'slices': spans, 'text_sha256': digest(text),
                              'extraction_method': 'pypdf_page_text_span; chapter_headings_excluded'})
        old.append({'id': f'CIC:{number}:whole:pascite_gregem_dei_2021',
                    'target': {'code': 'CIC', 'canon': number, 'paragraph': None, 'item': None},
                    'instrument_id': 'pascite_gregem_dei_2021', 'article': 'Book VI',
                    'operation': 'replace', 'supersedes': [
                        v['id'] for v in old
                        if number == 1371 and v['id'] == 'CIC:1371:whole:ad_tuendam_fidem_1998'
                    ],
                    'replacement_evidence': evidence(19, replacement_text),
                    'earlier_history_complete': False, 'witnesses': witnesses})
    registry['versions'] = old
    REGISTRY.write_text(json.dumps(registry, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    return {'canons': len(latin), 'latin_witnesses': len(latin), 'english_witnesses': len(english)}


if __name__ == '__main__':
    print(json.dumps(build(), indent=2))
