"""Register bounded 2019 and 2020 replacement witnesses without inventing translations."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from bs4 import BeautifulSoup
from edition_registry import digest, normalize

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / 'data/editions/registry.json'
SOURCES = {
    'communis_2019_la': 'https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio-20190319_communis-vita.html',
    'communis_2019_en': 'https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio-20190319_communis-vita.html',
    'authenticum_2020_la': 'https://www.vatican.va/content/francesco/la/motu_proprio/documents/papa-francesco-motu-proprio-20201101_authenticum-charismatis.html',
    'authenticum_2020_en': 'https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio-20201101_authenticum-charismatis.html',
}


def build() -> dict:
    registry = json.loads(REGISTRY.read_text(encoding='utf-8'))
    blocks = {}
    for identifier, url in SOURCES.items():
        path = ROOT / 'data/raw/instruments' / (identifier + '.html')
        raw = path.read_bytes()
        source_entry = {
            'url': url, 'cache_path': path.relative_to(ROOT).as_posix(),
            'sha256': hashlib.sha256(raw).hexdigest(),
            'page_language': identifier[-2:], 'encoding': 'utf-8'}
        existing = registry['sources'].get(identifier)
        if existing and existing['sha256'] != source_entry['sha256']:
            raise ValueError(f'{identifier}: locked source changed; review before regenerating')
        registry['sources'][identifier] = source_entry
        blocks[identifier] = [normalize(p.get_text(' ', strip=True))
                              for p in BeautifulSoup(raw.decode('utf-8'), 'html.parser').select('p')]
    def span(source: str, index: int) -> dict:
        value = blocks[source][index]
        return {'paragraph_index': index, 'start': 0, 'end': len(value), 'sha256': digest(value)}
    def witness(source: str, language: str, indices: list[int]) -> dict:
        text = ' '.join(blocks[source][index] for index in indices)
        return {'source_id': source, 'language': language,
                'slices': [span(source, index) for index in indices],
                'text_sha256': digest(text)}
    configs = [
        (694, 'communis_vita_2019', '1',
         [('communis_2019_la', 'la', list(range(12, 18))),
          ('communis_2019_en', 'en', list(range(11, 17)))],
         ('communis_2019_la', 11)),
        (729, 'communis_vita_2019', '2',
         [('communis_2019_la', 'la', [19]), ('communis_2019_en', 'en', [18])],
         ('communis_2019_la', 18)),
        (579, 'authenticum_charismatis_2020', 'single_replacement',
         [('authenticum_2020_la', 'la', [9])], ('authenticum_2020_la', 8)),
    ]
    registry['instruments']['communis_vita_2019'] = {
        'effective_date': '2019-04-10', 'date_basis': 'express_in_instrument',
        'promulgation_date': None,
        'date_evidence': [{'source_id': 'communis_2019_la', 'slice': span('communis_2019_la', 20)},
                          {'source_id': 'communis_2019_en', 'slice': span('communis_2019_en', 19)}]}
    registry['instruments']['authenticum_charismatis_2020'] = {
        'effective_date': '2020-11-10', 'date_basis': 'express_in_instrument',
        'promulgation_date': None,
        'date_evidence': [{'source_id': 'authenticum_2020_la', 'slice': span('authenticum_2020_la', 10)},
                          {'source_id': 'authenticum_2020_en', 'slice': span('authenticum_2020_en', 12)}]}
    old = [v for v in registry['versions'] if v['instrument_id'] not in
           {'communis_vita_2019', 'authenticum_charismatis_2020'}]
    for canon, instrument, article, sources, (evidence_source, evidence_index) in configs:
        witnesses = [witness(*source) for source in sources]
        old.append({'id': f'CIC:{canon}:whole:{instrument}',
                    'target': {'code': 'CIC', 'canon': canon, 'paragraph': None, 'item': None},
                    'instrument_id': instrument, 'article': article,
                    'operation': 'replace', 'supersedes': [],
                    'replacement_evidence': {'source_id': evidence_source,
                                             'slice': span(evidence_source, evidence_index)},
                    'earlier_history_complete': False,
                    'witnesses': witnesses})
    registry['versions'] = old
    REGISTRY.write_text(json.dumps(registry, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    return {'versions': len(configs), 'english_579_translation': 'unavailable_in_instrument'}


if __name__ == '__main__':
    print(json.dumps(build(), indent=2))
