"""Conservative temporal candidate lookup; interpretation stays outside this module."""
from __future__ import annotations
import json
from datetime import date
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]

def ledger() -> dict:
    return json.loads((ROOT/'data/amendments/ledger.json').read_text(encoding='utf-8'))

def candidate_instruments(canon:int, as_of:date|None=None) -> list[dict]:
    result=[]
    for entry in ledger()['reviewed_instruments']:
        if canon not in entry['affected_cic_canons']:continue
        effective=entry['effective_date']
        if as_of is None or effective is None: temporal='undetermined'
        elif as_of<date.fromisoformat(effective): temporal='not_yet_effective_by_recorded_date'
        else: temporal='eligible_by_recorded_date_not_law_in_force_certified'
        result.append({'id':entry['id'],'effective_date':effective,'temporal_status':temporal,
                       'source_url':entry['source_url'],'source_sha256':entry['source_sha256']})
    return result
