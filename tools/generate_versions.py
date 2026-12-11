"""Generate text-free Lean history data and independently expected boundary proofs."""
from __future__ import annotations
import hashlib
import json
from datetime import date
from pathlib import Path
from edition_registry import resolve, target_key
from generate_lean import lean_string, lean_list

ROOT = Path(__file__).resolve().parents[1]

def generate() -> None:
    source = ROOT/'data/editions/registry.json'
    data = json.loads((ROOT/'results/provision_versions.json').read_text(encoding='utf-8'))
    lines = ['import CanonLaw.Versions.Basic', '', 'namespace CanonLaw.VersionData', '',
             'open CanonLaw.Versions', '',
             '/-- Hashes and selection metadata only; no source text or legal-force assertion. -/',
             'def registrySha256 : String := '+lean_string(hashlib.sha256(source.read_bytes()).hexdigest()), '',
             'def history : List Version := [']
    rows = []
    for version in data['versions']:
        day = version['effective_day']
        rows.append('  { key := '+lean_string(version['id'])+', provision := '+lean_string(version['target_key'])+
                    ', effectiveDay := '+('none' if day is None else 'some '+str(day))+
                    ', supersedes := '+lean_list(version['supersedes_closure'])+' }')
    lines += [',\n'.join(rows), ']', '']
    cases = json.loads((ROOT/'tests/fixtures/version_cases.json').read_text(encoding='utf-8'))['cases']
    for case in cases:
        target = {k: case[k] for k in ('code','canon','paragraph')}; target['item'] = None
        day = date.fromisoformat(case['day'])
        actual = resolve(data['versions'], target, day)
        if actual['status'] != case['status'] or actual['selected_version'] != case['selected']:
            raise ValueError('Independent version fixture failed: '+case['name'])
        expected = 'none' if case['selected'] is None else 'some '+lean_string(case['selected'])
        lines += [f"theorem {case['name']} :",
                  '    ((select history '+lean_string(target_key(target))+' '+str(day.toordinal())+').map (·.key)) = '+expected+' := by',
                  '  decide', '']
    lines += ['end CanonLaw.VersionData', '']
    (ROOT/'CanonLaw/Versions/Generated.lean').write_text('\n'.join(lines), encoding='utf-8')

if __name__ == '__main__': generate()
