"""Fail-fast production rebuild, kernel inspection, tests, and persistent state."""
from __future__ import annotations
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]

def run(offline: bool = False) -> dict:
    option=['--offline'] if offline else []
    commands=[['tools/build_ledger.py',*option],['tools/ingest.py',*option],
              ['tools/edition_registry.py',*option],
              ['tools/audit_provisions.py'],
              ['tools/build_reconciled_inventory.py'],
              ['tools/audit_legislative_mappings.py'],
              ['tools/analyze.py'],['tools/generate_lean.py'],
              ['tools/generate_versions.py'],['tools/audit.py'],
              ['tools/build_unified_registry.py'],
              ['-m','unittest','discover','-s','tests','-v']]
    result={'success':False,'steps':[],'test_count':None,'source_input_sha256':{}}
    for command in commands:
        print('Running python '+' '.join(command),flush=True)
        process=subprocess.run([sys.executable,'-X','utf8',*command],cwd=ROOT,capture_output=True,text=True,encoding='utf-8',errors='replace')
        print(process.stdout+process.stderr,flush=True)
        result['steps'].append({'command':['python','-X','utf8',*command],'exit_code':process.returncode})
        if command[0]=='-m':
            count=re.search(r'Ran (\d+) tests?',process.stderr)
            result['test_count']=int(count[1]) if count else None
        if process.returncode: break
    result['success']=len(result['steps'])==len(commands) and all(s['exit_code']==0 for s in result['steps'])
    inputs=[*ROOT.glob('tools/*.py'),*ROOT.glob('tests/**/*.py'),*ROOT.glob('tests/fixtures/*.json'),
            *ROOT.glob('tests/fixtures/*.lean'),
            *ROOT.glob('CanonLaw/**/*.lean'),ROOT/'CanonLaw.lean',ROOT/'lean-toolchain',ROOT/'lakefile.toml',
            ROOT/'requirements.txt',
            *ROOT.glob('review/*provision-map.tsv'),
            ROOT/'review/rules.tsv',
            ROOT/'review/semantic-index.json',
            ROOT/'review/provision-ledger.json',
            ROOT/'review/legislative-mapping-triage.json',
            ROOT/'review/legislative-source-discrepancies.json',
            ROOT/'review/all-canons.json',
            ROOT/'results/proof_dependencies.json',
            ROOT/'data/processed/reconciled-candidate-inventory.json',
            ROOT/'review/historical-subdivision-encoding.json',
            ROOT/'review/reviewed-subdivision-corrections.json',*ROOT.glob('data/editions/*.json'),*ROOT.glob('data/amendments/*.json'),
            ROOT/'data/formalization_registry.json',ROOT/'data/source_lock.json',ROOT/'data/source_corrections.json']
    result['source_input_sha256']={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
                                   for p in sorted(inputs)}
    (ROOT/'results/verification.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    if not result['success']: raise SystemExit(1)
    from project_state import build
    print(json.dumps(build(),indent=2))
    return result

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--offline',action='store_true')
    run(parser.parse_args().offline)
