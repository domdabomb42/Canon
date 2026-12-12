"""Install additions into inspected upstream; refuse conflicting files.
Does not alter source registry, audit coverage or handoff completion status.
"""
import argparse, json, shutil, hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser();p.add_argument('repository',type=Path);p.add_argument('--apply',action='store_true');p.add_argument('--upgrade-prior',action='store_true');a=p.parse_args();dest=a.repository.resolve()
if not (dest/'CanonLaw.lean').is_file() or not (dest/'data/formalization_registry.json').is_file():raise SystemExit('Expected existing Canon repository root')
rows=json.loads((ROOT/'review/semantic-index.json').read_text())
files=[r['lean_file'] for r in rows]+['CanonLaw/BookI/Canon4.lean','CanonLaw/Core/LocalJudgments.lean','CanonLaw/Proofs/LocalInteractions.lean','CanonLaw/Proofs/ContinuationInteractions.lean','CanonLaw/CandidateBatch.lean','tests/fixtures/canon4_semantics.lean','tests/fixtures/canon_rule_cases.lean','tests/test_canon_candidate_batch.py']
files+=['review/'+x for x in ['all-canons.csv','all-canons.json','semantic-index.json','rules.tsv','enumeration.json','test-vectors.json','canon4-registry-entry.json','VERIFICATION.md','LEGAL_REVIEW.md','package-check.json','prior-overlay-sha256.json']]
files+=['tools/generate_canon_rules.py','tools/build_review_inventory.py','tools/check_continuation.py','tools/audit_provisions.py','tools/verify_rule_translation.py','tools/check_generated_propositions.py','tools/verify_candidate_batch.py','tools/install_overlay.py']
files+=['CanonLaw/Review/Foundations.lean','CanonLaw/Review/OfficeAndCapacity.lean','tests/fixtures/mutation_witnesses.lean','tests/test_expanded_review.py']
files+=['review/'+x for x in ['historical-subdivision-encoding.json','reviewed-subdivision-corrections.json','foundations-provision-map.tsv','provision-ledger.json','provision-ledger.csv','provision-ledger-summary.json','translation-mutation-report.json','translation-rule-checks.json','mutation-witnesses.json','generated-proposition-checks.json','prior-full-overlay-sha256.json','EXPANDED_REVIEW.md']]
files+=['CanonLaw/Review/BooksIIVII.lean','tests/fixtures/books_ii_vii_cases.lean','tests/test_books_ii_vii_review.py','tools/audit_books_ii_vii.py','tools/verify_books_ii_vii.py']
files+=['review/'+x for x in ['books-ii-vii-new-rules.tsv','book-v-additional-rules.tsv','books-ii-vii-provision-map.tsv','books-ii-vii-provision-triage.csv','books-ii-vii-rule-triage.csv','books-ii-vii-triage-summary.json','books-ii-vii-scenario-checks.json','BOOKS_II_VII_REVIEW.md','prior-expanded-overlay-sha256.json']]
files+=['CanonLaw/Review/BooksIIIII.lean','tests/test_books_ii_iii_review.py','tests/fixtures/books_ii_iii_cases.lean','tools/verify_books_ii_iii.py']
files+=['review/'+x for x in ['book-ii-provision-additions.tsv','book-ii-second-pass.tsv','book-ii-final-pass.tsv','book-ii-numbered-list-additions.tsv','book-iii-provision-additions.tsv','BOOKS_II_III_REVIEW.md','books-ii-iii-summary.json','books-ii-iii-provision-assessment.csv','books-ii-iii-scenario-checks.json','prior-books-ii-vii-overlay-sha256.json']]
files+=['CanonLaw/Review/BooksIIVI.lean','tests/fixtures/books_ii_vi_cases.lean','tests/test_books_ii_vi_review.py','tools/verify_books_ii_vi.py','tools/expand_books_ii_vi.py']
files+=['review/'+x for x in ['book-ii-vi-additions.tsv','BOOKS_II_VI_REVIEW.md','books-ii-vi-provision-assessment.csv','books-ii-vi-scenario-checks.json','books-ii-vi-summary.json','prior-books-ii-iii-overlay-sha256.json']]
files+=['CanonLaw/Review/BooksIVVII.lean','tests/test_books_iv_vii_review.py','tests/fixtures/books_iv_vii_cases.lean','tools/verify_books_iv_vii.py','tools/expand_books_iv_vii.py','tools/extend_iv_vii_followup.py','tools/extend_iv_vii_procedure.py']
files+=['review/'+x for x in ['book-iv-vii-additions.tsv','book-iv-vii-followup.tsv','book-iv-vii-procedure-followup.tsv','BOOKS_IV_VII_REVIEW.md','books-iv-vii-provision-assessment.csv','books-iv-vii-scenario-checks.json','books-iv-vii-mapping-changes.json','prior-books-ii-vi-overlay-sha256.json']]
files+=['CanonLaw/Review/BacklogIVVII.lean','tests/test_iv_vii_backlog.py','tests/fixtures/iv_vii_backlog_cases.lean','tools/complete_iv_vii_backlog.py','tools/verify_iv_vii_backlog.py']
files+=['review/'+x for x in ['iv-vii-backlog-baseline.json','iv-vii-unmapped-closure.tsv','iv-vii-unmapped-closure-audit.csv','iv-automatic-manual-notes.tsv','vii-automatic-manual-notes.tsv','iv-automatic-review-additions.tsv','vii-automatic-review-additions.tsv','iv-vii-automatic-manual-review.json','iv-vii-automatic-manual-review.csv','iv-vii-legacy-candidate-exclusions.json','iv-vii-backlog-checks.json','IV_VII_BACKLOG_REVIEW.md','prior-books-iv-vii-overlay-sha256.json']]
files=list(dict.fromkeys(files))
prior=json.loads((ROOT/'review/prior-overlay-sha256.json').read_text())
prior_full=json.loads((ROOT/'review/prior-full-overlay-sha256.json').read_text())
prior_expanded=json.loads((ROOT/'review/prior-expanded-overlay-sha256.json').read_text())
prior_ii_vii=json.loads((ROOT/'review/prior-books-ii-vii-overlay-sha256.json').read_text())
prior_ii_iii=json.loads((ROOT/'review/prior-books-ii-iii-overlay-sha256.json').read_text())
prior_ii_vi=json.loads((ROOT/'review/prior-books-ii-vi-overlay-sha256.json').read_text())
prior_iv_vii=json.loads((ROOT/'review/prior-books-iv-vii-overlay-sha256.json').read_text())
for name in files:
    s=ROOT/name;t=dest/name
    if not s.is_file():raise SystemExit('Missing package source: '+name)
    if t.exists() and t.read_bytes()!=s.read_bytes():
        if not (a.upgrade_prior and hashlib.sha256(t.read_bytes()).hexdigest() in (prior.get(name),prior_full.get(name),prior_expanded.get(name),prior_ii_vii.get(name),prior_ii_iii.get(name),prior_ii_vi.get(name),prior_iv_vii.get(name))):
            raise SystemExit('Refusing to overwrite conflicting file: '+name)
root=dest/'CanonLaw.lean';original=root.read_text(encoding='utf-8');line='import CanonLaw.CandidateBatch'
new=original if line in original.splitlines() else original.rstrip()+'\n'+line+'\n'
print(f'{len(files)} files checked; root import '+('already exists' if new==original else 'will be added'))
if a.apply:
    for name in files:
        t=dest/name;t.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(ROOT/name,t)
    root.write_text(new,encoding='utf-8');print('Installed unverified candidates; source registry and task state unchanged.')
else:print('Dry run only; pass --apply to install.')
