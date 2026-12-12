"""Static checks and independently chosen scenario expectations, not Lean verification."""
from pathlib import Path
import hashlib,json,re,ast
ROOT=Path(__file__).resolve().parents[1]
rows=json.loads((ROOT/'review/all-canons.json').read_text())
index=json.loads((ROOT/'review/semantic-index.json').read_text())
assert [r['canon'] for r in rows]==list(range(1,1753))
assert all(r['semantic_module'] and (ROOT/r['semantic_module']).is_file() for r in rows)
assert not any(r['kernel_verified'] or r['full_canon_certified'] for r in rows)
rules={(r['canon'],q['name']):q for r in index for q in r['rules']}
assert len(rules)==sum(len(r['rules']) for r in index)
# Explicit expected outcomes chosen independently of generated truth tables.
scenarios=[(842,'otherSacramentValidityGate',[False],False),(889,'recipientCapacity',[True,False],False),
(874,'sponsorAgeGate',[17,False,False,False],False),(874,'sponsorAgeGate',[14,False,True,False],True),
(966,'absolutionMinisterValidityGate',[True,False],False),(976,'deathAbsolutionFaculty',[True,True],True),
(977,'accompliceInvalidity',[True,False],False),(1085,'priorBondInvalidity',[True],True),
(1116,'witnessOnlyException',[True,True,False,True,2],True),(1116,'witnessOnlyException',[True,True,False,True,1],False),
(1141,'humanDissolutionBar',[True,True,False],False),(1277,'extraordinaryAdministrationConsentGate',[True,False],False),
(1281,'extraordinaryActInvalidity',[True,True],True),(1292,'holySeeAlienationPermissionRequired',[False,True,False],True),
(1323,'ageExemption',[15],True),(1323,'ageExemption',[16],False),(1324,'minorMitigation',[17],True),(1324,'minorMitigation',[18],False),
(1598,'restrictedActDisclosureGate',[True,True,False],False),(1620,'defenseDenialIrremediableNullity',[True],True),
(1673,'secondInstanceCollegeValidityGate',[False,True],False),(1679,'firstNullitySentenceExecutiveGate',[True,True,True],True),
(1682,'priorBondProceduralBarLifted',[True,True],False),(1683,'brieferProcessGate',[False,False,True,True],False),
(1687,'ordinaryReferralDuty',[True,False],True),(1688,'documentaryEvidenceGate',[True,True,False,False],False),
(1688,'documentaryEvidenceGate',[True,False,False,True],True),(1707,'presumedDeathDeclarationGate',[True,True,True,True],False),
(1712,'clericalStateLoss',[False],False),(1720,'extrajudicialDecreeGate',[False,False,True,True,True,True,True],False),
(1720,'extrajudicialDecreeGate',[False,True,True,True,True,True,True],True),(1726,'acquittalDuty',[True],True),
(1734,'priorPetitionRequired',[True,False,False],False),(1734,'priorPetitionTimeliness',[11],False),
(1737,'recourseTimeliness',[15],True),(1737,'recourseTimeliness',[16],False),(1747,'replacementPastorBar',[True],True),
(1752,'transferReviewGate',[True,False,True,True],False)]
for n,name,inputs,expected in scenarios:
    q=rules[n,name]; assert len(inputs)==len(q['args'])
    actual=eval(compile(ast.parse(q['expression'],mode='eval'),'<rule>','eval'),{'__builtins__':{}},dict(zip([a for a,t in q['args']],inputs)))
    assert actual==expected,(n,name,actual,expected)
lean=list((ROOT/'CanonLaw').rglob('*.lean'))+[ROOT/'CanonLaw.lean']+list((ROOT/'tests/fixtures').glob('*.lean'))
# Lean files are simple enough for this scanner: nested block comments handled, strings masked.
def strip(s):
    out=[];i=0;depth=0;quoted=False
    while i<len(s):
        pair=s[i:i+2]; c=s[i]
        if depth:
            if pair=='/-':depth+=1;i+=2;continue
            if pair=='-/':depth-=1;i+=2;continue
            i+=1;continue
        if quoted:
            if c=='\\':i+=2;continue
            if c=='"':quoted=False
            i+=1;continue
        if pair=='/-':depth=1;out.append(' ');i+=2;continue
        if pair=='--':
            j=s.find('\n',i);i=len(s) if j<0 else j;continue
        if c=='"':quoted=True;out.append(' ');i+=1;continue
        out.append(c);i+=1
    assert not depth and not quoted
    return ''.join(out)
for f in lean:
    s=strip(f.read_text());assert not re.search(r'\b(sorry|admit|axiom)\b',s),str(f)
    for module in re.findall(r'^import (CanonLaw(?:\.[\w]+)*)\s*$',s,re.M):
        assert (ROOT/(module.replace('.','/')+'.lean')).is_file(),(f,module)
aggregate=set(re.findall(r'^import (.+)$',(ROOT/'CanonLaw/CandidateBatch.lean').read_text(),re.M))
assert all(r['lean_file'].removesuffix('.lean').replace('/','.') in aggregate for r in index)
assert 'CanonLaw.Proofs.ContinuationInteractions' in aggregate
report={'inventory_canons':len(rows),'semantic_fragment_canons':sum(bool(r['semantic_module']) for r in rows),'pending_empty_canons':0,'lean_files_including_fixtures':len(lean),'independently_selected_scenarios':len(scenarios),'static_import_and_forbidden_token_checks':'passed','named_theorems_in_production_candidate_modules_and_baseline':sum(len(re.findall(r'^\s*theorem\s+',strip(f.read_text()),re.M)) for f in lean if 'tests' not in f.parts),'kernel_verified_new':0,'legal_certification':False}
(ROOT/'review/package-check.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
