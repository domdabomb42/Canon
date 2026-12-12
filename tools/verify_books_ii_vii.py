"""Independently specified expected results, applied to emitted Lean bodies."""
import itertools,json,re
from pathlib import Path
from verify_rule_translation import Parser,evaluate,val
ROOT=Path(__file__).resolve().parents[1]; R=ROOT/'review'
models={}
for rec in json.loads((R/'semantic-index.json').read_text(encoding='utf-8')):
    if rec['canon']<204:continue
    s=(ROOT/rec['lean_file']).read_text(encoding='utf-8'); ns=rec['lean_file'].removesuffix('.lean').replace('/','.')
    for q in rec['rules']:
        m=re.search(r'^def '+re.escape(q['name'])+r' (.*?) : Bool :=\n  ([^\n]+)$',s,re.M);assert m
        models[rec['canon'],q['name']]=(q['args'],Parser(m[2]).parse(),ns)
lines=[];imports=set();checks=0;groups={}
def check(n,name,inputs,expected):
    global checks
    args,t,ns=models[n,name];assert len(args)==len(inputs),(n,name)
    assert evaluate(t,dict(zip([a for a,_ in args],inputs)))==expected,(n,name,inputs,expected)
    imports.add(ns);lines.append('example : '+ns+'.'+name+' '+' '.join(val(x) for x in inputs)+' = '+val(expected)+' := by decide');checks+=1;groups[str(n)]=groups.get(str(n),0)+1
B=(False,True)
# Every combination of the three relevant conditions in the fear exception.
for fear,evil,harm in itertools.product(B,repeat=3):
    check(1323,'fearNecessityExemption',[fear,not evil,not harm],fear and not evil and not harm)
    check(1324,'fearNecessityMitigation',[fear,evil,harm],fear and (evil or harm))
for lawful,unjust,moderate in itertools.product(B,repeat=3):
    check(1323,'moderateDefenseExemption',[lawful,unjust,moderate],all([lawful,unjust,moderate]))
    check(1324,'excessiveDefenseMitigation',[lawful,unjust,moderate],lawful and unjust and not moderate)
for age in [0,7,15,16,17,18,19,100]:
    check(1323,'ageExemption',[age],age in [0,7,15]);check(1324,'minorMitigation',[age],age in [16,17])
# §4: exactly one of two urgent circumstances is enough, all seven remaining requirements needed.
for x in itertools.product(B,repeat=9):
    check(844,'otherChristianExchangeGate',x,all(x[i] for i in (0,1,2,5,6,7,8)) and any(x[3:5]))
for x in itertools.product(B,repeat=6):
    check(844,'easternOrAssimilatedExchangeGate',x,all(x[i] for i in (0,1,4,5)) and any(x[2:4]))
for x in itertools.product(B,repeat=5):check(844,'catholicReceivesFromOtherGate',x,all(x))
for fact,permission in itertools.product(B,repeat=2):
    check(1102,'pastPresentConditionInvalidity',[True,fact],not fact);check(1102,'pastPresentConditionLiceityBar',[True,permission],not permission)
for x in itertools.product(B,repeat=3):check(1292,'holySeeAlienationPermissionRequired',x,any(x))
for x in itertools.product(B,repeat=6):check(1292,'diocesanAlienationConsentGate',x,all(x))
for x in itertools.product(B,repeat=3):check(1308,'reductionReservedAuthorityGate',x,x[0] and any(x[1:]))
for x in itertools.product(B,repeat=6):check(1405,'papalReservedForum',x,any(x[:3]) or (x[3] and x[4]) or x[5])
for x in itertools.product(B,repeat=3):check(1421,'ordinaryLayCollegeRoute',x,all(x))
for x in itertools.product(B,repeat=2):check(1673,'marriageCollegeCompositionGate',x,all(x))
for day in [0,9,10,11,14,15,16,30]:
    check(1734,'priorPetitionTimeliness',[day],day<=10);check(1737,'recourseTimeliness',[day],day<=15)
for x in itertools.product(B,repeat=3):check(1736,'interimSuspensionGrantGate',x,all(x))
for x in itertools.product(B,repeat=4):check(1736,'superiorInterimSuspensionRequestGate',x,all(x))
(ROOT/'tests/fixtures/books_ii_vii_cases.lean').write_text('/- Independently specified scenario matrix; pending kernel execution. -/\n'+'\n'.join('import '+m for m in sorted(imports))+'\n\n'+'\n'.join(lines)+'\n')
report={'independent_case_checks':checks,'by_canon':groups,'scope':'Finite checks of emitted generated expressions; not legal completeness or Lean kernel verification.'}
(R/'books-ii-vii-scenario-checks.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
