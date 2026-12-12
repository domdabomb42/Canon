"""Independently chosen expected cases and conservative provision inventory."""
import ast,csv,collections,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];R=ROOT/'review'
C=[(868,'ordinaryInfantBaptismLiceityConditions',[True,False],False),(868,'ordinaryInfantBaptismLiceityConditions',[True,True],True),(868,'deathException',[True,True],True),(868,'infantDeferralSubjectToExceptions',[True,True,True,False],False),(868,'infantDeferralSubjectToExceptions',[True,True,False,False],True),(868,'nonCatholicInfantExceptionalRoute',[True,True,False],False),(868,'nonCatholicInfantExceptionalRoute',[True,True,True],True),(858,'additionalFontAuthorizationGate',[True,False,True],False),(861,'ordinaryBaptismMinister',[False,False,True],True),(934,'optionalReservationPlace',[False,True,False],False),(934,'mandatoryReservationPlace',[False,True,False],True),(968,'religiousSuperiorConfessionFaculty',[True,True,True,True],False),(974,'grantingOrdinaryRevocationGlobal',[True,True],True),(974,'otherSuperiorRevocationRestricted',[True,True,False],False),(983,'otherConfessionSecrecyDuty',[True,True],True),(984,'detrimentalKnowledgeUseBar',[True,True,True],True),(1018,'administratorLetterCompetence',[False,True,False,False,False],False),(1018,'administratorLetterCompetence',[False,False,False,True,True],True),(1031,'ageDispensationReserved',[True],True),(1108,'easternMarriageAssistantInvalidity',[True,True],True),(1108,'easternMarriageAssistantInvalidity',[False,True],False),(1112,'layAssistanceDelegationGate',[True,True,True,True],True),(1112,'easternLayDelegationBar',[True,True],True),(1127,'easternMixedMarriagePriestRequirement',[True,False,True],False),(1127,'dispensedMarriagePublicFormValidityGate',[True,False],False),(1105,'proxyDesignationPersonalExerciseGate',[True,False],False),(1105,'unableToWriteMandateInvalidity',[True,True,False],True),(1044,'publicApostasyHeresySchismExerciseIrregularity',[True,False],False),(1078,'ordersVowDispensationReserved',[False,True],True),(1620,'noPetitionOrRespondentNullity',[False,True],True),(1620,'unauthorizedRepresentationNullity',[True,False],False),(1622,'unsanatedActNullity',[True,False],False),(1622,'illegitimateJudgeNumberNullity',[True],True),(1614,'sentenceForcePublicationGate',[False],False),(1620,'defenseDenialIrremediableNullity',[True],True),(1645,'falseProofRestitutionGround',[True,False],False),(1600,'publicCaseLateProofGate',[True,True,True,True,False],False),(1600,'privateCaseLateProofGate',[True,True,False],False),(1672,'marriageCelebrationForum',[False,True],False),(1683,'brieferProcessGate',[False,True,True,True],True),(1687,'brieferSentenceGate',[True,True,True,True,True,False],False),(1687,'ordinaryReferralDuty',[True,False],True),(1687,'manifestDilatoryAppealRejection',[True,False],False),(1734,'priorPetitionTimeliness',[10],True),(1734,'priorPetitionTimeliness',[11],False),(1737,'recourseTimeliness',[15],True),(1737,'recourseTimeliness',[16],False)]
idx={(x['canon'],q['name']):(x,q) for x in json.loads((R/'semantic-index.json').read_text(encoding='utf-8')) for q in x['rules']}
imports=set();examples=[]
for n,name,args,expected in C:
 x,q=idx[n,name];assert len(args)==len(q['args']),(n,name)
 actual=eval(compile(ast.parse(q['expression'],mode='eval'),'<rule>','eval'),{'__builtins__':{}},dict(zip([a for a,t in q['args']],args)))
 assert actual==expected,(n,name,actual,expected)
 mod=x['lean_file'].removesuffix('.lean').replace('/','.');imports.add(mod)
 val=lambda v:str(v).lower() if type(v)==bool else str(v)
 examples.append(f'example : {mod}.{name} {" ".join(map(val,args))} = {val(expected)} := by decide')
(ROOT/'tests/fixtures/books_iv_vii_cases.lean').write_text('\n'.join(['import '+x for x in sorted(imports)]+['']+examples)+'\n')
rows=[x for x in json.loads((R/'provision-ledger.json').read_text(encoding='utf-8')) if 834<=x['canon']<=1253 or 1400<=x['canon']<=1752]
bybook={}
for book,a,b in [(4,834,1253),(7,1400,1752)]:
 subset=[x for x in rows if a<=x['canon']<=b];counts=collections.Counter(x['source_linkage_status'] for x in subset)
 bybook[book]={'provisions':len(subset),'explicit_links':sum(v for k,v in counts.items() if k.startswith('explicit_')),'automatic_hints':counts['automatic_candidate_hint_not_reviewed'],'unmapped':counts['unreviewed'],'certified':0}
 assert len({(x['canon'],x['provision']) for x in subset})==len(subset)
 assert {x['canon'] for x in subset}==set(range(a,b+1))
 assert all(not x['all_consequences_formalized'] and not x['kernel_verified'] for x in subset)
with (R/'books-iv-vii-provision-assessment.csv').open('w',newline='',encoding='utf-8') as f:
 w=csv.writer(f);w.writerow(['book','canon','provision','source_linkage_status','candidate_rules','latin_url','english_url','remaining_gate','review_note'])
 for x in rows:w.writerow([4 if x['canon']<=1253 else 7,x['canon'],x['provision'],x['source_linkage_status'],';'.join(x['candidate_rules']),x['latin_url'],x['english_url'],'Confirm authoritative version; decompose consequences; kernel-check; legal review',x['review_note']])
s={'independent_case_checks':len(C),'book_coverage':bybook,'new_kernel_verified':0,'exhaustive_semantic_certification':False}
(R/'books-iv-vii-scenario-checks.json').write_text(json.dumps(s,indent=2)+'\n');print(json.dumps(s,indent=2))
