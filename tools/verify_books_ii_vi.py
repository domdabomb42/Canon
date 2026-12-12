"""Explicit source-derived test cases for selected Book II and VI local rules.
The Python check is not Lean elaboration and these are not a legal-completeness test.
"""
from pathlib import Path
import ast,csv,json,collections
ROOT=Path(__file__).resolve().parents[1];R=ROOT/'review'
# Expectations chosen separately from the generated truth tables.
C=[
(525,'temporaryGovernorAppointmentGate',[True,True,False],False),
(525,'temporaryGovernorAppointmentGate',[True,True,True],True),
(525,'temporaryGovernorInstitutionGate',[True,True,True],True),
(525,'temporaryGovernorInstitutionGate',[True,True,False],False),
(695,'revisedMandatoryDismissalGround',[True,False,False,True,True],False),
(695,'revisedMandatoryDismissalGround',[False,True,False,False,True],True),
(695,'revisedMandatoryDismissalGround',[False,False,True,True,False],True),
(695,'revisedDismissalExceptionCategory',[False,False],False),
(695,'revisedDismissalExceptionCategory',[True,False],True),
(1323,'ageExemption',[15],True),(1323,'ageExemption',[16],False),
(1324,'minorMitigation',[16],True),(1324,'minorMitigation',[17],True),(1324,'minorMitigation',[18],False),
(1324,'automaticPenaltyExcluded',[True],True),
(1321,'negligencePunishmentBar',[True,False],True),
(1321,'negligencePunishmentBar',[True,True],False),
(1331,'governanceExerciseBar',[True,True],True),
(1331,'governanceInvalidity',[False,True],False),
(1331,'governanceInvalidity',[True,True],True),
(1331,'removeOrSuspendLiturgicalActionDuty',[True,True,False],False),
(1331,'removeOrSuspendLiturgicalActionDuty',[True,True,True],True),
(1333,'residenceRightExclusion',[True],True),
(1333,'automaticSuspensionGoodsExclusion',[True,True],True),
(1333,'automaticSuspensionGoodsExclusion',[False,True],False),
(1333,'unlawfulBenefitRestitutionDuty',[True,True],True),
(1335,'undeclaredCensureRequestException',[True,True,True],True),
(1335,'undeclaredCensureRequestException',[False,True,True],False),
(1335,'requestLawfulness',[True,False],False),
(1335,'deathCensureException',[True,True],True),
(1336,'monetaryOrderCategory',[True,False],False),
(1336,'remunerationDeprivationGate',[True,True,False],False),
(1336,'remunerationDeprivationGate',[True,True,True],True),
(1338,'prohibitionDoesNotNullifyBy1338',[True],True),
(1342,'extraJudicialPenaltyNecessaryGate',[True,False,True,True],False),
(1342,'extraJudicialPenaltyNecessaryGate',[True,True,True,True],True),
(1344,'bothPenaltiesDuty',[True,True,True],False),
(1344,'bothPenaltiesDuty',[True,True,False],True),
(1347,'contemptPurgedGate',[True,False,True],True),
(1358,'censureRemissionGate',[True,False],False),
(1355,'imposedDeclaredLawPenaltyRemissionOrigin',[True,True,False,True],False),
(1355,'imposedDeclaredLawPenaltyRemissionLocal',[True,True,True,True,False,True],True),
(1362,'ordinaryActionPrescriptionGate',[True,2],False),
(1362,'ordinaryActionPrescriptionGate',[True,3],True),
(1362,'sevenYearActionPrescription',[True,True,6],False),
(1362,'sevenYearActionPrescription',[True,True,7],True),
(1362,'sevenYearActionPrescription',[True,False,20],False),
(1362,'twentyYearActionPrescription',[True,True,19],False),
(1362,'twentyYearActionPrescription',[True,True,20],True),
(1362,'prescriptionResumeGate',[True,False,True],True),
(1362,'prescriptionResumeGate',[True,False,False],False),
(1398,'protectedOffenceDismissalGate',[True,False],False),
(1398,'protectedOffenceDismissalGate',[True,True],True),
]
idx={(x['canon'],q['name']):(x,q) for x in json.loads((R/'semantic-index.json').read_text(encoding='utf-8')) for q in x['rules']}
imports=set(); examples=[]; counts=collections.Counter()
for n,name,args,expected in C:
    x,q=idx[n,name];assert len(args)==len(q['args']),(n,name)
    actual=eval(compile(ast.parse(q['expression'],mode='eval'),'<rule>','eval'),{'__builtins__':{}},dict(zip([a for a,t in q['args']],args)))
    assert actual==expected,(n,name,actual,expected)
    module=x['lean_file'].removesuffix('.lean').replace('/','.');imports.add(module);counts[n]+=1
    val=lambda v:str(v).lower() if type(v)==bool else str(v)
    examples.append(f'example : {module}.{name} {" ".join(map(val,args))} = {val(expected)} := by decide')
(ROOT/'tests/fixtures/books_ii_vi_cases.lean').write_text('\n'.join(['import '+x for x in sorted(imports)]+['']+examples)+'\n')
rows=[x for x in json.loads((R/'provision-ledger.json').read_text(encoding='utf-8')) if 204<=x['canon']<=746 or 1311<=x['canon']<=1399]
bybook={}
for book,a,b in [(2,204,746),(6,1311,1399)]:
    subset=[x for x in rows if a<=x['canon']<=b];stats=collections.Counter(x['source_linkage_status'] for x in subset)
    bybook[book]={'provisions':len(subset),'explicit_links':sum(v for k,v in stats.items() if k.startswith('explicit_')),'automatic_hints':stats['automatic_candidate_hint_not_reviewed'],'unmapped':stats['unreviewed'],'candidate_only_links':stats['explicit_provision_mapping_candidate_review'],'certified':0}
    assert all(x['candidate_rules'] and x['source_linkage_status'].startswith('explicit_') for x in subset),(book,'unmapped record')
    assert all(not x['all_consequences_formalized'] and not x['kernel_verified'] for x in subset)
# Audit each original/current inventory record, preserving unresolved dispositions.
with (R/'books-ii-vi-provision-assessment.csv').open('w',newline='',encoding='utf-8') as f:
    w=csv.writer(f);w.writerow(['book','canon','provision','source_linkage_status','candidate_rules','latin_url','english_url','remaining_gate','review_note'])
    for x in rows:
        w.writerow([2 if x['canon']<=746 else 6,x['canon'],x['provision'],x['source_linkage_status'],';'.join(x['candidate_rules']),x['latin_url'],x['english_url'],'Confirm authoritative version; decompose remaining consequences; kernel-check; legal review',x['review_note']])
summary={'independent_case_checks':len(C),'by_canon':dict(counts),'book_coverage':bybook,'new_kernel_verified':0,'exhaustive_semantic_certification':False}
(R/'books-ii-vi-scenario-checks.json').write_text(json.dumps(summary,indent=2)+'\n');(R/'books-ii-vi-summary.json').write_text(json.dumps(bybook,indent=2)+'\n');print(json.dumps(summary,indent=2))
