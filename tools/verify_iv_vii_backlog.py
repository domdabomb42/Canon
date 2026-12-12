"""Independent legal edge cases; evaluate rule specs and emit Lean fixtures.
These checks are neither a proof of canonical fidelity nor Lean kernel results.
"""
import ast,csv,json,collections
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];R=ROOT/'review'
C=[
(849,'baptismWashingMatterFormGate',[False,True,True],False),
(849,'baptismWashingMatterFormGate',[True,True,True],True),
(849,'baptismSalvificNecessityDescription',[False,True],True),
(849,'baptismCharacterConsequence',[False],False),
(919,'communionFastViolation',[59,True,False,False],True),
(919,'communionFastViolation',[60,True,False,False],False),
(919,'communionFastViolation',[1,True,True,False],False),
(919,'communionFastViolation',[1,True,False,True],False),
(924,'eucharisticBreadPrescription',[True,False,True],False),
(924,'eucharisticBreadPrescription',[True,True,True],True),
(961,'generalAbsolutionExceptionGate',[True,True,False,False,False,False],True),
(961,'generalAbsolutionExceptionGate',[False,False,True,True,True,True],False),
(961,'generalAbsolutionExceptionGate',[False,False,True,True,False,False],False),
(961,'generalAbsolutionExceptionGate',[False,False,True,True,False,True],True),
(967,'portableHabitualFacultyGate',[False,True,False,True,False],False),
(967,'portableHabitualFacultyGate',[False,True,False,False,True],False),
(967,'portableHabitualFacultyGate',[False,False,True,False,False],True),
(1091,'directConsanguinityInvalidity',[True],True),
(1145,'privateInterrogationValidityGate',[True],True),
(1145,'privateInterrogationLiceityGate',[True,False],False),
(1145,'privateInterrogationLiceityGate',[True,True],True),
(1145,'silenceNegativeResponse',[True,False,True],False),
(1145,'silenceNegativeResponse',[True,True,True],True),
(1425,'continuingSingleClericalJudgePermission',[True,True,True,True,False],False),
(1425,'continuingSingleClericalJudgePermission',[True,False,True,True,True],False),
(1425,'continuingSingleClericalJudgePermission',[True,True,True,True,True],True),
(1433,'uncitedOfficialActsNull',[True,True,False,False,True],True),
(1433,'uncitedOfficialActsNull',[True,True,False,True,True],False),
(1433,'uncitedOfficialActsNull',[True,True,False,True,False],True),
(1433,'uncitedOfficialActsNull',[True,True,True,False,False],False),
(1434,'officialHearingDuty',[True,True,True],False),
(1434,'officialHearingDuty',[True,True,False],True),
(1448,'kinshipRecusalDuty',[True,False,True,4],True),
(1448,'kinshipRecusalDuty',[True,False,True,5],False),
(1448,'kinshipRecusalDuty',[True,True,False,9],True),
(1453,'secondInstanceTimeTarget',[6],True),
(1453,'secondInstanceTimeTarget',[7],False),
(1462,'latePeremptoryExceptionStillAdmissible',[True,True],True),
(1462,'latePeremptoryExpensesDuty',[True,True,False],True),
(1462,'latePeremptoryExpensesDuty',[True,True,True],False),
(1478,'youngerMinorCuratorRoute',[True,True,13],True),
(1478,'youngerMinorCuratorRoute',[True,True,14],False),
(1484,'lateMandateActNoForce',[True,False],True),
(1484,'lateMandateActNoForce',[True,True],False),
(1492,'ordinaryActionExtinction',[True,True,True],False),
(1496,'sequestrationWith1498Exception',[True,True,True,True,False],True),
(1496,'sequestrationWith1498Exception',[True,True,True,True,True],False),
(1508,'petitionAttachmentDuty',[True,True,True,True],False),
(1508,'petitionAttachmentDuty',[True,True,True,False],True),
(1548,'ministerialOrProfessionalExemption',[True,True,False,False],True),
(1548,'graveHarmResponseExemption',[False,True,False,True],True),
(1550,'ordinaryWitnessExclusion',[13,False],True),
(1550,'ordinaryWitnessExclusion',[14,False],False),
(1550,'ordinaryWitnessExclusion',[40,True],True),
(1550,'priestConfessionalTestimonyBar',[True,True],True),
(1550,'confessionInformationEvidenceBar',[True],True),
(1557,'citedWitnessResponseCompliance',[True,False,True],True),
(1557,'citedWitnessResponseCompliance',[True,False,False],False),
(1559,'partyWitnessAttendanceWithSpecialLaw',[True,False],False),
(1596,'interventionInterestRoleGate',[True,False,True],True),
(1598,'actDisclosureDuty',[True,True,True,True,False,True],True),
(1598,'actDisclosureDuty',[True,True,True,True,True,True],False),
(1608,'unprovenClaimDismissalDuty',[False,False],True),
(1608,'unprovenClaimDismissalDuty',[False,True],False),
(1608,'favorOfLawJudgmentDuty',[False,True],True),
(1630,'appealIntroductionForumDeadlineGate',[True,15],True),
(1630,'appealIntroductionForumDeadlineGate',[True,16],False),
(1630,'appealIntroductionForumDeadlineGate',[False,1],False),
(1637,'incidentalAppealExceptionToOrdinaryDeadline',[True,16],False),
(1647,'restitutioInitialExecutionSuspension',[True,True],False),
(1647,'restitutioInitialExecutionSuspension',[True,False],True),
(1650,'provisionalExecutionAuthorityGate',[False,True,False,True,True],False),
(1650,'provisionalExecutionAuthorityGate',[False,True,True,True,True],True),
(1677,'marriageExaminationAttendanceRight',[False,True,False,False],False),
(1677,'marriageUnpublishedActsInspectionRight',[False,True,False],True),
(1723,'appointedDefenseContinues',[True,False],True),
(1723,'appointedDefenseContinues',[True,True],False),
(1728,'accusedOathAdministrationBar',[True],True),
(1730,'deferredDamagesAdjudicationDuty',[True,True,True,False],True),
(1730,'deferredDamagesAdjudicationDuty',[True,True,True,True],False),
]
idx={(x['canon'],q['name']):(x,q) for x in json.loads((R/'semantic-index.json').read_text()) for q in x['rules']}
imports=set();examples=[]
for n,name,args,expected in C:
 x,q=idx[n,name];assert len(args)==len(q['args']),(n,name)
 actual=eval(compile(ast.parse(q['expression'],mode='eval'),'<rule>','eval'),{'__builtins__':{}},dict(zip([a for a,t in q['args']],args)))
 assert actual==expected,(n,name,actual,expected)
 mod=x['lean_file'].removesuffix('.lean').replace('/','.');imports.add(mod)
 val=lambda v:str(v).lower() if type(v)==bool else str(v)
 examples.append(f'example : {mod}.{name} {" ".join(map(val,args))} = {val(expected)} := by decide')
(ROOT/'tests/fixtures/iv_vii_backlog_cases.lean').write_text('\n'.join(['import '+x for x in sorted(imports)]+['']+examples)+'\n')
baseline=json.loads((R/'iv-vii-backlog-baseline.json').read_text());review=json.loads((R/'iv-vii-automatic-manual-review.json').read_text());ledger=json.loads((R/'provision-ledger.json').read_text());legacy=json.loads((R/'iv-vii-legacy-candidate-exclusions.json').read_text());ld={(x['canon'],x['provision']):x for x in ledger};automatic={(int(x['canon']),x['provision']) for x in baseline if x['source_linkage_status'].startswith('automatic')};unmapped={(int(x['canon']),x['provision']) for x in baseline if x['source_linkage_status']=='unreviewed'}
assert len(automatic)==404 and len(unmapped)==84
assert {(x['canon'],x['provision']) for x in review}==automatic
assert all(ld[k]['source_linkage_status'].startswith('explicit_') for k in automatic)
assert all(ld[k]['source_linkage_status'].startswith('explicit_') for k in unmapped-{(1129,'preamble'),(1129,'p1')})
assert (1129,'main') in ld and (1129,'preamble') not in ld and (1129,'p1') not in ld
assert all(x['source_linkage_status'].startswith('explicit_') and x['candidate_rules'] for x in ledger)
assert all(not x['kernel_verified'] and not x['all_consequences_formalized'] for x in ledger)
for x in legacy:assert x['legacy_rule'] not in ld[x['canon'],x['provision']]['candidate_rules']
with (R/'iv-vii-automatic-manual-review.csv').open('w',encoding='utf-8',newline='') as f:
 w=csv.DictWriter(f,fieldnames=list(review[0]));w.writeheader();w.writerows({k:';'.join(v) if isinstance(v,list) else v for k,v in x.items()} for x in review)
with (R/'iv-vii-unmapped-closure-audit.csv').open('w',encoding='utf-8',newline='') as f:
 w=csv.writer(f);w.writerow(['canon','original_provision','resolution','current_provision','candidate_rules','review_note'])
 for n,p in sorted(unmapped):
  q='main' if n==1129 else p;r=ld[n,q];w.writerow([n,p,'parser correction' if n==1129 else 'new candidate formalization',q,';'.join(r['candidate_rules']),r['review_note']])
report={'original_unmapped_records':84,'genuine_unmapped_provisions_addressed':82,'spurious_records_replaced':2,'original_automatic_records_reviewed':404,'assessment_counts':dict(collections.Counter(x['assessment'] for x in review)),'legacy_candidates_excluded_from_reviewed_links':len(legacy),'new_independent_scenario_checks':len(C),'ledger_provisions':len(ledger),'all_explicitly_mapped':True,'fully_certified_provisions':0,'new_kernel_verified':0,'locked_bilingual_corpus_available':False,'complete_semantics_certified':False}
(R/'iv-vii-backlog-checks.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
