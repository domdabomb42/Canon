"""Explicit source-derived test cases for selected Book II and III local rules.
The Python check is not Lean elaboration and these are not a legal-completeness test.
"""
from pathlib import Path
import ast,csv,json,collections
ROOT=Path(__file__).resolve().parents[1];R=ROOT/'review'
# Expectations chosen separately from the generated truth tables.
C=[
(230,'institutionAloneNoPayTitle',[True,True],True),
(230,'institutionAloneNoPayTitle',[True,False],False),
(296,'cooperationAgreementGate2023',[True,True,False],False),
(296,'cooperationAgreementGate2023',[True,True,True],True),
(378,'episcopalAgeQualification',[34],False),(378,'episcopalAgeQualification',[35],True),
(378,'episcopalPriestlyServiceQualification',[4],False),(378,'episcopalPriestlyServiceQualification',[5],True),
(378,'episcopalEducationQualification',[False,True],True),
(399,'quinquennialReportDuty',[True,True,True],False),
(399,'quinquennialReportDuty',[True,True,False],True),
(400,'adLiminaProxyRoute',[False,True,False,False],False),
(400,'adLiminaProxyRoute',[True,False,False,True],True),
(401,'graveCauseResignationRequest',[True,True,False],False),
(418,'oldSeeVacantByTransfer',[True,False],False),
(418,'oldSeeVacantByTransfer',[True,True],True),
(418,'formerVicarPowerCeases',[True,False,True],False),
(418,'formerVicarPowerCeases',[True,False,False],True),
(418,'transferredBishopFullRemuneration',[True,False],True),
(450,'otherRiteDeliberativeVoteRoute',[True,True,False],False),
(450,'otherRiteDeliberativeVoteRoute',[True,True,True],True),
(455,'decreeVotingGate',[False,False,12,12],False),
(455,'decreeVotingGate',[True,False,6,9],True),
(455,'decreeVotingGate',[True,False,5,9],False),
(455,'bindingDecreeGate',[True,False,True,True],False),
(463,'synodLaySelectionRoute',[True,False,False,True],True),
(463,'synodLaySelectionRoute',[True,True,False,True],False),
(463,'synodDeaneryPriestSelectionGate',[1,False,True],False),
(463,'synodDeaneryPriestSelectionGate',[1,True,True],True),
(463,'synodDeaneryPriestSelectionGate',[0,True,True],False),
(487,'ordinaryArchiveEntryRoute',[False,True,False],False),
(487,'ordinaryArchiveEntryRoute',[True,False,False],True),
(487,'ordinaryArchiveEntryRoute',[False,True,True],True),
(490,'vacantSecretArchiveAccess',[True,False,True],False),
(490,'vacantSecretArchiveAccess',[True,True,False],False),
(490,'vacantSecretArchiveAccess',[True,True,True],True),
(501,'presbyteralCouncilRenewalDeadline',[4],False),
(501,'presbyteralCouncilRenewalDeadline',[5],True),
(501,'presbyteralCouncilDissolutionGate',[True,False,True,False],False),
(501,'presbyteralCouncilDissolutionGate',[True,False,True,True],True),
(508,'noChapterPenitentiaryAppointmentDuty',[True,False],False),
(508,'noChapterPenitentiaryAppointmentDuty',[True,True],True),
(616,'autonomousHouseSuppressionGate',[True,True,True],False),
(616,'autonomousNunsMonasterySuppressionReserved',[True,True],True),
(638,'localOrdinaryWrittenConsentDuty',[True,True],True),
(638,'localOrdinaryWrittenConsentDuty',[True,False],False),
(656,'temporaryProfessionAgeGate',[17],False),(656,'temporaryProfessionAgeGate',[18],True),
(656,'temporaryProfessionFreeExpressionGate',[True,False,True,False],False),
(656,'temporaryProfessionFreeExpressionGate',[True,False,False,False],True),
(658,'perpetualProfessionAgeGate',[20],False),(658,'perpetualProfessionAgeGate',[21],True),
(658,'perpetualProfessionPriorDurationGate',[2,False],False),(658,'perpetualProfessionPriorDurationGate',[2,True],True),
(690,'autonomousMonasteryReadmissionRoute',[True,False,True],False),
(694,'automaticReligiousDismissalGround',[False,False,True,11],False),
(694,'automaticReligiousDismissalGround',[False,False,True,12],True),
(694,'automaticReligiousDismissalGround',[True,False,False,0],True),
(738,'societyInternalGovernanceDuty',[True,False],False),
(738,'societyInternalGovernanceDuty',[True,True],True),
(749,'infallibleDefinitionNotEstablished',[False],True),
(751,'heresyClassification',[True,False,True],False),
(766,'layPreachingGate',[True,True,True,True,True,True],False),
(766,'layPreachingGate',[True,True,True,True,True,False],True),
(767,'homilyDuty',[True,True,True],False),
(767,'homilyDuty',[True,True,False],True),
(767,'weekdayHomilyRecommended',[True,True],True),
(775,'conferenceCatechismGate',[True,False],False),
(775,'conferenceCatechismGate',[True,True],True),
(777,'accessibleCatechesisDuty',[True,True,False],False),
(777,'accessibleCatechesisDuty',[True,True,True],True),
(785,'missionaryDirectedFallback',[True,False,True],False),
(785,'missionaryDirectedFallback',[True,True,True],True),
(787,'baptismPreparationGate',[True,False],False),
(803,'catholicSchoolRecognition',[False,True,False],True),
(803,'catholicNameGate',[False],False),
(805,'religionTeacherRemovalGate',[True,True,False],False),
(808,'catholicUniversityNameGate',[True],True),
(817,'canonicalDegreeGate',[False,False],False),
(817,'canonicalDegreeGate',[False,True],True),
(818,'specifiedUniversityNormsExtend',[True,811],False),
(818,'specifiedUniversityNormsExtend',[True,812],True),
(825,'scripturePublicationApprovalGate',[True,False],True),
(825,'scriptureTranslationGate',[True,False],False),
(826,'prayerBookPublicationGate',[True,True,False],False),
(827,'churchDistributionGate',[True,True,False,True],True),
(829,'originalApprovalCarries',[True,True],False),
(830,'ordinaryPublicationPermissionRoute',[True,False,True,True,True],False),
(830,'ordinaryPublicationPermissionRoute',[True,True,True,True,True],True),
(831,'hostilePeriodicalWritingGate',[True,True,True,False],False),
(833,'rectorProfessionWitnessRoute',[False,False,True],False),
(833,'rectorProfessionWitnessRoute',[False,True,True],True),
(833,'universityTeacherProfessionDuty',[True,True,True],True),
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
(ROOT/'tests/fixtures/books_ii_iii_cases.lean').write_text('\n'.join(['import '+x for x in sorted(imports)]+['']+examples)+'\n')
rows=[x for x in json.loads((R/'provision-ledger.json').read_text(encoding='utf-8')) if 204<=x['canon']<=833]
bybook={}
for book,a,b in [(2,204,746),(3,747,833)]:
    subset=[x for x in rows if a<=x['canon']<=b];stats=collections.Counter(x['source_linkage_status'] for x in subset)
    bybook[book]={'provisions':len(subset),'explicit_links':sum(v for k,v in stats.items() if k.startswith('explicit_')),'automatic_hints':stats['automatic_candidate_hint_not_reviewed'],'unmapped':stats['unreviewed'],'certified':0}
    assert all(x['candidate_rules'] for x in subset),(book,'unmapped record')
    assert all(not x['all_consequences_formalized'] and not x['kernel_verified'] for x in subset)
# Audit each original/current inventory record, preserving unresolved dispositions.
with (R/'books-ii-iii-provision-assessment.csv').open('w',newline='',encoding='utf-8') as f:
    w=csv.writer(f);w.writerow(['book','canon','provision','source_linkage_status','candidate_rules','latin_url','english_url','remaining_gate','review_note'])
    for x in rows:
        w.writerow([2 if x['canon']<=746 else 3,x['canon'],x['provision'],x['source_linkage_status'],';'.join(x['candidate_rules']),x['latin_url'],x['english_url'],'Confirm authoritative version; decompose remaining consequences; kernel-check; legal review',x['review_note']])
summary={'independent_case_checks':len(C),'by_canon':dict(counts),'book_coverage':bybook,'new_kernel_verified':0,'exhaustive_semantic_certification':False}
(R/'books-ii-iii-scenario-checks.json').write_text(json.dumps(summary,indent=2)+'\n');(R/'books-ii-iii-summary.json').write_text(json.dumps(bybook,indent=2)+'\n');print(json.dumps(summary,indent=2))
