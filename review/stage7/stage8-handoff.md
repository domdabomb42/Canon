# Stage 7 to Stage 8 handoff

Stage 8 is research-only and currently treats Stage 7 and Stage 5 data as
metadata. The Stage 7 registry is at
`review/stage7/integration-registry.json`, schema version 1. Its `integrated`
label means a theorem links the mapped declarations under visible assumptions;
it is not an evidentiary status and must not become an SMT constraint by
itself. Stage 8 should preserve the `source_records` hashes, dependency IDs,
version/source qualifications, and explicit assumptions when reading it.

The current Stage 8 adapter in `research/stage8/analyze.py` reads
`results/unified_formalization_registry.json` as Stage 7 metadata and will not
discover the new `review/stage7` registry by itself. An adapter path update is
needed in that workstream. The Stage 7 task did not modify `research/` or the
legacy results registry.

Stage 7 public Lean additions are imported from `CanonLaw.lean`:

- `CanonLaw.Stage7.PenalIntegration.PenalMatter`
- `CanonLaw.Stage7.PenalIntegration.Canon1321NecessaryThreshold`
- `CanonLaw.Stage7.PenalIntegration.Canon1323Exempt`
- `CanonLaw.Stage7.PenalIntegration.Canon1324Mitigated`
- `CanonLaw.Stage7.PenalIntegration.AutomaticPenaltyScreen`
- `CanonLaw.Stage7.PenalIntegration.Canon1720DecreeProcedureReady`
- `CanonLaw.Stage7.PenalIntegration.Canon1342NecessaryDecreeGate`
- `CanonLaw.Stage7.SacramentalProcedure.PersonBaptismCase`
- `CanonLaw.Stage7.SacramentalProcedure.MayBringCanonicalAction`
- `CanonLaw.Stage7.SacramentalProcedure.OtherSacramentValidityGate`
- `CanonLaw.Stage7.AdministratorOfficeIntegration.AdministratorAssumptionCase`
- `CanonLaw.Stage7.AdministratorOfficeIntegration.PowerGateByCanon427`
- `CanonLaw.Stage7.AdministratorOfficeIntegration.ProfessionDutyByCanon833`
- `CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase`
- `CanonLaw.Stage7.ContractEvidenceIntegration.CivilContractNormsReceivedByCanon1290`
- `CanonLaw.Stage7.ContractEvidenceIntegration.WitnessEvidenceRouteByCanon1547`
- `CanonLaw.Stage7.LiturgicalEditionIntegration.EditionKind`
- `CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase`
- `CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionPublicationGate`
- `CanonLaw.Stage7.SpecifiedFacultyIntegration.SpecifiedFacultyCase`
- `CanonLaw.Stage7.SpecifiedFacultyIntegration.FacultySuppliedByCanon144`
- `CanonLaw.Stage7.SpecifiedFacultyIntegration.AbsolutionMinisterGateByCanon966`
- `CanonLaw.Stage7.SpecifiedFacultyIntegration.ConfirmationFacultyCase`
- `CanonLaw.Stage7.SpecifiedFacultyIntegration.ConfirmationMinisterGateByCanon882`
- `CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterFacultyCase`
- `CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterRouteByCanons144And883`
- `CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase`
- `CanonLaw.Stage7.OrdinaryCompetenceIntegration.NamedCompetenceByCanon134`
- `CanonLaw.Stage7.OrdinaryCompetenceIntegration.LocalOrdinaryPowerByCanon381`
- `CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase`
- `CanonLaw.Stage7.PastoralConfirmationIntegration.EntrustedDangerConfirmationByCanon530`
- `CanonLaw.Stage7.PastoralConfirmationIntegration.ConfirmationFacultyByCanon883`
- `CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase`
- `CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsDutyByCanon532`
- `CanonLaw.Stage7.ParishGoodsIntegration.AdministrationDutyByCanon1282`
- `CanonLaw.Stage7.ParishGoodsIntegration.InitialInventoryAndOathDutiesByCanon1283`
- `CanonLaw.Stage7.ParishGoodsIntegration.ExtraordinaryActInvalidByCanon1281`
- `CanonLaw.Stage7.ParishGoodsIntegration.CivilLitigationPermissionByCanon1288`
- `CanonLaw.Stage7.ParishGoodsIntegration.CharitableDonationGateByCanon1285`
- `CanonLaw.Stage7.ParishGoodsIntegration.WorkerDutiesByCanon1286`
- `CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase`
- `CanonLaw.Stage7.SeminaryConfessionIntegration.ResidentConfessionExceptionByCanon985`
- `CanonLaw.Stage7.SeminaryConfessionIntegration.RectorPastorRouteByCanon262`
- `CanonLaw.Stage7.OrdinaryClassificationIntegration.ChurchJurisdictionCase`
- `CanonLaw.Stage7.OrdinaryClassificationIntegration.OrdinaryByCanon134`
- `CanonLaw.Stage7.OrdinaryClassificationIntegration.ParticularChurchAnalogueByCanon368`
- `CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase`
- `CanonLaw.Stage7.CollectionCompetenceIntegration.SeminaryTaxCompetenceByCanon264`
- `CanonLaw.Stage7.CollectionCompetenceIntegration.SpecialCollectionCompetenceByCanon1266`
- `CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionRemittanceDutyByCanon1266`
- `CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase`
- `CanonLaw.Stage7.MarriageRegisterIntegration.OrdinaryStatusRegisterDutyByCanon535`
- `CanonLaw.Stage7.MarriageRegisterIntegration.SecretMarriageRegisterDutyByCanon1133`
- `CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase`
- `CanonLaw.Stage7.PiousGoodsIntegration.OversightByCanon325`
- `CanonLaw.Stage7.PiousGoodsIntegration.ExecutorCompetenceByCanon1301`
- `CanonLaw.Stage7.PiousGoodsIntegration.ExecutionOversightByCanon1301`
- `CanonLaw.Stage7.ConsentProcedureIntegration.ConsentProcedureCase`
- `CanonLaw.Stage7.ConsentProcedureIntegration.ConsentObtainedByCanon127`
- `CanonLaw.Stage7.ConsentProcedureIntegration.ConsentConditionByCanon627`
- `CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase`
- `CanonLaw.Stage7.UrgentDispensationIntegration.CelibacyNotImpliedByCanon291`
- `CanonLaw.Stage7.UrgentDispensationIntegration.UrgentOrdinaryRouteByCanon87`
- `CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase`
- `CanonLaw.Stage7.InstituteChurchPermissionIntegration.ChurchMinistryRightByCanon611`
- `CanonLaw.Stage7.InstituteChurchPermissionIntegration.ConstructionPermissionByCanon1215`
- `CanonLaw.Stage7.InstituteChurchPermissionIntegration.AdditionalHousePermissionByCanon1215`
- `CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase`
- `CanonLaw.Stage7.OfferingRecordsIntegration.FoundationRecordDutyByCanon1307`
- `CanonLaw.Stage7.OfferingRecordsIntegration.MassOfferingRegisterDutyByCanon958`
- `CanonLaw.Stage7.OfferingRecordsIntegration.AnnualOfferingRegisterInspectionByCanon958`
- `CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase`
- `CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutoryDecreeGateByCanon1651`
- `CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionPrescriptionByCanon1363`
- `CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionRouteByCanons1363And1651`
- `CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase`
- `CanonLaw.Stage7.FinanceOfficerIntegration.AppointmentGateByCanon494`
- `CanonLaw.Stage7.FinanceOfficerIntegration.DelegatedFunctionByCanon1278`
- `CanonLaw.Stage7.FinanceOfficerIntegration.AnnualAccountDutyByCanon494`
- `CanonLaw.Stage7.FinanceOfficerIntegration.ExpenseAuthorityByCanon494`
- `CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase`
- `CanonLaw.Stage7.FoundationPurposeIntegration.EcclesialPurposeByCanon114`
- `CanonLaw.Stage7.FoundationPurposeIntegration.AutonomousFoundationClassByCanon1303`
- `CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase`
- `CanonLaw.Stage7.AlienationPermissionIntegration.DiocesanAlienationConsentByCanon1292`
- `CanonLaw.Stage7.AlienationPermissionIntegration.InstituteAlienationGateByCanon638`
- `CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase`
- `CanonLaw.Stage7.ClergySupportIntegration.SupportInstituteDutyByCanon1274`
- `CanonLaw.Stage7.ClergySupportIntegration.RemunerationRightByCanon281`
- `CanonLaw.Stage7.ClergySupportIntegration.SocialSupportRightByCanon281`
- `CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase`
- `CanonLaw.Stage7.ConfirmationRegisterIntegration.NoticeForBaptismAnnotationByCanon895`
- `CanonLaw.Stage7.ConfirmationRegisterIntegration.BaptismStatusEntryDutyByCanon535`
- `CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase`
- `CanonLaw.Stage7.ConfirmationRegisterIntegration.NoticeForBaptismAnnotationByCanon1054`
- `CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationEntryDutyByCanon535`
- `CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase`
- `CanonLaw.Stage7.PastoralAnointingIntegration.EntrustedAnointingFunctionByCanon530`
- `CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingDutyByCanon1003`
- `CanonLaw.Stage7.PastoralAnointingIntegration.OtherPriestLiceityByCanon1003`

The Book VI/VII bridge keeps the same offender and offense event, requires a
source/fact premise connecting delict certainty with external violation, and
does not infer grave imputability, guilt, or penalty from procedural readiness.
Its c.1342/c.1720 link derives only the procedural-input premise; just reasons,
defense, certainty, guilt, and penalty conclusions remain distinct.
The Book II/III bridge keeps election/acceptance power and the profession duty
separate for one person and timeline; a missed duty has no modeled invalidity
or liceity consequence.
The Book V/VII bridge keeps contract-norm reception separate from a
judge-directed witness route; it does not decide contract validity, testimony
truth, or proof sufficiency.
The Book I/IV bridge retains an explicit same-case listed-faculty premise and
the separate priest condition; it proves only the c.966 minister gate, not
complete sacramental validity.
The Book I/II bridge keeps named executive competence distinct from local
ordinary power and requires jurisdiction, matter, and non-reservation facts
for the latter.
The Book II/IV bridge keeps c.530's entrusted pastoral function distinct from
c.883's priest faculty, tied to one minister and event with priest status and
danger of death explicit.
The Book II/V bridge ties the parish administration role to selected
accountability duties while keeping extraordinary-act validity and public
civil-litigation permission as separate effects.
The Book II/IV seminary bridge passes the c.985 resident-confession exception
as the explicit exclusion condition on c.262's rector route.
The Book I/II classification bridge keeps the c.368 contrary-indication
condition separate from c.134 ordinary classification.
The Book III/IV bridge preserves distinct translation-confirmation and
adaptation-recognition routes; its c.838 applicability remains version-scoped
because Stage 5 has no selector for that provision.
The c.144 specified-faculty interfaces also cover c.882 confirmation and the
c.883 initiating-presbyter route, retaining each target rule's local conditions.
The Book II/IV marriage-register bridge routes secret marriages to the special
register and ordinary marriages to the status-register path.
The Book VI/VII execution bridge keeps the executory decree prerequisite and
prescription bar separate and models only their local composition.
The Book II/V finance-officer bridge preserves appointment, delegation,
annual accounting, and expense authority as distinct predicates.
The Book I/V foundation bridge derives the c.1303 purpose input from c.114;
competent erection as a juridic person remains an explicit premise.
The Book II/V alienation bridge preserves the c.1292 and c.638 consent layers,
including Holy See and local Ordinary permissions as separate conditions.
The Book II/V pious-goods bridge keeps executor competence and oversight
distinct while preserving the c.1301 contrary-clause effect.
The Book II/V collection bridge keeps seminary-tax authority, special
collection authority, and remittance as separate gates for one ordinary.
The Book I/II consent bridge derives only c.627's modeled c.127 group-consent
input and leaves other consent and act-validity requirements open.
The Book I/II c.87/c.291 bridge only proves that the modeled c.291 exception
blocks the local c.87 urgent route; it decides no actual dispensation.
The Book II/IV church bridge keeps institute rights distinct from c.1215
construction and house permissions. The Book IV/V register bridge separates
foundation records from the special mass-offering register.

The Book II/V clergy-support bridge keeps the c.1274 institutional provision duty separate from c.281 individual remuneration and social-support predicates for the same identified case; an alternative arrangement affects only the modeled default institute duty.

The Book IV/II confirmation-register bridge connects c.895 notice for one identified person and event to c.535's separate baptism-register entry condition. Register availability remains explicit; the result concerns records only.

The Book IV/II ordination-register bridge links c.1054 notice for one identified person and ordination to c.535?s separate baptism-register entry condition. Register availability remains explicit; the result concerns records only.

The Book II/IV anointing bridge connects c.530?s entrusted pastor function with c.1003?s pastoral duty/right for one identified person and event. The separate other-priest liceity route does not transfer that function, and no validity result is inferred.
