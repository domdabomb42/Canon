import CanonLaw.Stage4.AdministrativeActs
import CanonLaw.Stage4.AdministrativeDerogation
import CanonLaw.Stage4.AdministrativeExecution
import CanonLaw.Stage4.AdministrativeInterpretation
import CanonLaw.Stage4.AdministrativeIssuance
import CanonLaw.Stage4.AdministrativeRevocation
import CanonLaw.Stage4.AdministrativeWriting
import CanonLaw.Stage4.DecreeEffectAndNotice
import CanonLaw.Stage4.DecreeInvestigation
import CanonLaw.Stage4.DecreeNotificationExceptions
import CanonLaw.Stage4.DecreeResponseTime
import CanonLaw.Stage4.DecreeScopeAndPriority
import CanonLaw.Stage4.DecreesAndPrecepts
import CanonLaw.Stage4.GeneralDecreesAndInstructions
import CanonLaw.Stage4.RescriptDefinitionAndPresentation
import CanonLaw.Stage4.RescriptDenialHistory
import CanonLaw.Stage4.RescriptPriorityAndRecourse
import CanonLaw.Stage4.RescriptRequestTruth
import CanonLaw.Stage4.ValidityConditionWording


-- CIC:33:p1@reconciled
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon33p1_other_law_conflict (c : ExecutoryDecreeCase) (text : String) (v : VersionId) (_other : Ne v c.law) (_notParentConflict : Not (c.conflictsWithLaw c.decree.id c.law text)) (conflict : c.conflictsWithLaw c.decree.id v text) : Not (ClauseEligibleByCanon33p1 c text) := conflict_with_any_applicable_law_blocks_executory_clause c text v conflict
#print axioms worker1_canon33p1_other_law_conflict
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon33p1_no_derogation (c : ExecutoryDecreeCase) (effect : ActId -> VersionId -> Prop) (v : VersionId) (derogates : effect c.decree.id v) : Not (NonDerogationCompliesByCanon33p1 c effect) := executory_decree_derogation_violates_canon33p1 c effect v derogates
#print axioms worker1_canon33p1_no_derogation

-- CIC:33:p2@reconciled
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon33p2_unselected_revocation (c : ExecutoryDecreeCase) (a : ActId) (p : SubjectId) (t : Instant) (_none : c.revocationAct = none) (competent : c.revokerCompetent a) (rep : c.explicitRevocation a c.decree.id t) : And (CeasedByCanon33p2 c t) (Not (ObligedByCanon32 c p t)) := by
  have ceased : CeasedByCanon33p2 c t := .explicit a competent rep
  exact And.intro ceased (ceased_executory_decree_cannot_bind_by_canon32 c p t ceased)
#print axioms worker1_canon33p2_unselected_revocation
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon33p2_expiry_alone (c : ExecutoryDecreeCase) (t : Instant) (noRev : forall a, c.revokerCompetent a -> And (Not (c.explicitRevocation a c.decree.id t)) (Not (c.implicitRevocation a c.decree.id t))) (lawOperative : Not (c.lawCeased c.law t)) (noClause : Not (c.expressExpiryClause c.version)) (expiry : c.issuerPowerExpired c.issuer t) : Not (CeasedByCanon33p2 c t) := issuer_expiry_alone_does_not_end_executory_decree c t noRev lawOperative noClause expiry
#print axioms worker1_canon33p2_expiry_alone

-- CIC:34:p1@reconciled
open CanonLaw.Stage4.GeneralDecreesAndInstructions in
theorem worker1_canon34p1_no_determination (c : InstructionAuthorization) (_clarifies : c.explains c.instruction c.law) (noMethod : Not (c.determinesMethod c.instruction c.law)) : Not (MayIssueInstructionByCanon34p1 c) := fun h => noMethod h.2.2.2.2
#print axioms worker1_canon34p1_no_determination
open CanonLaw.Stage4.GeneralDecreesAndInstructions in
theorem worker1_canon34p1_proposal (c : InstructionAuthorization) (power : c.executivePower c.issuer) (competent : c.withinCompetence c.issuer c.instruction) (clarifies : c.explains c.instruction c.law) (elaborates : c.elaboratesMethod c.instruction c.law) (method : c.determinesMethod c.instruction c.law) : MayIssueInstructionByCanon34p1 c := And.intro power (And.intro competent (And.intro clarifies (And.intro elaborates method)))
#print axioms worker1_canon34p1_proposal
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon34p1_prior_executor (c : InstructionCase) (p : SubjectId) (t u : Instant) (_oldDuty : c.dutyToExecuteLaw p c.law t) (noCurrentDuty : Not (c.dutyToExecuteLaw p c.law u)) : Not (ObligedByCanon34p1 c p u) := instruction_does_not_bind_nonexecutor c p u noCurrentDuty
#print axioms worker1_canon34p1_prior_executor

-- CIC:34:p2@reconciled
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon34p2_other_law_conflict (c : InstructionCase) (text : String) (v : VersionId) (_distinct : Ne v c.law) (_reconcilableParent : Not (c.irreconcilableWithLaw c.instruction.id c.law text)) (conflict : c.irreconcilableWithLaw c.instruction.id v text) : Not (OrdinanceEligibleByCanon34p2 c text) := irreconcilability_with_any_applicable_law_blocks_instruction c text v conflict
#print axioms worker1_canon34p2_other_law_conflict
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon34p2_no_derogation (c : InstructionCase) (effect : ActId -> VersionId -> Prop) (v : VersionId) (derogates : effect c.instruction.id v) : Not (NonDerogationCompliesByCanon34p2 c effect) := instruction_derogation_violates_canon34p2 c effect v derogates
#print axioms worker1_canon34p2_no_derogation

-- CIC:34:p3@reconciled
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon34p3_unselected_superior_revocation (c : InstructionCase) (a : ActId) (p : SubjectId) (t : Instant) (_none : c.revocationAct = none) (issuerOrSuperior : c.issuedByOrSuperior a c.issuer) (competent : c.revocationAuthorityCompetent a c.instruction.id) (rep : c.implicitlyRevokes a c.instruction.id t) : And (CeasedByCanon34p3 c t) (Not (ObligedByCanon34p1 c p t)) := by
  have ceased : CeasedByCanon34p3 c t := .implicit a issuerOrSuperior competent rep
  exact And.intro ceased (ceased_instruction_cannot_bind_executor c p t ceased)
#print axioms worker1_canon34p3_unselected_superior_revocation
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon34p3_parent_law_cessation (c : InstructionCase) (t : Instant) (ceased : c.parentLawCeased c.law t) : CeasedByCanon34p3 c t := .lawCeased ceased
#print axioms worker1_canon34p3_parent_law_cessation

-- CIC:35:main@reconciled
open CanonLaw.Stage4.AdministrativeIssuance in
theorem worker1_canon35_outside_competence (c : AdministrativeIssueCase) (_power : c.executivePowerAt c.act.issuer c.act.issuedAt) (outside : Not (c.withinCompetenceForAct c.act.issuer c.act.identity)) : Not (MayIssueByCanon35 c) := executive_power_without_act_competence_does_not_suffice c outside
#print axioms worker1_canon35_outside_competence

-- CIC:36:p1@reconciled
open CanonLaw.Stage4.AdministrativeInterpretation in
theorem worker1_canon36p1_rights_restriction_original (c : InterpretationCase) (_shorter : c.selectedRightsReading = .latinAcquiredRights) (doubt : c.inDoubt c.act c.matter) (restriction : c.restrictsPersonalRights c.act) : WidthByCanon36p1 c .strict := restriction_of_personal_rights_requires_strict_width c doubt restriction
#print axioms worker1_canon36p1_rights_restriction_original
open CanonLaw.Stage4.AdministrativeInterpretation in
theorem worker1_canon36p1_wrong_width (c : InterpretationCase) (doubt : c.inDoubt c.act c.matter) (category : StrictCategory c) (proposed : c.proposedWidth = some .broad) : Not (ReadingByCanon36p1 c) := broad_proposal_conflicts_with_strict_doubt c doubt category proposed
#print axioms worker1_canon36p1_wrong_width

-- CIC:36:p2@reconciled
open CanonLaw.Stage4.AdministrativeInterpretation in
theorem worker1_canon36p2_broad_no_extension (c : InterpretationCase) (_broad : WidthByCanon36p1 c .broad) (unexpressed : Not (c.expressed c.act c.matter)) : Not (ApplicationByCanon36p2 c) := unexpressed_case_cannot_be_extended c unexpressed
#print axioms worker1_canon36p2_broad_no_extension

-- CIC:37:main@reconciled
open CanonLaw.Stage4.AdministrativeWriting CanonLaw.Ontology in
theorem worker1_canon37_identified_unwritten_execution (c : WritingCase) (r : ExecutionWritingScope) (scope : ExecutionWritingApplies r c) (e : ActId) (related : c.executionOf e c.act.identity) (unwritten : Not (c.executionWritten e)) : Not (MeetsCanon37WritingDuties r c) := unwritten_identified_execution_violates_canon37 r c scope e related unwritten
#print axioms worker1_canon37_identified_unwritten_execution

-- CIC:38:main@reconciled
open CanonLaw.Stage4.AdministrativeDerogation CanonLaw.Ontology in
theorem worker1_canon38_unselected_conflict (c : DerogationCase) (v : VersionId) (t : Instant) (_none : c.contraryLaw = none) (conflict : c.lawConflict c.act.identity c.matter v) (noSpecific : forall clause, ExpressClauseForMatter c clause -> Not (c.expresslyDerogatesLaw clause v)) : Not (EffectByCanon38 c t) := unaddressed_law_conflict_blocks_matter c v t conflict noSpecific
#print axioms worker1_canon38_unselected_conflict
open CanonLaw.Stage4.AdministrativeDerogation CanonLaw.BookI.Canon4 in
theorem worker1_canon38_unselected_other_title (c : DerogationCase) (title : Title) (_none : c.acquiredTitle = none) (other : c.acquiredRightOfAnother title) (injury : c.injuresTitle c.act.identity c.matter title) : InjuresAcquiredRight c := Exists.intro title (And.intro other injury)
#print axioms worker1_canon38_unselected_other_title

-- CIC:39:main@reconciled
open CanonLaw.Stage4.ValidityConditionWording in
theorem worker1_canon39_other_particle (c : WrittenCondition) (w : String) (other : c.particle = .other w) : Not (EligibleForValidityDesignationByCanon39 c) := noncanonical_particle_cannot_qualify c w other
#print axioms worker1_canon39_other_particle

-- CIC:40:main@reconciled
open CanonLaw.Stage4.AdministrativeExecution in
theorem worker1_canon40_equal_time_not_prior (c : LetterCase) (authAtOrAfter : forall t, c.authenticityVerifiedAt c.executionCase.executor c.letter t -> c.executionCase.executedAt.tick <= t.tick) (noNotice : Not (PriorIssuerNoticeBeforeExecution c)) : InvalidExecutionByCanon40 c := no_prior_authenticity_or_notice_invalidates_execution c authAtOrAfter noNotice
#print axioms worker1_canon40_equal_time_not_prior

-- CIC:41:main@reconciled
open CanonLaw.Stage4.AdministrativeExecution in
theorem worker1_canon41_no_manifest_refusal (c : MereExecutorCase) (mere : c.mereTaskOfExecution) (notNull : Not (c.manifestlyNull c.executionCase.administrativeAct.identity)) (noGrave : Not (c.manifestGraveCauseAgainstSustaining c.executionCase.administrativeAct.identity)) (noManifest : Not (c.manifestlyAppearsConditionsUnfulfilled c.executionCase.administrativeAct.identity)) : Not (RefusalCompliesByCanon41 c True) := fun complies => (no_manifest_exception_prevents_refusal c notNull noGrave noManifest) (complies mere True.intro)
#print axioms worker1_canon41_no_manifest_refusal
open CanonLaw.Stage4.AdministrativeExecution in
theorem worker1_canon41_missing_suspension (c : MereExecutorCase) (duty : MustSuspendByCanon41 c) : Not (SuspensionCompliesByCanon41 c False) := fun compliant => compliant duty
#print axioms worker1_canon41_missing_suspension

-- CIC:42:main@reconciled
open CanonLaw.Stage4.AdministrativeExecution in
theorem worker1_canon42_only_condition_failure (c : MandatedExecutionCase) (essentialFail : Not (c.essentialLetterConditionsFulfilled c.executionCase.execution c.executionCase.administrativeAct.identity)) (formOk : c.substantialProceduralFormObserved c.executionCase.execution c.executionCase.administrativeAct.identity) : And (InvalidExecutionByCanon42 .eitherFailure c) (Not (InvalidExecutionByCanon42 .bothFailures c)) := And.intro (Or.inl essentialFail) (fun h => h.2 formOk)
#print axioms worker1_canon42_only_condition_failure

-- CIC:43:main@reconciled
open CanonLaw.Stage4.AdministrativeExecution in
theorem worker1_canon43_self_no_substitution (c : SubstitutionCase) (self : c.substitute = c.executionCase.executor) : Not (MaySubstituteExecutorByCanon43 c) := fun h => h.2.2.2.2 self
#print axioms worker1_canon43_self_no_substitution
open CanonLaw.Stage4.AdministrativeExecution in
theorem worker1_canon43_preparatory_before_assignment (c : SubstitutionCase) (other : Ne c.substitute c.executionCase.executor) (bar : c.substitutionProhibited c.executionCase.administrativeAct.identity) (_notAssigned : Not (PreparatoryAssignmentOccurred c)) : MayAssignPreparatoryActsByCanon43 c := And.intro c.executionCase.executorAuthorized (And.intro other (Or.inl bar))
#print axioms worker1_canon43_preparatory_before_assignment

-- CIC:44:main@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_canon44_personal_selection_bar (c : ExecutorSuccessionCase) (_succession : c.succeedsInOffice c.successor c.originalExecutor c.executorOffice) (personal : c.selectedForPersonalQualifications) : Not (MaySuccessorExecuteByCanon44 c) := personal_selection_blocks_successor_route c personal
#print axioms worker1_canon44_personal_selection_bar

-- CIC:45:main@reconciled
open CanonLaw.Stage4.AdministrativeActs CanonLaw.Ontology in
theorem worker1_canon45_error_of_other (c : ExecutionRetryCase) (other : SubjectId) (_distinct : Ne other c.executor) (_otherError : c.erroneousExecution c.firstExecution.id other) (noOwnError : Not (c.erroneousExecution c.firstExecution.id c.executor)) : Not (MayRetryByCanon45 c) := fun permission => noOwnError permission.1
#print axioms worker1_canon45_error_of_other
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_canon45_same_event_not_retry (c : ExecutionRetryCase) (sameEvent : c.proposedRetry = c.firstExecution.id) : Not (MayRetryByCanon45 c) := fun permission => permission.2.2.2 sameEvent
#print axioms worker1_canon45_same_event_not_retry

-- CIC:46:main@reconciled
open CanonLaw.Stage4.AdministrativeActs CanonLaw.Ontology in
theorem worker1_canon46_unselected_expiry_exception (c : IssuerExpiryCase) (v : WitnessId) (_none : c.expressContrarySource = none) (ex : c.expresslyEndsOnExpiry v c.act.identity) : Not (IssuerExpiryDoesNotTerminateByCanon46 c) := fun h => h (Exists.intro v ex)
#print axioms worker1_canon46_unselected_expiry_exception

-- CIC:47:main@reconciled
open CanonLaw.Stage4.AdministrativeRevocation CanonLaw.Ontology in
theorem worker1_canon47_early_notice_no_effect (c : RevocationCase) (t : Instant) (_notice : c.legitimatelyMadeKnown c.revocation.identity c.original.beneficiary t) (early : t.tick < c.revocation.issuedAt.tick) : Not (RevocationEffectiveByCanon47 c t) := revocation_cannot_take_effect_before_issuance c t early
#print axioms worker1_canon47_early_notice_no_effect
open CanonLaw.Stage4.AdministrativeRevocation in
theorem worker1_canon47_same_identity_no_qualified_revocation (c : RevocationCase) (same : c.revocation.identity = c.original.identity) : Not (QualifiedRevocation c) := fun h => h.2.2.1 same
#print axioms worker1_canon47_same_identity_no_qualified_revocation

-- CIC:48:main@reconciled
open CanonLaw.Stage4.DecreesAndPrecepts in
theorem worker1_canon48_no_executive (c : DecreeCase) (_competent : c.act.issuerCompetent) (noExecutive : Not (c.executiveAuthorityAt c.act.issuer c.act.issuedAt)) : Not (Canon48SingularDecree c) := fun h => noExecutive h.2.2.2.2.2.1
#print axioms worker1_canon48_no_executive
open CanonLaw.Stage4.DecreesAndPrecepts in
theorem worker1_canon48_natural_petition_prerequisite (c : DecreeCase) (presupposed : c.naturallyPresupposesPetition c.act.identity) : Not (Canon48SingularDecree c) := fun h => h.2.2.2.2.2.2 presupposed
#print axioms worker1_canon48_natural_petition_prerequisite

-- CIC:49:main@reconciled
open CanonLaw.Stage4.DecreesAndPrecepts CanonLaw.Ontology in
theorem worker1_canon49_unlisted_enjoined (c : PreceptCase) (p : SubjectId) (notListed : Not (p ∈ c.addressees)) (enjoined : c.directlyEnjoined c.decree.act.identity p c.conduct c.object) : Not (Canon49SingularPrecept c) := fun h => precept_applies_only_to_recorded_addressees c h p notListed enjoined
#print axioms worker1_canon49_unlisted_enjoined
open CanonLaw.Stage4.DecreesAndPrecepts in
theorem worker1_canon49_precept_subtype (c : DecreeCase) (_kind : c.act.kind = .precept) (competent : c.act.issuerCompetent) (executive : c.executiveAuthorityAt c.act.issuer c.act.issuedAt) (notRequired : Not (c.naturallyPresupposesPetition c.act.identity)) : Canon48SingularDecree c := competent_particular_decision_is_canon48_decree c competent executive notRequired
#print axioms worker1_canon49_precept_subtype

-- CIC:50:main@reconciled
open CanonLaw.Stage4.DecreeInvestigation CanonLaw.Ontology in
theorem worker1_canon50_other_authority_seeking (c : InvestigationCase) (other : SubjectId) (item : String) (_distinct : Ne other c.decree.act.issuer) (t : Instant) (_otherSought : c.soughtInformationAt other c.decree.act.identity item t) (needed : c.necessaryInformation item) (notIssuerSought : Not (SoughtBeforeDecree c.decree.act.issuedAt (c.soughtInformationAt c.decree.act.issuer c.decree.act.identity item))) : Not (MeetsCanon50PreparationDuty c) := missed_necessary_information_violates_canon50 c item needed notIssuerSought
#print axioms worker1_canon50_other_authority_seeking

-- CIC:51:main@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_canon51_unwritten_precept (c : DecreeWritingCase) (kind : c.act.kind = .precept) (noWriting : Not c.act.written) : Not (Canon51DutySatisfied c) := unwritten_precept_violates_canon51 c kind noWriting
#print axioms worker1_canon51_unwritten_precept
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_canon51_precept_decision_no_reasons (c : DecreeWritingCase) (kind : c.act.kind = .precept) (decision : c.isDecision c.act.identity) (noReasons : Not (c.reasonsSummarilyExpressed c.act.identity)) : Not (Canon51DutySatisfied c) := fun h => noReasons ((h (Or.inr kind)).2 decision)
#print axioms worker1_canon51_precept_decision_no_reasons

-- CIC:52:main@reconciled
open CanonLaw.Stage4.DecreeScopeAndPriority CanonLaw.Ontology in
theorem worker1_canon52_wrong_person_matter_pair (m : DecreeScopeModel) (matter : String) (p : SubjectId) (place : TerritoryId) (t : Instant) (_decided : m.decides m.decree.act.identity matter) (_addressed : m.addressedTo m.decree.act.identity p) (notGoverned : Not (m.governsMatterForPerson m.decree.act.identity matter p)) : Not (Canon52DefaultObligationAt m matter p place t) := decree_does_not_bind_a_person_on_unassigned_matter m matter p place t notGoverned
#print axioms worker1_canon52_wrong_person_matter_pair

-- CIC:53:main@reconciled
open CanonLaw.Stage4.DecreeScopeAndPriority in
theorem worker1_canon53_equal_category_not_equal_specificity (c : ContraryDecrees) (m : String) (same : c.breadth c.first.identity = c.breadth c.second.identity) (notEqual : Not (c.equallySpecificOn c.first.identity c.second.identity m)) : And (Not (PriorityByCanon53 c m .first)) (Not (PriorityByCanon53 c m .second)) := equal_category_without_equal_specificity_no_temporal_priority c m same notEqual
#print axioms worker1_canon53_equal_category_not_equal_specificity

-- CIC:54:p1@reconciled
open CanonLaw.Stage4.DecreeEffectAndNotice CanonLaw.Ontology in
theorem worker1_canon54p1_unauthorized_execution (c : DecreeNoticeCase) (t : Instant) (entrusted : c.executionEntrusted) (noAuthorized : Not (ExecutedByAuthorizedExecutorAt c t)) : Not (EffectAtByCanon54p1 c t) := executor_notification_alone_does_not_trigger_effect c t entrusted noAuthorized
#print axioms worker1_canon54p1_unauthorized_execution
open CanonLaw.Stage4.DecreeEffectAndNotice CanonLaw.Ontology in
theorem worker1_canon54p1_before_issuance (c : DecreeNoticeCase) (t : Instant) (early : t.tick < c.decree.act.issuedAt.tick) : Not (EffectAtByCanon54p1 c t) := decree_does_not_take_effect_before_issuance c t early
#print axioms worker1_canon54p1_before_issuance

-- CIC:54:p2@reconciled
open CanonLaw.Stage4.DecreeEffectAndNotice CanonLaw.Ontology in
theorem worker1_canon54p2_document_not_enough_without_lawful_notice (c : DecreeNoticeCase) (t : Instant) (noLawful : forall doc, Not (c.notificationAccordingToLaw doc c.addressee t)) : Not (LegitimatelyDocumentedNotice c t) := by
  intro h
  rcases h with ⟨doc, _, _, _, lawful, _⟩
  exact noLawful doc lawful
#print axioms worker1_canon54p2_document_not_enough_without_lawful_notice
open CanonLaw.Stage4.DecreeEffectAndNotice CanonLaw.Ontology in
theorem worker1_canon54p2_notice_before_issuance (c : DecreeNoticeCase) (t : Instant) (early : t.tick < c.decree.act.issuedAt.tick) : Not (LegitimatelyDocumentedNotice c t) := by
  intro h
  rcases h with ⟨_, _, _, _, _, issued⟩
  exact (Nat.not_le_of_gt early) issued
#print axioms worker1_canon54p2_notice_before_issuance

-- CIC:55:main@reconciled
open CanonLaw.Stage4.DecreeNotificationExceptions in
theorem worker1_canon55_grave_reason_not_causal (c : OralNotificationCase) (_grave : c.veryGraveReason) (_cannot : c.writtenTextCannotBeHandedOver) (notCaused : Not c.veryGraveReasonPreventsHandingOver) : Not (DeemedKnownByCanon55 c) := fun h => notCaused h.2.2.1
#print axioms worker1_canon55_grave_reason_not_causal
open CanonLaw.Stage4.DecreeNotificationExceptions in
theorem worker1_canon55_no_written_text (c : OralNotificationCase) (noWritten : Not c.decree.decree.act.written) : Not (DeemedKnownByCanon55 c) := fun h => noWritten h.2.2.2.1
#print axioms worker1_canon55_no_written_text

-- CIC:56:main@reconciled
open CanonLaw.Stage4.DecreeNotificationExceptions CanonLaw.Ontology in
theorem worker1_canon56_other_summons_appointment (c : SummonsNotificationCase) (other : Instant) (_earlierSummons : c.properlySummonedToReceiveOrHear c.decree.decree.act.identity c.decree.addressee c.summonedAt other) (_different : Ne other c.appearanceDue) (noSummons : Not (c.properlySummonedToReceiveOrHear c.decree.decree.act.identity c.decree.addressee c.summonedAt c.appearanceDue)) : Not (DeemedKnownByCanon56 c) := no_proper_summons_does_not_trigger_canon56 c noSummons
#print axioms worker1_canon56_other_summons_appointment
open CanonLaw.Stage4.DecreeNotificationExceptions in
theorem worker1_canon56_just_cause (c : SummonsNotificationCase) (just : c.justCauseForNonappearanceOrRefusal c.decree.decree.act.identity c.decree.addressee c.appearanceDue) : Not (DeemedKnownByCanon56 c) := justified_nonappearance_does_not_trigger_canon56 c just
#print axioms worker1_canon56_just_cause

-- CIC:57:p1@reconciled
open CanonLaw.Stage4.DecreeResponseTime in
theorem worker1_c57p1_incompetent_no_duty (c : ResponseCase) (h : Not c.authorityCompetentForDecree) : Not (DutyToProvideByCanon57p1 c) := by
  intro duty
  cases duty with
  | lawOrdered _ competent _ => exact h competent
  | requested _ competent _ _ _ _ _ => exact h competent
#print axioms worker1_c57p1_incompetent_no_duty
open CanonLaw.Stage4.DecreeResponseTime in
theorem worker1_c57p1_inapplicable_request (c : ResponseCase) (r : ReceivedRequest) (h : Not (c.seeksThisDecree r.identity c.decree.act.identity)) : Not (RequestQualifies c r) := fun qualifies => h qualifies.2.2.1
#print axioms worker1_c57p1_inapplicable_request
open CanonLaw.Stage4.DecreeResponseTime in
theorem worker1_c57p1_default_needs_absence (c : ResponseCase) (r : ReceivedRequest) (a : AlternativeResponsePeriod) (applicable : c.applicableAlternative a) (same : a.request = r.identity) (otherDate : forall a, c.applicableAlternative a -> a.request = r.identity -> Ne a.due (defaultThreeMonthDue c r)) : Not (Canon57Deadline c r (defaultThreeMonthDue c r)) := by
  intro deadline
  generalize hd : defaultThreeMonthDue c r = due at deadline
  cases deadline with
  | default _ absent => exact absent a same applicable
  | alternative a applicable same => exact otherDate a applicable same hd.symm
#print axioms worker1_c57p1_default_needs_absence

-- CIC:57:p2@reconciled
open CanonLaw.Stage4.DecreeResponseTime in
theorem worker1_c57p2_pre_receipt_no_presumption (c : ResponseCase) (r : ReceivedRequest) (t : CanonLaw.Ontology.Instant) (earlier : t.tick < r.receivedAt.tick) : Not (PresumedNegativeForFurtherRecourseByCanon57p2 c r t) := fun h => Nat.not_lt_of_ge h.2.1.1 earlier
#print axioms worker1_c57p2_pre_receipt_no_presumption
open CanonLaw.Stage4.DecreeResponseTime in
theorem worker1_c57p2_answered_no_presumption (c : ResponseCase) (r : ReceivedRequest) (t : CanonLaw.Ontology.Instant) (issued : c.decreeGivenAt c.decree.act.identity t) : Not (PresumedNegativeForFurtherRecourseByCanon57p2 c r t) := by
  intro h
  apply h.2.2
  exact Exists.intro t (And.intro (Nat.le_refl _) issued)
#print axioms worker1_c57p2_answered_no_presumption

-- CIC:57:p3@reconciled
open CanonLaw.Stage4.DecreeResponseTime in
theorem worker1_c57p3_responsible_authority (c : ResponseDamageCase) (r : ReceivedRequest) (t : CanonLaw.Ontology.Instant) (presumed : PresumedNegativeForFurtherRecourseByCanon57p2 c.response r t) : And (c.damage.actor = c.response.authority) (DutyToProvideByCanon57p1 c.response) := And.intro c.sameResponsibleAuthority (presumed_negative_response_does_not_end_issue_duty c.response r t presumed)
#print axioms worker1_c57p3_responsible_authority
open CanonLaw.Stage4.DecreeResponseTime in
theorem worker1_c57p3_cannot_have_other_actor (c : ResponseDamageCase) (different : Ne c.damage.actor c.response.authority) : False := different c.sameResponsibleAuthority
#print axioms worker1_c57p3_cannot_have_other_actor

-- CIC:58:p1@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c58p1_unlinked_revocation (c : DecreeCessationCase) (h : forall revocation : DecreeRevocation, Ne (c.facts.actEvent revocation.act) (some revocation.event)) : Not (CompetentDecreeRevocation c) := by
  intro revoked
  rcases revoked with ⟨r, t, recorded, legitimate, competent, target, linked, actor, occurred, order⟩
  exact h r linked
#print axioms worker1_c58p1_unlinked_revocation
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c58p1_prior_cessation (c : DecreeCessationCase) (earlier : forall time, c.lawCeasedAt c.underlyingLaw time -> time.tick < c.decree.issuedAt.tick) : Not (ExecutedLawCeased c) := by
  intro ended
  rcases ended.2 with ⟨time, ceased, order⟩
  exact Nat.not_lt_of_ge order (earlier time ceased)
#print axioms worker1_c58p1_prior_cessation

-- CIC:58:p2@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c58p2_unrelated_authority (c : PreceptCessationCase) (h : Not (c.authorityEnded c.precept.issuer c.precept.identity c.authorityExpiryEvent)) : Not (CeasedByCanon58p2 c) := by
  intro ceased
  cases ceased with
  | undocumentedExpiry _ ended _ => exact h ended
#print axioms worker1_c58p2_unrelated_authority
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c58p2_prior_expiry (c : PreceptCessationCase) (early : c.expiryTime.tick < c.precept.issuedAt.tick) : Not (CeasedByCanon58p2 c) := by
  intro ceased
  cases ceased with
  | undocumentedExpiry _ _ order => exact Nat.not_lt_of_ge order early
#print axioms worker1_c58p2_prior_expiry

-- CIC:59:p1@reconciled
open CanonLaw.Stage4.RescriptDefinitionAndPresentation in
theorem worker1_c59p1_no_request_no_definition (c : RescriptDefinitionCase) (absent : Not (c.requested c.request c.issuance.act.identity c.requester)) : Not (IsCanon59WrittenRescript c) := by
  intro written
  cases written with
  | atRequest _ _ _ request _ => exact absent request
#print axioms worker1_c59p1_no_request_no_definition
open CanonLaw.Stage4.RescriptDefinitionAndPresentation in
theorem worker1_c59p1_no_executive_power (c : RescriptDefinitionCase) (absent : Not (c.issuance.executivePowerAt c.issuance.act.issuer c.issuance.act.issuedAt)) : Not (IsCanon59WrittenRescript c) := by
  intro h
  cases h with
  | atRequest _ authority _ _ _ =>
    cases authority with
    | executive power _ => exact absent power
#print axioms worker1_c59p1_no_executive_power

-- CIC:59:p2@reconciled
open CanonLaw.Stage4.RescriptDefinitionAndPresentation in
theorem worker1_c59p2_permission_independent_of_oral_favor (c : PrescriptExtensionCase) (kind : c.kind = .permission) (given : c.permissionGranted c.grant) (_notOral : Not (c.oralFavorGranted c.grant)) (prescript : c.isRescriptPrescript c.rescriptPrescript) (noException : Not (c.otherwiseEvident c.rescriptPrescript c.grant)) : RescriptPrescriptExtendsByCanon59p2 c := by
  apply RescriptPrescriptExtendsByCanon59p2.default _ prescript noException
  simpa [QualifiesForPrescriptExtension, kind] using given
#print axioms worker1_c59p2_permission_independent_of_oral_favor
open CanonLaw.Stage4.RescriptDefinitionAndPresentation in
theorem worker1_c59p2_favor_must_be_oral (c : PrescriptExtensionCase) (kind : c.kind = .oralFavor) (absent : Not (c.oralFavorGranted c.grant)) : Not (RescriptPrescriptExtendsByCanon59p2 c) := by
  intro extendsRule
  cases extendsRule with
  | default given _ _ => exact absent (by simpa [QualifiesForPrescriptExtension, kind] using given)
#print axioms worker1_c59p2_favor_must_be_oral

-- CIC:60:main@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c60_unrelated_prohibition (c : RescriptRequestCase) (w : CanonLaw.Ontology.WitnessId) (other : CanonLaw.Ontology.ActId) (_existing : c.prohibitionWitness w) (_different : Ne other c.requestedRescript) (_otherProhibition : c.expresslyProhibits w c.requester other) (noneHere : forall w, c.prohibitionWitness w -> Not (c.expresslyProhibits w c.requester c.requestedRescript)) : MayRequestByCanon60 c := by
  intro blocked
  rcases blocked with ⟨witness, identified, prohibits⟩
  exact noneHere witness identified prohibits
#print axioms worker1_c60_unrelated_prohibition

-- CIC:61:main@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c61_permission_before_application (c : RescriptForOtherCase) (noException : Not (c.exceptionEvident c.requestedRescript)) (_noRequest : Not (c.requestsFor c.request c.requestedRescript c.beneficiary)) (_noActor : Not (c.requesterActor c.request c.requester)) : MayRequestForOtherByCanon61 c := noException
#print axioms worker1_c61_permission_before_application
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c61_no_effect_for_other_beneficiary (c : RescriptForOtherCase) (timing : RescriptTimingCase) (t : CanonLaw.Ontology.Instant) (different : Ne timing.rescript.beneficiary c.beneficiary) : Not (MayTakeEffectForOtherByCanon61 c timing t) := fun h => different h.2.1
#print axioms worker1_c61_no_effect_for_other_beneficiary

-- CIC:62:main@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c62_timestamp_without_executor_action (c : RescriptTimingCase) (p : CanonLaw.Ontology.SubjectId) (t : CanonLaw.Ontology.Instant) (assigned : c.executor = some p) (_timestamp : c.rescript.executedAt = some t) (notByExecutor : Not (c.executionOfRescriptBy c.rescript.identity p t)) : Not (Canon62EffectAt c t) := by
  simp [Canon62EffectAt, assigned, notByExecutor]
#print axioms worker1_c62_timestamp_without_executor_action
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c62_no_executor_letter (c : RescriptTimingCase) (none : c.executor = none) : Canon62EffectAt c c.letterGivenAt := rescript_without_executor_effective_on_delivery c none
#print axioms worker1_c62_no_executor_letter

-- CIC:63:p1@reconciled
open CanonLaw.Stage4.RescriptRequestTruth in
theorem worker1_c63p1_no_required_omission (c : RescriptTruthCase) (noneRequired : forall item, Not (RequiredDisclosure c item)) : Not (InvalidForSubreptionByCanon63p1 c) := by
  intro invalid
  cases invalid with
  | omittedRequired item required _ _ => exact noneRequired item required
#print axioms worker1_c63p1_no_required_omission
open CanonLaw.Stage4.RescriptRequestTruth in
theorem worker1_c63p1_motu_proprio (c : RescriptTruthCase) (favor : c.favorGrantedMotuProprio c.timing.rescript.identity) : Not (InvalidForSubreptionByCanon63p1 c) := motu_proprio_favor_blocks_this_subreption_route c favor
#print axioms worker1_c63p1_motu_proprio

-- CIC:63:p2@reconciled
open CanonLaw.Stage4.RescriptRequestTruth in
theorem worker1_c63p2_actual_true_reason_blocks (c : RescriptTruthCase) (t : CanonLaw.Ontology.Instant) (reason : String) (actual : c.reasonProposedInRequest c.request reason) (trueAt : c.motivatingReasonTrueAt reason t) (relevant : MotivatingReasonTimeByCanon63p3 c t) : Not (InvalidForObreptionByCanon63p2 c) := one_true_motivating_reason_blocks_obreption_route c t reason ((c.proposalCoherent reason).2 actual) trueAt relevant
#print axioms worker1_c63p2_actual_true_reason_blocks

-- CIC:63:p3@reconciled
open CanonLaw.Stage4.RescriptRequestTruth in
theorem worker1_c63p3_no_executor_action_no_time (c : RescriptTruthCase) (person : CanonLaw.Ontology.SubjectId) (t : CanonLaw.Ontology.Instant) (assigned : c.timing.executor = some person) (_timestamp : c.timing.rescript.executedAt = some t) (noAction : Not (c.timing.executionOfRescriptBy c.timing.rescript.identity person t)) : Not (MotivatingReasonTimeByCanon63p3 c t) := by
  intro relevant
  cases relevant with
  | noExecutor none => rw [assigned] at none; cases none
  | executor p t selected _ executed =>
    have same := Option.some.inj (assigned.symm.trans selected)
    subst p
    exact noAction executed
#print axioms worker1_c63p3_no_executor_action_no_time

-- CIC:64:main@reconciled
open CanonLaw.Stage4.RescriptDenialHistory in
theorem worker1_c64_actual_denial_same_beneficiary (c : FavorDenialHistory) : c.deniesFavor c.denialEvent c.denier c.beneficiary c.favor := c.actualDenial
#print axioms worker1_c64_actual_denial_same_beneficiary
open CanonLaw.Stage4.RescriptDenialHistory in
theorem worker1_c64_not_covered_non_curia_incompetent (c : CurialDenialCase) (notCuria : Not (c.isRomanCuriaDicastery c.grantInstitution)) (incompetent : Not (c.competentForGrant c.grantInstitution c.history.grant.identity)) : Not (CoveredOtherGrantor c) := by
  intro h
  cases h.2 with
  | inl curia => exact notCuria curia
  | inr lower => exact incompetent lower.2
#print axioms worker1_c64_not_covered_non_curia_incompetent

-- CIC:65:p1@reconciled
open CanonLaw.Stage4.RescriptDenialHistory in
theorem worker1_c65p1_prospective_petition (c : LocalPetitionCase) (own : c.ownOrdinaryOf c.denial.beneficiary c.denial.denier) (other : c.otherOrdinary c.otherGrantor) (different : Ne c.denial.denier c.otherGrantor) (mention : c.mentionsDenial c.petition c.denial.denialEvent) : Canon65p1PetitionAllowed c := And.intro own (And.intro other (And.intro different mention))
#print axioms worker1_c65p1_prospective_petition
open CanonLaw.Stage4.RescriptDenialHistory in
theorem worker1_c65p1_reason_source_specific (c : LocalDenialCase) (absent : Not (c.obtainedDenialReasonsBeforeGrant c.history.grant.issuer c.history.denier c.history.denialEvent c.history.grant.identity)) : Not (Canon65p1GrantPrerequisites c) := disclosed_denial_without_reasons_does_not_permit_grant c absent
#print axioms worker1_c65p1_reason_source_specific

-- CIC:65:p2@reconciled
open CanonLaw.Stage4.RescriptDenialHistory in
theorem worker1_c65p2_no_common_bishop (c : LocalDenialCase) (separate : forall bishop, c.bishopOfAt c.history.denier bishop c.history.deniedAt -> Not (c.bishopOfAt c.history.grant.issuer bishop c.history.grant.issuedAt)) : Not (InvalidByCanon65p2 c) := by
  intro invalid
  cases invalid with
  | otherVicar _ _ _ common =>
    rcases common with ⟨b, first, second⟩
    exact separate b first second
#print axioms worker1_c65p2_no_common_bishop

-- CIC:65:p3@reconciled
open CanonLaw.Stage4.RescriptDenialHistory in
theorem worker1_c65p3_late_disclosure_before_grant (c : LocalDenialCase) (vicar : VicarRole c.denierRole) (bishop : c.grantorRole = .diocesanBishop) (_notPetition : Not (c.mentionsDenial c.petition c.history.denialEvent)) (disclosed : c.denialMentionedBeforeGrant c.history.grant.identity c.history.denialEvent) : Not (InvalidByCanon65p3 c) := by
  intro invalid
  cases invalid with
  | vicarToBishopUndisclosed _ _ _ absent => exact absent disclosed
  | bishopToVicarWithoutConsent denierBishop _ _ => rw [denierBishop] at vicar; exact vicar
#print axioms worker1_c65p3_late_disclosure_before_grant

-- CIC:66:main@reconciled
open CanonLaw.Stage4.RescriptDefinitionAndPresentation in
theorem worker1_c66_issuer_doubt_blocks_protection (c : HarmlessRescriptErrorCase) (doubt : Not (c.ordinaryNoDoubtAboutPerson c.ordinary c.rescript.identity c.rescript.issuer)) : Not (ProtectedFromListedErrorsByCanon66 c) := by
  intro established
  cases established with
  | noDoubt _ _ issuerClear _ => exact doubt issuerClear
#print axioms worker1_c66_issuer_doubt_blocks_protection
open CanonLaw.Stage4.RescriptDefinitionAndPresentation in
theorem worker1_c66_incompetent_judgment (c : HarmlessRescriptErrorCase) (incompetent : Not (c.competentOrdinary c.ordinary c.rescript.identity)) : Not (ProtectedFromListedErrorsByCanon66 c) := by
  intro established
  cases established with
  | noDoubt competent _ _ _ => exact incompetent competent
#print axioms worker1_c66_incompetent_judgment

-- CIC:67:p1@reconciled
open CanonLaw.Stage4.RescriptPriorityAndRecourse in
theorem worker1_c67p1_particular_with_same_time (c : ContraryRescripts) (_sameTime : c.earlier.issuedAt.tick = c.later.issuedAt.tick) (particular : c.breadth c.later.identity = .particular) (general : c.breadth c.earlier.identity = .general) (expressed : c.particularlyExpresses c.later.identity c.matter) (contrary : c.contraryOn c.later.identity c.earlier.identity c.matter) : PriorityByCanon67 c .later := particularly_expressed_later_rescript_precedes_general_earlier c particular general expressed contrary
#print axioms worker1_c67p1_particular_with_same_time

-- CIC:67:p2@reconciled
open CanonLaw.Stage4.RescriptPriorityAndRecourse in
theorem worker1_c67p2_unequal_specificity (c : ContraryRescripts) (equalTags : c.breadth c.earlier.identity = c.breadth c.later.identity) (specificity : Not (c.equalSpecificityOn c.earlier.identity c.later.identity c.matter)) : Not (PriorityByCanon67 c .earlier) := by
  intro p
  cases p with
  | earlierParticular specific general _ _ => rw [specific, general] at equalTags; cases equalTags
  | equalBreadthEarlier _ _ equalSpecificity _ _ _ => exact specificity equalSpecificity
#print axioms worker1_c67p2_unequal_specificity
open CanonLaw.Stage4.RescriptPriorityAndRecourse in
theorem worker1_c67p2_obtainer_use_blocks_nonuse (c : ContraryRescripts) (t : CanonLaw.Ontology.Instant) (after : c.earlier.issuedAt.tick <= t.tick) (before : t.tick <= c.later.issuedAt.tick) (used : c.usedAt c.earlier.identity c.earlierObtainer t) : Not (CulpableEarlierNonuse c) := by
  intro culpable
  exact culpable.1 (Exists.intro t (And.intro after (And.intro before used)))
#print axioms worker1_c67p2_obtainer_use_blocks_nonuse

-- CIC:67:p3@reconciled
open CanonLaw.Stage4.RescriptPriorityAndRecourse in
theorem worker1_c67p3_wrong_recipient (c : RescriptValidityDoubt) (recipient : CanonLaw.Ontology.SubjectId) (other : Ne recipient c.rescript.issuer) : Not (RecourseToIssuerByCanon67p3 c recipient) := by
  intro route
  cases route with
  | doubt _ => exact other rfl
#print axioms worker1_c67p3_wrong_recipient
open CanonLaw.Stage4.RescriptPriorityAndRecourse in
theorem worker1_c67p3_source_doubt_route (c : RescriptValidityDoubt) (doubt : c.doubtAboutValidity c.rescript.identity) : RecourseToIssuerByCanon67p3 c c.rescript.issuer := validity_doubt_directs_recourse_to_actual_issuer c doubt
#print axioms worker1_c67p3_source_doubt_route
