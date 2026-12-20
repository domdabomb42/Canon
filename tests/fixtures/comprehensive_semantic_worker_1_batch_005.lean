import CanonLaw.Stage4.CollegialAndJuridicActs
import CanonLaw.Stage4.CollegialVoting
import CanonLaw.Stage4.ConcurrentExecutiveAuthority
import CanonLaw.Stage4.DelegatedPowerCessation
import CanonLaw.Stage4.ExecutivePowerInterpretation
import CanonLaw.Stage4.ExecutivePrescriptObservance
import CanonLaw.Stage4.ExecutiveSubdelegation
import CanonLaw.Stage4.ExecutiveTerritorialScope
import CanonLaw.Stage4.Governance
import CanonLaw.Stage4.GovernancePowerRules
import CanonLaw.Stage4.GovernanceSubjects
import CanonLaw.Stage4.JuridicContinuance
import CanonLaw.Stage4.JuridicDivision
import CanonLaw.Stage4.JuridicPatrimony
import CanonLaw.Stage4.OrdinaryRoles
import CanonLaw.Stage4.RequiredConsultation

-- CIC:119:maini3@reconciled
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c119n3_unanimity_duty_survives_dissent (c : IndividuallyAffectedAct) p (duty : UnanimityDutyByCanon119n3 c) (member : c.member p) (dissents : Not (c.approves p c.act)) : And (UnanimityDutyByCanon119n3 c) (Not (Canon119IndividualApproval c)) := ⟨duty, canon119_one_dissenter_blocks_default c duty p member dissents⟩
#print axioms worker1_c119n3_unanimity_duty_survives_dissent
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c119n3_known_override_no_default (c : IndividuallyAffectedAct) w (applies : IndividualApprovalOverride c w) : Not (UnanimityDutyByCanon119n3 c) := fun h => h.2.2 ⟨w,applies⟩
#print axioms worker1_c119n3_known_override_no_default
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c119n3_empty_scope_blocked (c : IndividuallyAffectedAct) (none : forall p, Not (c.member p)) : Not (UnanimityDutyByCanon119n3 c) := by
  intro duty
  rcases duty.1.2.2.1 with ⟨p,member⟩
  exact none p member
#print axioms worker1_c119n3_empty_scope_blocked

-- CIC:120:p1@reconciled
open CanonLaw.Stage4.JuridicContinuance in
theorem worker1_c120p1_no_prior_suppression (c : ContinuanceCase) (future : forall a t, c.legitimatelySuppressed a c.entity.identity t -> c.assessment.tick < t.tick) : Not (SuppressionByCanon120p1 c) := by
  rintro ⟨a,t,_,prior,legitimate,_⟩
  have late := future a t legitimate
  omega
#print axioms worker1_c120p1_no_prior_suppression
open CanonLaw.Stage4.JuridicContinuance in
theorem worker1_c120p1_historical_interval_bounds (c : ContinuanceCase) (elapsed : CenturyWithoutAction c) : Exists fun (start : CanonLaw.Ontology.Instant) => Exists fun (finish : CanonLaw.Ontology.Instant) => And (c.constitutedAt.tick <= start.tick) (And (start.tick <= finish.tick) (finish.tick <= c.assessment.tick)) := by
  rcases elapsed with ⟨start,finish,formed,ordered,prior,_,_⟩
  exact ⟨start,finish,formed,ordered,prior⟩
#print axioms worker1_c120p1_historical_interval_bounds
open CanonLaw.Stage4.JuridicContinuance in
theorem worker1_c120p1_incomplete_survey_no_continuance (c : ContinuanceCase) (unknown : Not c.extinctionSurveyComplete) : Not (ContinuesByCanon120p1 c) := fun h => unknown h.1
#print axioms worker1_c120p1_incomplete_survey_no_continuance

-- CIC:120:p2@reconciled
open CanonLaw.Stage4.JuridicContinuance in
theorem worker1_c120p2_another_survivor_blocks_exception (c : SurvivingMemberCase) right p (member : c.aggregate.entity.members p) (alive : c.aliveAt p c.assessment) (different : Ne p c.survivor) : Not (MayExerciseAggregateRightByCanon120p2 c right) := by
  intro h
  cases h with
  | survivor sole _ _ _ => exact different (sole.2 p member alive)
#print axioms worker1_c120p2_another_survivor_blocks_exception
open CanonLaw.Stage4.JuridicContinuance in
theorem worker1_c120p2_extinction_blocks_right (c : SurvivingMemberCase) right (extinct : ExtinctByCanon120p1 c.continuance) : Not (MayExerciseAggregateRightByCanon120p2 c right) := by
  intro h
  cases h with
  | survivor _ continued _ _ => exact continued.2 extinct
#print axioms worker1_c120p2_extinction_blocks_right

-- CIC:121:main@reconciled
open CanonLaw.Stage4.JuridicPatrimony in
theorem worker1_c121_new_identity (c : MergerCase) p (listed : p ∈ c.predecessors) : Ne p.identity c.newEntity.identity := c.newDistinct p listed
#print axioms worker1_c121_new_identity
open CanonLaw.Stage4.JuridicPatrimony in
theorem worker1_c121_specific_acquired_right_preservation (c : MergerCase) (p : CanonLaw.Stage4.JuridicPersons.Entity) item holder (listed : p ∈ c.predecessors) (owned : c.patrimony.belongsTo item p.identity c.before) (acquired : c.patrimony.acquiredRightOf item holder) (ignored : Not (c.patrimony.respectsAcquiredRightOf item holder (.juridic c.newEntity.identity) c.after)) : Not (LawfulMergerAllocationByCanon121 c) := by
  intro lawful
  exact ignored ((lawful.2.2 p listed item owned).2.2 holder acquired)
#print axioms worker1_c121_specific_acquired_right_preservation

-- CIC:122:main@reconciled
open CanonLaw.Stage4.JuridicDivision in
theorem worker1_c122_header_duty_without_execution (c : DivisionCase) (none : forall actor, Not (c.executedBy actor c.divisionEvent)) : And (DivisionDutyByCanon122 c) (Not (AuthorizedDivisionExecutionByCanon122 c)) := by
  refine ⟨c.authorized,?_⟩
  rintro ⟨actor,exec,_⟩
  exact none actor exec
#print axioms worker1_c122_header_duty_without_execution
open CanonLaw.Stage4.JuridicDivision in
theorem worker1_c122_header_no_third_party (c : DivisionCase) p (listed : p ∈ c.beneficiaries) : Or (p = c.source.identity) (p = c.separatedRecipient) := c.onlyAffectedEntities p listed
#print axioms worker1_c122_header_no_third_party

-- CIC:122:maini1@reconciled
open CanonLaw.Stage4.JuridicDivision in
theorem worker1_c122n1_known_item_actual_allocation (c : DivisionCase) item p (common : c.commonDivisibleAt item c.divisionEvent) (beneficiary : p ∈ c.beneficiaries) (missing : Not (c.allocationOccurred item p c.divisionEvent (c.allocatedAmount item p))) : Not (DivisibleAllocationByCanon122n1 c) := by
  intro lawful
  have recorded := (c.divisibleRosterCoherent item).mpr common
  exact missing ((lawful.2 item recorded).2.2.2 p beneficiary).1
#print axioms worker1_c122n1_known_item_actual_allocation
open CanonLaw.Stage4.JuridicDivision in
theorem worker1_c122n1_unknown_roster_blocks_compliance (c : DivisionCase) (notSurveyed : Not c.commonDivisibleSurveyComplete) : Not (DivisibleAllocationByCanon122n1 c) := fun h => notSurveyed h.1
#print axioms worker1_c122n1_unknown_roster_blocks_compliance

-- CIC:122:maini2@reconciled
open CanonLaw.Stage4.JuridicDivision in
theorem worker1_c122n2_missing_usufruct_blocks (c : DivisionCase) item p (common : c.commonIndivisibleAt item c.divisionEvent) (beneficiary : p ∈ c.beneficiaries) (absent : Not (c.usufructRight item p c.divisionEvent)) : Not (IndivisibleAllocationByCanon122n2 c) := by
  intro lawful
  have listed := (c.indivisibleRosterCoherent item).mpr common
  exact absent ((lawful.2 item listed).2.2 p beneficiary).2.1
#print axioms worker1_c122n2_missing_usufruct_blocks
open CanonLaw.Stage4.JuridicDivision in
theorem worker1_c122n2_actual_burden_required (c : DivisionCase) item p burden (common : item ∈ c.commonIndivisible) (beneficiary : p ∈ c.beneficiaries) (proper : c.burdenProperTo burden item) (missing : Not (c.properObligation burden p c.divisionEvent)) : Not (IndivisibleAllocationByCanon122n2 c) := by
  intro lawful
  exact missing (((lawful.2 item common).2.2 p beneficiary).2.2.2 burden proper).1
#print axioms worker1_c122n2_actual_burden_required

-- CIC:123:main@reconciled
open CanonLaw.Stage4.JuridicPatrimony in
theorem worker1_c123_known_rule_blocks_silence (c : ExtinctionAllocationCase) item w (rule : PublicDestinationRule c item w) : Not (Not (Exists fun witness => PublicDestinationRule c item witness)) := explicit_law_displaces_fallback_to_superior c item w rule
#print axioms worker1_c123_known_rule_blocks_silence
open CanonLaw.Stage4.JuridicPatrimony in
theorem worker1_c123_private_statute_to_subject (c : ExtinctionAllocationCase) item w p (extinct : ExtinctionEstablished c) (owned : c.patrimony.belongsTo item c.entity.identity c.before) (privateStatus : c.entity.publicity = .privateEntity) (covered : PrivateItemCoveredByCanon123 c item) (survey : c.destinationSurveyComplete item) (rule : PrivateDestinationRule c item w) (named : c.designatesSuccessor w item p) (resolved : c.destinationResolved item p) : PrivateSuccessorByCanon123 c item p := .statute w p extinct owned privateStatus covered survey rule named resolved
#print axioms worker1_c123_private_statute_to_subject
open CanonLaw.Stage4.JuridicPatrimony in
theorem worker1_c123_missing_execution_blocks_compliance (c : ExtinctionAllocationCase) item p (owned : c.patrimony.belongsTo item c.entity.identity c.before) (publicStatus : c.entity.publicity = .publicEntity) (successor : PublicSuccessorByCanon123 c item p) (notAllocated : forall time, Not (c.allocationOccurred item p time)) : Not (LawfulExtinctionAllocationByCanon123 c) := by
  intro lawful
  rcases ((lawful.2.2.2 item owned (Or.inl publicStatus)).2 p (Or.inl successor)) with ⟨time,_,_,allocated,_⟩
  exact notAllocated time allocated
#print axioms worker1_c123_missing_execution_blocks_compliance

-- CIC:124:p1@reconciled
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c124p1_missing_identified_requirement (c : ActCase) w requirement (applies : c.applicableValiditySource w c.act.id c.event.occurredAt) (imposed : c.imposedForValidity w c.act.id requirement) (missing : Not (c.requirementPresent c.act.id requirement)) : InvalidByCanon124 c := canon124_missing_required_form_invalid c (fun present => missing (present w requirement applies imposed))
#print axioms worker1_c124p1_missing_identified_requirement
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c124p1_unreviewed_not_ground (c : ActCase) (unknown : Not c.validityRequirementSurveyComplete) : Not (validityGround c) := fun h => unknown h.2.2.2.2
#print axioms worker1_c124p1_unreviewed_not_ground
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c124p1_all_necessary_exclude_local_defect (c : ActCase) (grounds : validityGround c) : Not (InvalidByCanon124 c) := canon124_grounds_exclude_local_invalidity c grounds
#print axioms worker1_c124p1_all_necessary_exclude_local_defect

-- CIC:124:p2@reconciled
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c124p2_rebuttal_defeats_operative (c : ActCase) (regular : externalRegularity c) (rebutted : c.presumptionRebutted c.act.id) : And (PresumedValidByCanon124 c) (Not (UnrebuttedPresumptionByCanon124 c)) := ⟨canon124_external_correctness_presumes_validity c regular, fun h => h.2 rebutted⟩
#print axioms worker1_c124p2_rebuttal_defeats_operative
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c124p2_complete_external_scope (c : ActCase) (unknown : Not c.externalElementsSurveyComplete) : Not (externalRegularity c) := fun h => unknown h.1
#print axioms worker1_c124p2_complete_external_scope
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c124p2_initial_presumption_not_validity (c : ActCase) (regular : externalRegularity c) (unqualified : Not c.qualified) : And (PresumedValidByCanon124 c) (InvalidByCanon124 c) := canon124_presumption_can_coexist_with_local_invalidity c regular unqualified
#print axioms worker1_c124p2_initial_presumption_not_validity

-- CIC:125:p1@reconciled
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c125p1_same_force_positive (c : ForcedActCase) (external : c.forceInflictedExternally c.forceEvent.id c.person) (irresistible : c.unableToResistForce c.person c.forceEvent.id) (caused : c.causedActByForce c.forceEvent.id c.person c.actCase.act.id) : And (DeemedNeverPlacedByCanon125 c) (c.actCase.model.facts.eventOccurred c.actCase.event.id c.actCase.event.occurredAt) := by
  have deemed := externally_forced_irresistible_act_deemed_never_placed c external irresistible caused
  exact ⟨deemed, legal_deeming_preserves_objective_event_record c deemed⟩
#print axioms worker1_c125p1_same_force_positive
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c125p1_resistible_force_block (c : ForcedActCase) (resistible : Not (c.unableToResistForce c.person c.forceEvent.id)) : Not (DeemedNeverPlacedByCanon125 c) := resistance_blocks_this_canon125_route c resistible
#print axioms worker1_c125p1_resistible_force_block
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c125p1_other_person_force_not_enough (c : ForcedActCase) (_external : c.externalForce) (_irresistible : c.couldNotResist) (notCaused : Not (c.causedActByForce c.forceEvent.id c.person c.actCase.act.id)) : Not (DeemedNeverPlacedByCanon125 c) := unrelated_force_does_not_trigger_canon125 c notCaused
#print axioms worker1_c125p1_other_person_force_not_enough

-- CIC:125:p2@reconciled
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c125p2_deceit_positive (c : FearFraudCase) (ground : DeceitCausesAct c) (survey : c.otherLawSurveyComplete) (none : Not (OtherLaw125Invalidates c)) : EligibleForJudicialRescissionByCanon125 c := fraud_with_no_other_law_valid_as_to_125 c ground survey none
#print axioms worker1_c125p2_deceit_positive
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c125p2_actual_unselected_law_blocks (c : FearFraudCase) (w : CanonLaw.Ontology.WitnessId) (_none : c.otherLaw = none) (applicable : c.otherLawApplies w c.actCase.act.id c.actCase.event.occurredAt) (invalidates : c.otherLawInvalidates w c.actCase.act.id) : Not (ValidAsToCanon125FearFraud c) := fun valid => valid.2.2 ⟨w,applicable,invalidates⟩
#print axioms worker1_c125p2_actual_unselected_law_blocks
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c125p2_eligibility_without_sentence (c : FearFraudCase) (eligible : EligibleForJudicialRescissionByCanon125 c) (none : ∀ sentence, Not (c.sentenceEstablished sentence)) : And (EligibleForJudicialRescissionByCanon125 c) (Not (RescindedByCanon125 c)) := ⟨eligible,no_judicial_sentence_no_canon125_rescission c none⟩
#print axioms worker1_c125p2_eligibility_without_sentence
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c125p2_grave_fear_causation (c : FearFraudCase) (none : ∀ event, Not (c.fearCausesAct event c.person c.actCase.act.id)) : Not (GraveUnjustFearCausesAct c) := by
  rintro ⟨event,_,_,_,_,_,caused⟩
  exact none event caused
#print axioms worker1_c125p2_grave_fear_causation
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c125p2_actual_sentence_standing (c : FearFraudCase) (sentence : RescissionSentence) (valid : ValidAsToCanon125FearFraud c) (actual : JudicialRescissionSentenceByCanon125 c sentence) : And (ValidAsToCanon125FearFraud c) (RescindedByCanon125 c) := c125_rescission_does_not_erase_initial_validity_route c valid sentence actual
#print axioms worker1_c125p2_actual_sentence_standing

-- CIC:126:main@reconciled
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c126_same_cause_positive (c : ErrorActCase) cause (causal : c.errorCausedAct cause c.person c.actCase.act.id) (necessary : c.sineQuaNonCondition cause c.actCase.act.id) : InvalidByCanon126 c := substantial_error_invalidates_under_canon126 c cause (Or.inr causal) (Or.inr necessary)
#print axioms worker1_c126_same_cause_positive
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c126_uncausal_substance_no_invalidity (c : ErrorActCase) (notCausalWhenSubstantial : ∀ cause, SubstantialCauseByCanon126 c cause → Not (CausedByErrorOrIgnorance c cause)) : Not (InvalidByCanon126 c) := by
  rintro ⟨cause,causal,substantial⟩
  exact notCausalWhenSubstantial cause substantial causal
#print axioms worker1_c126_uncausal_substance_no_invalidity
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c126_unselected_other_law (c : ErrorActCase) witness (_none : c.otherLaw = none) (applies : c.otherLawApplies witness c.actCase.act.id c.actCase.event.occurredAt) (invalidates : c.otherLawInvalidates witness c.actCase.act.id) : Not (ValidAsToCanon126 c) := identified_other_law_blocks_canon126_default c witness applies invalidates
#print axioms worker1_c126_unselected_other_law
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c126_nonessential_error_rescission_possible (c : ErrorActCase) (arose : HasErrorOrIgnorance c) (survey : c.causeSurveyComplete) (nonessential : ∀ cause, CausedByErrorOrIgnorance c cause → Not (SubstantialCauseByCanon126 c cause)) (lawSurvey : c.otherLawSurveyComplete) (noOther : Not (OtherLaw126Invalidates c)) witness (_none : c.rescissionLaw = none) (applies : c.rescissionLawApplies witness c.actCase.act.id) (permission : c.rescissionPermitted witness c.actCase.act.id) : And (ValidAsToCanon126 c) (RescissoryActionPossibleBy126 c) := rescissory_action_can_coexist_with_default_validity c (nonessential_error_valid_as_to_canon126 c arose survey nonessential lawSurvey noOther) witness applies permission
#print axioms worker1_c126_nonessential_error_rescission_possible

-- CIC:127:p1@reconciled
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p1_consent_preexisting_duty (r : GroupConsultRequirement) (consent : r.kind = .consent) : MustConvokeAccordingCanon166For127 r := Or.inl consent
#print axioms worker1_c127p1_consent_preexisting_duty
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p1_half_blocks_consent (c : GroupConsultCase) (kind : c.kind = .consent) (half : 2*c.consented.length = c.present.length) : Not (GroupValidityConditionByCanon127p1 c) := half_of_attendees_cannot_supply_group_consent c kind half
#print axioms worker1_c127p1_half_blocks_consent
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p1_all_actual_members_asked (c : GroupConsultCase) (kind : c.kind = .counsel) (valid : GroupValidityConditionByCanon127p1 c) p (belongs : c.belongsToGroup c.requirement.group p) : c.askedCounsel c.act.id p c.occurrence.occurredAt := group_counsel_requires_every_member_be_asked c kind valid p ((c.allMembers p).mpr belongs)
#print axioms worker1_c127p1_all_actual_members_asked
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p1_alternative_requires_counsel (c : GroupConsultCase) (consent : c.kind = .consent) : Not (AlternateCounselConvocation c) := by
  rintro ⟨law,applies,_,_⟩
  have kind := applies.1
  change c.requirement.kind = .consent at consent
  rw [consent] at kind
  cases kind
#print axioms worker1_c127p1_alternative_requires_counsel
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p1_alternate_without_actual_convocation (c : GroupConsultCase) (_none : c.convocation = none) law (applies : AlternateCounselLawApplies c.requirement law) (resolved : c.alternatePrecedenceResolved law c.act.id c.requirement.group) (observed : c.alternateProcedureObserved law c.act.id c.requirement.group) : ConvocationCompliesByCanon127p1 c := Or.inr ⟨law,applies,resolved,observed⟩
#print axioms worker1_c127p1_alternate_without_actual_convocation

-- CIC:127:p2@reconciled
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p2_planned_requirement (r : IndividualConsultRequirement) p (required : r.requiredByLaw r.law r.superior r.act p r.kind) : IndividualConsultationRequiredByCanon127p2 r p := (r.requiredPersons p).mpr required
#print axioms worker1_c127p2_planned_requirement
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p2_unrequired_person (r : IndividualConsultRequirement) p (excluded : Not (r.requiredByLaw r.law r.superior r.act p r.kind)) : Not (IndividualConsultationRequiredByCanon127p2 r p) := fun req => excluded ((r.requiredPersons p).mp req)
#print axioms worker1_c127p2_unrequired_person
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p2_nonempty (r : IndividualConsultRequirement) : ∃ p, IndividualConsultationRequiredByCanon127p2 r p := r.nonemptyPersons
#print axioms worker1_c127p2_nonempty

-- CIC:127:p2i1@reconciled
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p2i1_dissenter_invalidates (c : IndividualConsultCase) (kind : c.kind = .consent) p (member : p ∈ c.persons) (_asked : c.soughtConsent c.act.id p) (_consented : c.consented c.act.id p) (opposes : c.opposesAct c.act.id p) : InvalidByCanon127p2i1 c := contrary_individual_opinion_invalidates_canon127_route c kind p member opposes
#print axioms worker1_c127p2i1_dissenter_invalidates
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p2i1_no_prior_request (c : IndividualConsultCase) (kind : c.kind = .consent) p (member : p ∈ c.persons) (missing : Not (c.soughtConsentBefore c.act.id p c.occurrence.occurredAt)) : InvalidByCanon127p2i1 c := missing_individual_request_invalidates_canon127 c kind p member missing
#print axioms worker1_c127p2i1_no_prior_request
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p2i1_complete_consent_condition (c : IndividualConsultCase) (kind : c.kind = .consent) (all : ∀ p, p ∈ c.persons → And (c.soughtConsent c.act.id p) (And (c.consented c.act.id p) (Not (c.opposesAct c.act.id p)))) : IndividualValidityConditionByCanon127p2 c := all_required_consents_supply_canon127_individual_condition c kind all
#print axioms worker1_c127p2i1_complete_consent_condition
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p2i1_no_counsel_invalidity (c : IndividualConsultCase) (kind : c.kind = .counsel) : Not (InvalidByCanon127p2i1 c) := by
  intro invalid
  have consent := invalid.1
  rw [kind] at consent
  cases consent
#print axioms worker1_c127p2i1_no_counsel_invalidity

-- CIC:127:p2i2@reconciled
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p2i2_prior_hearing_missing (c : IndividualConsultCase) (kind : c.kind = .counsel) p (member : p ∈ c.persons) (missing : Not (c.heardCounselBefore c.act.id p c.occurrence.occurredAt)) : InvalidByCanon127p2i2 c := failure_to_hear_individual_invalid_by_canon127 c kind p member missing
#print axioms worker1_c127p2i2_prior_hearing_missing
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p2i2_counsel_validity_separate_from_reason (c : IndividualConsultCase) (kind : c.kind = .counsel) (heard : ∀ p, p ∈ c.persons → c.heardCounsel c.act.id p) p (member : p ∈ c.persons) (opposes : c.opposesAct c.act.id p) (noReason : Not (PrevailingReasonForDeparture c p)) : And (IndividualValidityConditionByCanon127p2 c) (Not (CounselRespectedByCanon127p2i2 c)) := ⟨hearing_each_required_counsellor_supplies_canon127_condition c kind heard,fun respected => noReason (respected kind p member opposes)⟩
#print axioms worker1_c127p2i2_counsel_validity_separate_from_reason
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p2i2_unanimous_counsel_departure (c : IndividualConsultCase) (kind : c.kind = .counsel) (unanimous : ∀ p, p ∈ c.persons → c.opposesAct c.act.id p) (respected : CounselRespectedByCanon127p2i2 c) p (member : p ∈ c.persons) : PrevailingReasonForDeparture c p := unanimous_opposition_needs_overriding_reason_to_respect_counsel c kind unanimous respected p member
#print axioms worker1_c127p2i2_unanimous_counsel_departure

-- CIC:127:p3@reconciled
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p3_duty_independent_response (c : ConsultationDutyCase) p (required : IndividualConsultationRequiredByCanon127p2 c.consultation p) (unsincere : Not (c.sincereOpinion p c.consultation.act)) : And (IndividualOpinionDutyByCanon127p3 c p) (Not (IndividualDutySatisfiedByCanon127p3 c p)) := ⟨required,fun fulfilled => unsincere fulfilled.2.1⟩
#print axioms worker1_c127p3_duty_independent_response
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p3_grave_and_ordinary (c : ConsultationDutyCase) p (duty : IndividualOpinionDutyByCanon127p3 c p) (ordinary : Not (c.gravityRequiresSecrecy c.consultation.act)) : And (IndividualOpinionDutyByCanon127p3 c p) (Not (IndividualSecrecyDutyByCanon127p3 c p)) := ⟨duty,fun secrecy => ordinary secrecy.2⟩
#print axioms worker1_c127p3_grave_and_ordinary
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p3_group_counsel_positive (c : GroupConsultationDutyCase) p (member : p ∈ c.consultation.members) (kind : c.consultation.kind = .counsel) (grave : c.gravityRequiresSecrecy c.consultation.act) : And (GroupSecrecyDutyByCanon127p3 c p) (MayInsistGroupByCanon127p3 c c.consultation.superior p) := by
  have duty : GroupOpinionDutyByCanon127p3 c p := ⟨member,Or.inl kind⟩
  exact ⟨⟨duty,grave⟩,rfl,duty⟩
#print axioms worker1_c127p3_group_counsel_positive
open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p3_other_subject_cannot_insist (c : GroupConsultationDutyCase) s p (unrelated : s ≠ c.consultation.superior) : Not (MayInsistGroupByCanon127p3 c s p) := fun permission => unrelated permission.1
#print axioms worker1_c127p3_other_subject_cannot_insist

-- CIC:128:main@reconciled
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c128_juridic_unlawful_under_first_reading (c : DamageCase) (kind : c.kind = .juridic) (unlawful : c.illegitimate) (reading : c.reading = .unlawfulActSufficient) (damage : c.damageCausedBy c.act.id c.actor c.victim c.damage) : ReparationDutyByCanon128 c := juridic_damage_requires_reparation_without_fault_premise c kind unlawful reading damage
#print axioms worker1_c128_juridic_unlawful_under_first_reading
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c128_fault_required_branch_no_fault (c : DamageCase) (reading : c.reading = .faultRequired) (noDolus : Not c.fraud) (noCulpa : Not c.negligence) : Not (ReparationDutyByCanon128 c) := by
  intro duty
  cases duty with
  | juridic _ _ condition _ =>
    rcases condition with broad | dolus | culpa
    · rw [reading] at broad
      cases broad
    · exact noDolus dolus
    · exact noCulpa culpa
  | otherFraud _ _ dolus _ => exact noDolus dolus
  | otherNegligence _ _ culpa _ => exact noCulpa culpa
#print axioms worker1_c128_fault_required_branch_no_fault
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c128_other_act_no_fault_either_reading (c : DamageCase) (kind : c.kind = .other) (noDolus : Not c.fraud) (noCulpa : Not c.negligence) : Not (ReparationDutyByCanon128 c) := other_act_without_fraud_or_fault_no_canon128_duty c kind noDolus noCulpa
#print axioms worker1_c128_other_act_no_fault_either_reading
open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c128_independent_repair_duty (c : DamageCase) (duty : ReparationDutyByCanon128 c) (unrepaired : Not (c.repairsDamage c.actor c.victim c.damage)) : And (c.damageCausedBy c.act.id c.actor c.victim c.damage) (Not (ReparationDutySatisfiedByCanon128 c)) := ⟨repair_duty_requires_this_act_to_cause_damage c duty,fun completed => unrepaired completed.2⟩
#print axioms worker1_c128_independent_repair_duty

-- CIC:129:p1@reconciled
open CanonLaw.Stage4.GovernanceSubjects in
theorem worker1_c129p1_same_person_actual_law (c : OrdainedGovernanceCase) (before : c.ordersEvent.occurredAt.tick ≤ c.base.baptism.assessedAt.tick) (applies : c.base.lawAppliesToExercise c.base.law c.base.baptism.person c.base.powerKind c.base.contemplatedExercise c.base.baptism.assessedAt) (qualifies : c.base.lawQualifiesOrdained c.base.law c.base.baptism.person c.base.powerKind c.base.contemplatedExercise c.base.baptism.assessedAt) : QualifiedForGovernanceByCanon129p1 c := ⟨before,c.actualSacredOrdination,applies,qualifies⟩
#print axioms worker1_c129p1_same_person_actual_law
open CanonLaw.Stage4.GovernanceSubjects in
theorem worker1_c129p1_ordination_not_current_permission (c : OrdainedGovernanceCase) (noPermission : Not (c.base.lawQualifiesOrdained c.base.law c.base.baptism.person c.base.powerKind c.base.contemplatedExercise c.base.baptism.assessedAt)) : Not (QualifiedForGovernanceByCanon129p1 c) := fun h => noPermission h.2.2.2
#print axioms worker1_c129p1_ordination_not_current_permission
open CanonLaw.Stage4.GovernanceSubjects in
theorem worker1_c129p1_later_ordination_not_prior_qualification (c : OrdainedGovernanceCase) (future : c.base.baptism.assessedAt.tick < c.ordersEvent.occurredAt.tick) : Not (QualifiedForGovernanceByCanon129p1 c) := fun h => Nat.not_le_of_lt future h.1
#print axioms worker1_c129p1_later_ordination_not_prior_qualification

-- CIC:129:p2@reconciled
open CanonLaw.Stage4.GovernanceSubjects in
theorem worker1_c129p2_permission_without_exercise (c : GovernanceSubjectCase) (communion : c.baptism.inCommunion c.baptism.person c.baptism.church c.baptism.assessedAt) (lay : c.baptism.facts.facts.hasStatus c.baptism.person .lay c.baptism.assessedAt) (applies : c.lawAppliesToExercise c.law c.baptism.person c.powerKind c.contemplatedExercise c.baptism.assessedAt) (permission : c.lawPermitsLayCooperation c.law c.baptism.person c.powerKind c.contemplatedExercise c.baptism.assessedAt) (unperformed : Not (c.actualCooperation c.contemplatedExercise c.baptism.person c.powerKind)) : And (MayCooperateByCanon129p2 c) (Not (ActualLawfulCooperationByCanon129p2 c)) := ⟨baptized_lay_member_with_permission_may_cooperate c communion lay applies permission,fun h => unperformed h.2⟩
#print axioms worker1_c129p2_permission_without_exercise
open CanonLaw.Stage4.GovernanceSubjects in
theorem worker1_c129p2_actual_exercise_not_permission (c : GovernanceSubjectCase) (_performed : c.actualCooperation c.contemplatedExercise c.baptism.person c.powerKind) (noPermission : Not (c.lawPermitsLayCooperation c.law c.baptism.person c.powerKind c.contemplatedExercise c.baptism.assessedAt)) : Not (ActualLawfulCooperationByCanon129p2 c) := fun h => lay_cooperation_needs_legal_permission c noPermission h.1
#print axioms worker1_c129p2_actual_exercise_not_permission
open CanonLaw.Stage4.GovernanceSubjects in
theorem worker1_c129p2_inapplicable_law_no_permission (c : GovernanceSubjectCase) (notApplicable : Not (c.lawAppliesToExercise c.law c.baptism.person c.powerKind c.contemplatedExercise c.baptism.assessedAt)) : Not (MayCooperateByCanon129p2 c) := fun h => notApplicable h.2.2.2.1
#print axioms worker1_c129p2_inapplicable_law_no_permission

-- CIC:130:main@reconciled
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c130_known_unselected_effect_exception (c : ForumExerciseCase) law (internal : c.exerciseForum = .internal) (_none : c.selectedException = none) (effect : c.naturallyExternalEffect c.act.id c.jurisdiction c.externalEffect) (applies : c.lawAppliesToCase law c.act.id c.jurisdiction c.event.occurredAt) (recognizes : c.lawRecognizesExternally law c.act.id c.jurisdiction c.externalEffect) : ExternallyRecognizedByCanon130 c := explicit_law_can_recognize_internal_exercise_externally c law internal effect applies recognizes
#print axioms worker1_c130_known_unselected_effect_exception
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c130_other_effect_not_recognized (c : ForumExerciseCase) (internal : c.exerciseForum = .internal) (effect : c.naturallyExternalEffect c.act.id c.jurisdiction c.externalEffect) (survey : c.surveyComplete) (none : Not (SpecificExternalRecognitionByCanon130 c)) : Not (ExternallyRecognizedByCanon130 c) := internal_only_exercise_without_specific_law_not_recognized_externally c ⟨internal,effect,survey,none⟩
#print axioms worker1_c130_other_effect_not_recognized
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c130_unknown_survey_no_exclusion (c : ForumExerciseCase) (unknown : Not c.surveyComplete) : Not (ExternalRecognitionExcludedByCanon130 c) := fun h => unknown h.2.2.1
#print axioms worker1_c130_unknown_survey_no_exclusion

-- CIC:131:p1@reconciled
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c131p1_ordinary_origin_without_incumbent (c : PowerOriginCase) law (applies : c.applicableLawAt law c.instant) (attached : c.attachesPowerToOffice law c.officePower.office c.officePower.jurisdiction c.officePower.powerKind) (unheld : Not (c.facts.facts.officeHeld c.holder c.officePower.office c.instant)) : And (OrdinaryByCanon131p1 c) (Not (HoldsOrdinaryPowerByCanon131p1 c)) := ⟨⟨law,applies,attached⟩,fun h => unheld h.2.2⟩
#print axioms worker1_c131p1_ordinary_origin_without_incumbent
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c131p1_actual_direct_grant (c : DelegatedOriginCase) (direct : c.conferredDirectlyToPerson c.grantEvent.id c.mandate.grantor c.mandate.delegate c.mandate.jurisdiction) (notOffice : c.grantNotThroughOffice c.grantEvent.id c.mandate.delegate c.mandate.jurisdiction) (delegated : c.facts.facts.delegatedBy c.mandate.grantor c.mandate.delegate c.mandate.jurisdiction c.grantedAt) : DelegatedByCanon131p1 c := ⟨direct,notOffice,delegated⟩
#print axioms worker1_c131p1_actual_direct_grant
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c131p1_office_mediated_no_delegated_origin (c : DelegatedOriginCase) (viaOffice : Not (c.grantNotThroughOffice c.grantEvent.id c.mandate.delegate c.mandate.jurisdiction)) : Not (DelegatedByCanon131p1 c) := fun h => viaOffice h.2.1
#print axioms worker1_c131p1_office_mediated_no_delegated_origin

-- CIC:131:p2@reconciled
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c131p2_actual_proper_mode (c : PowerOriginCase) law (selected : c.ordinaryMode = .proper) (applies : c.applicableLawAt law c.instant) (attaches : c.attachesPowerToOffice law c.officePower.office c.officePower.jurisdiction c.officePower.powerKind) (mode : c.modeEstablishedByLaw law c.officePower.office c.officePower.jurisdiction c.officePower.powerKind .proper) : OrdinaryModeByCanon131p2 c .proper := ⟨selected,law,applies,attaches,mode⟩
#print axioms worker1_c131p2_actual_proper_mode
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c131p2_selected_mode_not_enough (c : PowerOriginCase) (_selected : c.ordinaryMode = .vicarious) (unsupported : ∀ law, Not (c.modeEstablishedByLaw law c.officePower.office c.officePower.jurisdiction c.officePower.powerKind .vicarious)) : Not (OrdinaryModeByCanon131p2 c .vicarious) := by
  rintro ⟨_,law,_,_,mode⟩
  exact unsupported law mode
#print axioms worker1_c131p2_selected_mode_not_enough
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c131p2_same_power_modes_exclusive (c : PowerOriginCase) : Not (And (OrdinaryModeByCanon131p2 c .proper) (OrdinaryModeByCanon131p2 c .vicarious)) := proper_and_vicarious_modes_are_disjoint c
#print axioms worker1_c131p2_same_power_modes_exclusive

-- CIC:131:p3@reconciled
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c131p3_claim_before_proof (c : DelegationClaimCase) (identity : c.claimant = c.claimedMandate.delegate) (actual : c.personallyClaimsDelegation c.assertion.id c.claimant c.claimedMandate) (none : ∀ proof, Not (c.proofSubmittedForClaimant proof c.claimant c.assertion.id)) : And (BearsDelegationProofBurdenByCanon131p3 c) (Not (DelegationBurdenMetByCanon131p3 c)) := ⟨⟨identity,actual⟩,bare_delegation_claim_does_not_meet_burden c none⟩
#print axioms worker1_c131p3_claim_before_proof
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c131p3_unselected_actual_proof (c : DelegationClaimCase) (burden : BearsDelegationProofBurdenByCanon131p3 c) (_none : c.delegationProof = none) proof (submitted : c.proofSubmittedForClaimant proof c.claimant c.assertion.id) (established : c.proofEstablishesClaimedGrant proof c.claimedMandate c.assertion.id) : DelegationBurdenMetByCanon131p3 c := ⟨burden,proof,submitted,established⟩
#print axioms worker1_c131p3_unselected_actual_proof
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c131p3_other_person_no_self_claim_burden (c : DelegationClaimCase) (other : c.claimant ≠ c.claimedMandate.delegate) : Not (BearsDelegationProofBurdenByCanon131p3 c) := fun h => other h.1
#print axioms worker1_c131p3_other_person_no_self_claim_burden
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c131p3_incomplete_survey_no_unmet_finding (c : DelegationClaimCase) (unknown : Not c.proofSurveyComplete) : Not (DelegationBurdenUnmetByCanon131p3 c) := fun h => unknown h.2.1
#print axioms worker1_c131p3_incomplete_survey_no_unmet_finding

-- CIC:132:p1@reconciled
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c132p1_governing_regime_without_exercise (c : HabitualFacultyGrant) act affected time (outside : Not (c.mandate.coversMatter act)) : And (GovernedAsDelegatedByCanon132p1 c) (Not (MeetsDelegatedExecutionGroundByCanon132p1 c act affected time)) := ⟨c.identifiedHabitualGrant,fun h => outside h.2.2.2.2.1⟩
#print axioms worker1_c132p1_governing_regime_without_exercise
open CanonLaw.Stage4.GovernancePowerRules CanonLaw.Stage4.Governance in
theorem worker1_c132p1_delegated_execution_condition (c : HabitualFacultyGrant) act affected time (ground : delegatedExecutionGround c.facts c.mandate act affected time) : MeetsDelegatedExecutionGroundByCanon132p1 c act affected time := canon132p1_habitual_faculty_uses_delegated_execution_ground c act affected time ground
#print axioms worker1_c132p1_delegated_execution_condition

-- CIC:132:p2@reconciled
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c132p2_survival_without_successor (c : HabitualFacultyCase) (survives : SurvivesAuthorityExpiryByCanon132p2 c) (noSuccessor : Not (c.succeedsInGovernance c.grantToOrdinary c.successor c.governance c.successionAt)) : And (SurvivesAuthorityExpiryByCanon132p2 c) (Not (TransfersToSuccessorByCanon132p2 c)) := ⟨survives,fun h => noSuccessor h.2.2.2.1⟩
#print axioms worker1_c132p2_survival_without_successor
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c132p2_actual_successor_after_begun (c : HabitualFacultyCase) (begun : c.begunExercise) (survives : SurvivesAuthorityExpiryByCanon132p2 c) (after : c.expiryOfPredecessorAuthority.tick ≤ c.successionAt.tick) (ordinary : c.ordinaryOfGovernance c.successor c.governance c.successionAt) (successor : c.succeedsInGovernance c.grantToOrdinary c.successor c.governance c.successionAt) (operative : c.facultyOtherwiseOperativeAt c.grant.faculty c.successionAt) : TransfersToSuccessorByCanon132p2 c := begun_exercise_does_not_defeat_successor_transfer c begun survives after ordinary successor operative
#print axioms worker1_c132p2_actual_successor_after_begun
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c132p2_specific_personal_grant_blocks (c : HabitualFacultyCase) (personal : c.personallySelected c.grant.grantEvent.id c.grantToOrdinary c.grant.faculty) : Not (TransfersToSuccessorByCanon132p2 c) := personal_qualification_blocks_default_faculty_transfer c personal
#print axioms worker1_c132p2_specific_personal_grant_blocks
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c132p2_unknown_grant_review (c : HabitualFacultyCase) (unknown : Not c.grantReviewComplete) : Not (TransfersToSuccessorByCanon132p2 c) := fun h => unknown h.1.1
#print axioms worker1_c132p2_unknown_grant_review

-- CIC:133:p1@reconciled
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c133p1_other_affected_person_exceeds (c : MandateExecutionCase) (_selectedWithin : c.mandate.coversPerson c.affected) p (actual : c.actuallyAffects c.act p) (outside : Not (c.mandate.coversPerson p)) : NoDelegatedActByCanon133p1 c := .person p actual outside
#print axioms worker1_c133p1_other_affected_person_exceeds
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c133p1_actual_matter_exceeds (c : MandateExecutionCase) matter (actual : c.actualSubjectMatter c.act matter) (outside : Not (c.permitsSubjectMatter c.mandate matter)) : NoDelegatedActByCanon133p1 c := .matter (fun covered => outside ((c.matterScopeCoherent.mp covered) matter actual))
#print axioms worker1_c133p1_actual_matter_exceeds
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c133p1_unreviewed_scope_no_full_finding (c : MandateExecutionCase) (unknown : Not c.scopeSurveyComplete) : Not (WithinIdentifiedScopeByCanon133p1 c) := fun h => unknown h.1
#print axioms worker1_c133p1_unreviewed_scope_no_full_finding
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c133p1_local_nihil_act_preserves_event (c : MandateExecutionCase) (_exceeds : NoDelegatedActByCanon133p1 c) : c.facts.facts.eventOccurred c.event.id c.event.occurredAt := c.coherentEvent
#print axioms worker1_c133p1_local_nihil_act_preserves_event

-- CIC:133:p2@reconciled
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c133p2_unselected_required_validity_manner (c : MandateExecutionCase) required (_none : c.specifiedManner = none) (prescribed : c.prescribedManner c.mandate c.act required) (wrong : Not (c.compliesWithManner c.manner required)) (validity : c.prescribedForValidityBy c.mandate.grantor c.mandate c.act required) : MannerAloneExceedsByCanon133p2 c := wrong_validity_manner_exceeds_mandate c required prescribed wrong validity
#print axioms worker1_c133p2_unselected_required_validity_manner
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c133p2_different_nonessential_manner (c : MandateExecutionCase) (scope : WithinIdentifiedScopeByCanon133p1 c) required (prescribed : c.prescribedManner c.mandate c.act required) (wrong : Not (c.compliesWithManner c.manner required)) (survey : c.mannerSurveyComplete) (noValidity : ∀ manner, c.prescribedManner c.mandate c.act manner → Not (c.prescribedForValidityBy c.mandate.grantor c.mandate c.act manner)) : DifferentMannerDoesNotExceedByCanon133p2 c := ⟨scope,⟨required,prescribed,wrong⟩,survey,different_nonvalidity_manner_does_not_exceed_mandate c noValidity⟩
#print axioms worker1_c133p2_different_nonessential_manner
open CanonLaw.Stage4.GovernancePowerRules in
theorem worker1_c133p2_substantive_scope_excess_not_excused (c : MandateExecutionCase) (outside : Not (WithinIdentifiedScopeByCanon133p1 c)) : Not (DifferentMannerDoesNotExceedByCanon133p2 c) := fun h => outside h.1
#print axioms worker1_c133p2_substantive_scope_excess_not_excused

-- CIC:134:p1@reconciled
open CanonLaw.Stage4.OrdinaryRoles in
theorem worker1_c134p1_actual_temporary_head (c : OrdinaryRoleContext) p (head : c.headsParticularChurchOrCommunity p c.church c.atTime) (scope : c.particularOrEquivalentByCanon368 c.church c.atTime) : OrdinaryByCanon134p1 c p := .equivalentLeader head scope
#print axioms worker1_c134p1_actual_temporary_head
open CanonLaw.Stage4.OrdinaryRoles in
theorem worker1_c134p1_general_power_without_named_role (c : OrdinaryRoleContext) p (_power : c.generalOrdinaryExecutivePowerIn p c.church c.atTime) (noPope : Not (c.romanPontiff p c.atTime)) (noBishop : Not (c.diocesanBishopOf p c.church c.atTime)) (noHead : Not (c.headsParticularChurchOrCommunity p c.church c.atTime)) (noVG : Not (c.vicarGeneralOf p c.church c.atTime)) (noEV : Not (c.episcopalVicarOf p c.church c.atTime)) (noSuperior : ∀ i, Not (c.majorSuperiorOf p i c.atTime)) : Not (OrdinaryByCanon134p1 c p) := by
  intro ordinary
  cases ordinary with
  | pontiff h => exact noPope h
  | diocesanBishop h => exact noBishop h
  | equivalentLeader head _ => exact noHead head
  | vicarGeneral role _ => exact noVG role
  | episcopalVicar role _ => exact noEV role
  | religiousSuperior i superior _ _ _ => exact noSuperior i superior
  | societySuperior i superior _ _ _ => exact noSuperior i superior
#print axioms worker1_c134p1_general_power_without_named_role
open CanonLaw.Stage4.OrdinaryRoles in
theorem worker1_c134p1_superior_own_member (c : OrdinaryRoleContext) p i (superior : c.majorSuperiorOf p i c.atTime) (pontifical : c.clericalSocietyOfApostolicLifeOfPontificalRight i) (member : c.memberOfInstitute c.faithful i c.atTime) (power : c.majorSuperiorHasOrdinaryExecutivePower p i c.atTime) : OrdinaryByCanon134p1 c p := .societySuperior i superior pontifical member power
#print axioms worker1_c134p1_superior_own_member

-- CIC:134:p2@reconciled
open CanonLaw.Stage4.OrdinaryRoles in
theorem worker1_c134p2_local_subset (c : OrdinaryRoleContext) p (localRole : LocalOrdinaryByCanon134p2 c p) : OrdinaryByCanon134p1 c p := every_local_ordinary_has_canon134_ordinary_route c p localRole
#print axioms worker1_c134p2_local_subset
open CanonLaw.Stage4.OrdinaryRoles in
theorem worker1_c134p2_superior_only_not_local (c : OrdinaryRoleContext) p i (superior : c.majorSuperiorOf p i c.atTime) (pontifical : c.clericalReligiousInstituteOfPontificalRight i) (member : c.memberOfInstitute c.faithful i c.atTime) (power : c.majorSuperiorHasOrdinaryExecutivePower p i c.atTime) (noPope : Not (c.romanPontiff p c.atTime)) (noBishop : Not (c.diocesanBishopOf p c.church c.atTime)) (noHead : Not (c.headsParticularChurchOrCommunity p c.church c.atTime)) (noVG : Not (c.vicarGeneralOf p c.church c.atTime)) (noEV : Not (c.episcopalVicarOf p c.church c.atTime)) : And (OrdinaryByCanon134p1 c p) (Not (LocalOrdinaryByCanon134p2 c p)) := by
  refine ⟨.religiousSuperior i superior pontifical member power,?_⟩
  intro loc
  cases loc with
  | pontiff h => exact noPope h
  | diocesanBishop h => exact noBishop h
  | equivalentLeader head _ => exact noHead head
  | vicarGeneral role _ => exact noVG role
  | episcopalVicar role _ => exact noEV role
#print axioms worker1_c134p2_superior_only_not_local
open CanonLaw.Stage4.OrdinaryRoles in
theorem worker1_c134p2_bishop_dual_role (c : OrdinaryRoleContext) p i (_superior : c.majorSuperiorOf p i c.atTime) (bishop : c.diocesanBishopOf p c.church c.atTime) : LocalOrdinaryByCanon134p2 c p := .diocesanBishop bishop
#print axioms worker1_c134p2_bishop_dual_role

-- CIC:134:p3@reconciled
open CanonLaw.Stage4.OrdinaryRoles in
theorem worker1_c134p3_actual_bishop_named_matter (c : OrdinaryRoleContext) p act (matter : BishopNamedExecutiveMatterByCanon134p3 c act) (bishop : c.diocesanBishopOf p c.church c.atTime) : BishopNamedExecutivePowerByCanon134p3 c p act := ⟨matter,Or.inl bishop⟩
#print axioms worker1_c134p3_actual_bishop_named_matter
open CanonLaw.Stage4.OrdinaryRoles in
theorem worker1_c134p3_vicar_with_specific_operative_grant (c : OrdinaryRoleContext) p act witness grantor (matter : BishopNamedExecutiveMatterByCanon134p3 c act) (vicar : c.vicarGeneralOf p c.church c.atTime) (power : c.generalOrdinaryExecutivePowerIn p c.church c.atTime) (competent : c.competentToGrantSpecialMandate grantor act c.church c.atTime) (granted : c.specialMandateGrantedBy witness grantor p act c.church c.atTime) (operative : c.specialMandateOperative witness c.atTime) : BishopNamedExecutivePowerByCanon134p3 c p act := ⟨matter,Or.inr (Or.inr ⟨Or.inl vicar,power,witness,grantor,competent,granted,operative⟩)⟩
#print axioms worker1_c134p3_vicar_with_specific_operative_grant
open CanonLaw.Stage4.OrdinaryRoles in
theorem worker1_c134p3_unattributed_matter_no_route (c : OrdinaryRoleContext) p act (notNamed : Not (BishopNamedExecutiveMatterByCanon134p3 c act)) : Not (BishopNamedExecutivePowerByCanon134p3 c p act) := fun h => notNamed h.1
#print axioms worker1_c134p3_unattributed_matter_no_route
open CanonLaw.Stage4.OrdinaryRoles in
theorem worker1_c134p3_no_competent_grantor_no_special_mandate (c : OrdinaryRoleContext) p act (none : ∀ grantor, Not (c.competentToGrantSpecialMandate grantor act c.church c.atTime)) : Not (SpecialMandateForBishopNamedActByCanon134p3 c p act) := by
  rintro ⟨_,grantor,competent,_,_⟩
  exact none grantor competent
#print axioms worker1_c134p3_no_competent_grantor_no_special_mandate

-- CIC:135:p1@reconciled
open CanonLaw.Stage4.Governance CanonLaw.Stage4.GovernancePowerKinds in
theorem worker1_c135p1_exact_three_kinds (kind : PowerKind) : kind = .legislative ∨ kind = .executive ∨ kind = .judicial := governance_power_is_legislative_executive_or_judicial kind
#print axioms worker1_c135p1_exact_three_kinds
open CanonLaw.Stage4.Governance in
theorem worker1_c135p1_all_pairs_distinct : And (PowerKind.legislative ≠ .executive) (And (PowerKind.executive ≠ .judicial) (PowerKind.legislative ≠ .judicial)) := by decide
#print axioms worker1_c135p1_all_pairs_distinct

-- CIC:135:p2@reconciled
open CanonLaw.Stage4.GovernancePowerKinds in
theorem worker1_c135p2_manner_duty_distinct_from_nullity (c : LegislativeExerciseCase) source manner (required : LegislativeMannerDutyByCanon135p2 c source manner) (missing : Not (c.mannerSatisfied c.act manner)) (supreme : c.rank = .supreme) : And (Not (LegislativeMannerCompliesByCanon135p2 c)) (Not (InvalidLegislativeExerciseByCanon135p2 c)) := ⟨fun h => missing (h.2 source manner required),supreme_legislator_avoids_lower_rank_routes c supreme⟩
#print axioms worker1_c135p2_manner_duty_distinct_from_nullity
open CanonLaw.Stage4.GovernancePowerKinds in
theorem worker1_c135p2_unselected_exception_blocks_invalid_delegation (c : LegislativeDelegationCase) law (_none : c.selectedDelegationLaw = none) (applies : c.applicableLaw law c.grant.id c.event.occurredAt) (express : c.expressLawAllowsDelegation law c.legislator c.delegate c.jurisdiction c.grant.id) : Not (InvalidLegislativeDelegationByCanon135p2 c) := fun h => h.2.2 ⟨law,applies,express⟩
#print axioms worker1_c135p2_unselected_exception_blocks_invalid_delegation
open CanonLaw.Stage4.GovernancePowerKinds in
theorem worker1_c135p2_actual_lower_grant_without_exception (c : LegislativeDelegationCase) (lower : c.rank = .lower) (survey : c.delegationSurveyComplete) (none : Not (ExpressDelegationExceptionByCanon135p2 c)) : InvalidLegislativeDelegationByCanon135p2 c := lower_legislator_without_express_law_cannot_delegate_validly c lower survey none
#print axioms worker1_c135p2_actual_lower_grant_without_exception
open CanonLaw.Stage4.GovernancePowerKinds in
theorem worker1_c135p2_actual_higher_law_conflict (c : LegislativeExerciseCase) higher (lower : c.rank = .lower) (applies : c.higherLawApplies higher c.law c.event.occurredAt) (conflict : c.contraryToHigherLaw c.law higher) : InvalidLegislativeExerciseByCanon135p2 c := higher_law_conflict_invalidates_lower_legislative_act c higher lower applies conflict
#print axioms worker1_c135p2_actual_higher_law_conflict

-- CIC:135:p3@reconciled
open CanonLaw.Stage4.GovernancePowerKinds in
theorem worker1_c135p3_one_nonpreparatory_act_blocks_grant (c : JudicialDelegationCase) act (included : c.delegationScope c.grant c.recipient act) (notPreparatory : Not (c.preparesDecision act c.decision c.decisionKind)) : NonpreparatoryJudicialDelegationByCanon135p3 c := nonpreparatory_judicial_delegation_is_excluded c act included notPreparatory
#print axioms worker1_c135p3_one_nonpreparatory_act_blocks_grant
open CanonLaw.Stage4.GovernancePowerKinds in
theorem worker1_c135p3_actual_preparatory_scope (c : JudicialDelegationCase) (survey : c.scopeSurveyComplete) (nonempty : ∃ act, c.delegationScope c.grant c.recipient act) (all : ∀ act, c.delegationScope c.grant c.recipient act → c.preparesDecision act c.decision c.decisionKind) : And (WithinPreparatoryDelegationLimitByCanon135p3 c) (Not (NonpreparatoryJudicialDelegationByCanon135p3 c)) := ⟨⟨survey,nonempty,all⟩,preparatory_delegation_avoids_this_judicial_bar c ⟨survey,nonempty,all⟩⟩
#print axioms worker1_c135p3_actual_preparatory_scope
open CanonLaw.Stage4.GovernancePowerKinds in
theorem worker1_c135p3_missing_prescribed_manner (c : JudicialExerciseCase) law manner (duty : JudicialMannerDutyByCanon135p3 c law manner) (missing : Not (c.mannerSatisfied c.act.id manner)) : Not (JudicialMannerCompliesByCanon135p3 c) := fun h => missing (h.2 law manner duty)
#print axioms worker1_c135p3_missing_prescribed_manner

-- CIC:135:p4@reconciled
open CanonLaw.Stage4.ExecutivePrescriptObservance in
theorem worker1_c135p4_duty_independent_compliance (c : ExecutiveObservanceCase) prescript (duty : ObservanceDutyByCanon135p4 c prescript) (notObserved : Not (c.observed prescript c.act)) : And (ObservanceDutyByCanon135p4 c prescript) (Not (ObservanceCompliesByCanon135p4 c)) := ⟨duty,unobserved_applicable_following_canon_violates_canon135p4 c prescript duty notObserved⟩
#print axioms worker1_c135p4_duty_independent_compliance
open CanonLaw.Stage4.ExecutivePrescriptObservance in
theorem worker1_c135p4_applicable_missing_territorial_context (c : ExecutiveObservanceCase) (required : ObservanceDutyByCanon135p4 c .c136) (absent : c.territorial = none) : False := by
  obtain ⟨territory,selected⟩ := c.territoryRequired required
  rw [absent] at selected
  cases selected
#print axioms worker1_c135p4_applicable_missing_territorial_context
open CanonLaw.Stage4.ExecutivePrescriptObservance in
theorem worker1_c135p4_supply_exact_actor_and_forum (c : ExecutiveObservanceCase) (required : ObservanceDutyByCanon135p4 c .c144) (compliance : ObservanceCompliesByCanon135p4 c) : ∃ supply, And (supply.actor = c.exerciser) (CanonLaw.Stage4.SuppliedExecutivePower.ExecutivePowerSuppliedByCanon144p1 supply c.supplyForum) := by
  obtain ⟨supply,selected,power⟩ := supplied_power_observance_requires_same_forum c required compliance
  exact ⟨supply,(c.supplyMatches supply selected).2.1,power⟩
#print axioms worker1_c135p4_supply_exact_actor_and_forum
open CanonLaw.Stage4.ExecutivePrescriptObservance in
theorem worker1_c135p4_unknown_review_no_compliance (c : ExecutiveObservanceCase) (unknown : Not c.applicabilityReviewed) : Not (ObservanceCompliesByCanon135p4 c) := fun h => unknown h.1
#print axioms worker1_c135p4_unknown_review_no_compliance

-- CIC:136:main@reconciled
open CanonLaw.Stage4.ExecutiveTerritorialScope in
theorem worker1_c136_absent_subject_and_authority (c : ExecutiveTerritoryCase) (subject : c.subjectOf c.person c.authority c.instant) (absent : Not (c.actuallyPresentIn c.person c.territory c.instant)) (authorityAbsent : Not (c.authorityPresentIn c.authority c.territory c.instant)) (survey : c.exceptionSurveyComplete) (nature : Not c.matterNatureExcepts) (law : Not c.lawExcepts) : MayExerciseExecutivePowerByCanon136 c := subject_route_does_not_require_presence_in_territory c subject absent authorityAbsent survey nature law
#print axioms worker1_c136_absent_subject_and_authority
open CanonLaw.Stage4.ExecutiveTerritorialScope CanonLaw.Stage4.TerritorialLawScope in
theorem worker1_c136_universal_traveler_without_particular_binding (c : ExecutiveTerritoryCase) b (same : SameTerritorialBindingCaseByCanon136 c b) (universal : BoundByCanon12p1 b) (purpose : c.purpose = .executeUniversalLaw) (traveler : c.travelerAt c.person c.instant) (present : c.actuallyPresentIn c.person c.territory c.instant) (survey : c.exceptionSurveyComplete) (nature : Not c.matterNatureExcepts) (law : Not c.lawExcepts) : MayExerciseExecutivePowerByCanon136 c := ⟨survey,nature,law,Or.inr ⟨traveler,present,Or.inr ⟨b,same,Or.inl ⟨purpose,universal⟩⟩⟩⟩
#print axioms worker1_c136_universal_traveler_without_particular_binding
open CanonLaw.Stage4.ExecutiveTerritorialScope in
theorem worker1_c136_actual_law_exception (c : ExecutiveTerritoryCase) law (applicable : c.applicableRestrictingLaw law c.act c.authority c.person c.territory c.instant) (restricts : c.lawRestrictsExercise law c.act c.authority c.person c.territory) : Not (MayExerciseExecutivePowerByCanon136 c) := fun h => h.2.2.1 ⟨law,applicable,restricts⟩
#print axioms worker1_c136_actual_law_exception
open CanonLaw.Stage4.ExecutiveTerritorialScope in
theorem worker1_c136_unknown_restrictions_no_permission (c : ExecutiveTerritoryCase) (unknown : Not c.exceptionSurveyComplete) : Not (MayExerciseExecutivePowerByCanon136 c) := fun h => unknown h.1
#print axioms worker1_c136_unknown_restrictions_no_permission

-- CIC:137:p1@reconciled
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p1_proposed_all_cases (c : OrdinaryExecutiveDelegationCase) (scope : c.proposedScope = .allCases) (competent : c.legallyCompetentToDelegate c.grantor c.power.jurisdiction c.proposedScope c.instant) (survey : c.exceptionSurveyComplete) (none : Not (OrdinaryDelegationLawExceptionByCanon137p1 c)) : OrdinaryDelegationRouteByCanon137p1 c := by
  apply ordinary_executive_power_can_delegate_single_or_all_cases c _ competent survey none
  simp [OrdinaryDelegationScopeByCanon137p1,scope]
#print axioms worker1_c137p1_proposed_all_cases
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p1_single_outside_scope (c : OrdinaryExecutiveDelegationCase) act (scope : c.proposedScope = .single act) (outside : Not (c.caseWithinPower c.power.jurisdiction act)) : Not (OrdinaryDelegationRouteByCanon137p1 c) := by
  intro permitted
  have allowed := permitted.1
  simp [OrdinaryDelegationScopeByCanon137p1,scope] at allowed
  exact outside allowed
#print axioms worker1_c137p1_single_outside_scope
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p1_actual_restricting_law (c : OrdinaryExecutiveDelegationCase) law (applies : c.restrictingLawApplies law c.proposedGrant c.power.jurisdiction c.instant) (restricts : c.expresslyRestrictsDelegation law c.grantor c.recipient c.proposedScope) : Not (OrdinaryDelegationRouteByCanon137p1 c) := express_law_exception_blocks_ordinary_delegation_default c ⟨law,applies,restricts⟩
#print axioms worker1_c137p1_actual_restricting_law

-- CIC:137:p2@reconciled
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p2_planned_See_grant_within_scope (c : ExecutiveGrantCase) (see : c.grantOrigin = .apostolicSee) (first : Not c.alreadySubdelegated) (notPersonal : Not c.selectedForPersonalQualifications) (notForbidden : Not c.subdelegationExpresslyForbidden) (review : c.grantTermsReviewed) (form : c.validSubdelegationForm c.subdelegationAct) (within : SubdelegationPreservesGrantedScope c) : ApostolicSubdelegationByCanon137p2 c := ⟨see,first,notPersonal,notForbidden,review,form,within⟩
#print axioms worker1_c137p2_planned_See_grant_within_scope
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p2_person_scope_expansion (c : ExecutiveGrantCase) p (includes : c.proposedSubgrant.coversPerson p) (outside : Not (c.original.coversPerson p)) : Not (ApostolicSubdelegationByCanon137p2 c) := fun h => outside (h.2.2.2.2.2.2.2.1 p includes)
#print axioms worker1_c137p2_person_scope_expansion
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p2_actual_personal_selection (c : ExecutiveGrantCase) (personal : c.selectedPersonallyByGrant c.grantEvent.id c.original.delegate c.original.jurisdiction) : Not (ApostolicSubdelegationByCanon137p2 c) := personal_selection_blocks_apostolic_subdelegation c personal
#print axioms worker1_c137p2_actual_personal_selection
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p2_unknown_review_no_default (c : ExecutiveGrantCase) (unknown : Not c.grantTermsReviewed) : Not (ApostolicSubdelegationByCanon137p2 c) := fun h => unknown h.2.2.2.2.1
#print axioms worker1_c137p2_unknown_review_no_default

-- CIC:137:p3@reconciled
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p3_all_cases_no_global_subgrant (c : ExecutiveGrantCase) (all : c.originalScope = .allCases) (subAll : c.subScope = .allCases) : Not (OtherOrdinarySubdelegationByCanon137p3 c) := by
  intro allowed
  obtain ⟨act,single⟩ := all_cases_from_other_ordinary_permits_only_single_case_by_default c allowed all
  rw [subAll] at single
  cases single
#print axioms worker1_c137p3_all_cases_no_global_subgrant
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p3_determined_requires_same_operative_permission (c : ExecutiveGrantCase) acts (determined : c.originalScope = .determined acts) (none : Not c.expressPermissionFromOriginalGrantor) : Not (OtherOrdinarySubdelegationByCanon137p3 c) := fun h => none (determined_scope_needs_express_subdelegation_grant c h acts determined)
#print axioms worker1_c137p3_determined_requires_same_operative_permission
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p3_actual_single_default (c : ExecutiveGrantCase) act (origin : c.grantOrigin = .otherOrdinary) (notSee : Not (c.isApostolicSee c.original.grantor)) (first : Not c.alreadySubdelegated) (review : c.grantTermsReviewed) (noProhibition : Not c.subdelegationExpresslyForbidden) (form : c.validSubdelegationForm c.subdelegationAct) (bounded : SubdelegationPreservesGrantedScope c) (all : c.originalScope = .allCases) (single : c.subScope = .single act) : OtherOrdinarySubdelegationByCanon137p3 c := ⟨origin,notSee,first,review,noProhibition,form,bounded,Or.inl ⟨all,act,single⟩⟩
#print axioms worker1_c137p3_actual_single_default

-- CIC:137:p4@reconciled
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p4_explicit_root_permission (c : ExecutiveGrantCase) (depth : c.alreadySubdelegated) (permission : c.expressPermissionForFurtherSubdelegation) (review : c.grantTermsReviewed) (notForbidden : Not c.subdelegationExpresslyForbidden) (form : c.validSubdelegationForm c.subdelegationAct) (bounded : SubdelegationPreservesGrantedScope c) : FurtherSubdelegationByCanon137p4 c := ⟨depth,permission,review,notForbidden,form,bounded⟩
#print axioms worker1_c137p4_explicit_root_permission
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p4_no_root_permission (c : ExecutiveGrantCase) (none : ∀ w, Not (c.expressFurtherPermissionBy w c.lineageRoot c.original.delegate c.original.jurisdiction c.subdelegationAct c.subScope)) : Not (FurtherSubdelegationByCanon137p4 c) := by
  apply no_express_permission_blocks_second_subdelegation c
  rintro ⟨w,permission,_⟩
  exact none w permission
#print axioms worker1_c137p4_no_root_permission
open CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c137p4_direct_grant_no_further_route (c : ExecutiveGrantCase) (depth : c.lineageDepth = 0) : Not (FurtherSubdelegationByCanon137p4 c) := by
  intro h
  have positive := h.1
  change 0 < c.lineageDepth at positive
  rw [depth] at positive
  exact (Nat.lt_irrefl 0) positive
#print axioms worker1_c137p4_direct_grant_no_further_route

-- CIC:138:main@reconciled
open CanonLaw.Stage4.ExecutivePowerInterpretation in
theorem worker1_c138_ordinary_broad_even_without_grant (c : ExecutiveInterpretationCase) holder power (title : c.title = .ordinary holder power) : WidthByCanon138 c .broad := by
  apply ordinary_executive_power_uses_broad_reading
  simp [ExecutiveInterpretationCase.ordinaryExecutive,title]
#print axioms worker1_c138_ordinary_broad_even_without_grant
open CanonLaw.Stage4.ExecutivePowerInterpretation in
theorem worker1_c138_restricted_delegate_from_ordinary_strict (c : ExecutiveInterpretationCase) grant (_origin : grant.grantOrigin = .ordinary) (title : c.title = .delegated grant) (restricted : grant.originalScope ≠ .allCases) : WidthByCanon138 c .strict := by
  apply delegated_single_act_uses_strict_reading
  · simp [ExecutiveInterpretationCase.ordinaryExecutive,title]
  · simpa [ExecutiveInterpretationCase.delegatedForAllCases,title] using restricted
#print axioms worker1_c138_restricted_delegate_from_ordinary_strict
open CanonLaw.Stage4.ExecutivePowerInterpretation in
theorem worker1_c138_ordinary_no_delegated_ancillary_route (c : ExecutiveInterpretationCase) holder power principal ancillary (title : c.title = .ordinary holder power) : Not (AncillaryPowerByCanon138 c principal ancillary) := by
  intro included
  have delegated := included.1
  simp [ExecutiveInterpretationCase.delegatedExecutive,title] at delegated
#print axioms worker1_c138_ordinary_no_delegated_ancillary_route
open CanonLaw.Stage4.ExecutivePowerInterpretation in
theorem worker1_c138_necessary_delegated_ancillary (c : ExecutiveInterpretationCase) principal ancillary (delegated : c.delegatedExecutive) (principalPower : InterpretedPowerByCanon138 c principal) (scope : c.withinJurisdiction c.jurisdiction ancillary) (necessary : c.necessaryForExercise c.actor c.jurisdiction principal ancillary c.time) : GrantedPowerByCanon138 c ancillary := necessary_ancillary_act_follows_from_authorized_principal c principal ancillary delegated principalPower scope necessary
#print axioms worker1_c138_necessary_delegated_ancillary

-- CIC:139:p1@reconciled
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c139p1_unselected_suspension_law (c : ConcurrentAuthorityCase) law (_none : c.selectedSuspensionLaw = none) (applies : c.lawAppliesToSuspension law c.affair c.approached c.other c.instant) (suspends : c.lawDeterminesSuspension law c.petition c.approached c.other c.affair) : Not (OtherAuthorityRetainsPowerByCanon139p1 c) := explicit_suspension_blocks_default_continuation c law applies suspends
#print axioms worker1_c139p1_unselected_suspension_law
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c139p1_ordinary_or_delegated_no_exception (c : ConcurrentAuthorityCase) (survey : c.suspensionSurveyComplete) (none : Not (SuspensionExceptionByCanon139p1 c)) : OtherAuthorityRetainsPowerByCanon139p1 c := petition_to_higher_authority_does_not_itself_suspend_other c survey none
#print axioms worker1_c139p1_ordinary_or_delegated_no_exception
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c139p1_incomplete_suspension_survey (c : ConcurrentAuthorityCase) (unknown : Not c.suspensionSurveyComplete) : Not (OtherAuthorityRetainsPowerByCanon139p1 c) := fun h => unknown h.1
#print axioms worker1_c139p1_incomplete_suspension_survey

-- CIC:139:p2@reconciled
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c139p2_actual_unselected_involvement_no_cause (c : ConcurrentAuthorityCase) act time (_none : c.lowerEngagement = none) (engaged : ActualLowerEngagementByCanon139p2 c act time) (noCause : Not (GraveAndUrgentCauseByCanon139p2 c time)) : Not (LowerEngagementCompliesByCanon139p2 c) := lower_engagement_without_grave_urgent_cause_violates_canon139 c act time engaged noCause
#print axioms worker1_c139p2_actual_unselected_involvement_no_cause
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c139p2_notice_duty_without_notice (c : ConcurrentAuthorityCase) act time (engaged : ActualLowerEngagementByCanon139p2 c act time) (cause : GraveAndUrgentCauseByCanon139p2 c time) (none : ∀ notice when, Not (c.higherNotified notice c.other c.approached c.affair act when)) : And (LowerNoticeDutyByCanon139p2 c act time) (Not (LowerNoticeDutyMetByCanon139p2 c)) := by
  have duty : LowerNoticeDutyByCanon139p2 c act time := ⟨engaged,cause⟩
  refine ⟨duty,?_⟩
  intro met
  obtain ⟨notice,when,_,_,_,_,_,notified⟩ := met act time duty
  exact none notice when notified
#print axioms worker1_c139p2_notice_duty_without_notice
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c139p2_earlier_feasible_notice_blocks_late (c : ConcurrentAuthorityCase) act time when earlier (met : LowerNoticeDutyMetByCanon139p2 c) (duty : LowerNoticeDutyByCanon139p2 c act time) (early : time.tick ≤ earlier.tick) (feasible : c.noticeFeasibleAt act earlier) (late : ∀ notice t, c.higherNotified notice c.other c.approached c.affair act t → when = t) (earlierThanWhen : earlier.tick < when.tick) : False := by
  obtain ⟨notice,t,_,_,_,first,_,notified⟩ := met act time duty
  have same := late notice t notified
  exact first earlier early (by rw [←same]; exact earlierThanWhen) feasible
#print axioms worker1_c139p2_earlier_feasible_notice_blocks_late

-- CIC:140:p1@reconciled
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c140p1_third_earlier_blocks_first (c : MultipleDelegatesCase) first p firstTime earlier (listed : p ∈ c.delegates) (different : p ≠ first) (actual : c.beganAt p = some earlier) (ordered : earlier.tick < firstTime.tick) : Not (FirstDelegateInSolidumByCanon140p1 c first firstTime) := by
  intro earliest
  exact Nat.not_lt_of_ge (Nat.le_of_lt ordered) (earliest.2.2.2.2.2 p listed different earlier actual)
#print axioms worker1_c140p1_third_earlier_blocks_first
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c140p1_first_excludes_with_actual_earliest (c : MultipleDelegatesCase) first other firstTime (earliest : FirstDelegateInSolidumByCanon140p1 c first firstTime) (member : other ∈ c.delegates) (distinct : first ≠ other) (notImpeded : Not (c.impededAfterBeginning first firstTime c.assessmentAt)) (willing : Not (c.unwillingToContinue first firstTime c.assessmentAt)) : FirstDelegateExcludesByCanon140p1 c first other := willing_first_delegate_excludes_later_in_solidum_delegate c first other firstTime earliest member distinct notImpeded willing
#print axioms worker1_c140p1_first_excludes_with_actual_earliest
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c140p1_impediment_blocks_actual_exclusion (c : MultipleDelegatesCase) first other (impeded : ∀ time, c.beganAt first = some time → c.impededAfterBeginning first time c.assessmentAt) : Not (FirstDelegateExcludesByCanon140p1 c first other) := impeded_first_delegate_does_not_exclude_other c first other impeded
#print axioms worker1_c140p1_impediment_blocks_actual_exclusion

-- CIC:140:p2@reconciled
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c140p2_duty_before_meeting (c : CollegialDelegatesCase) (duty : CollegialRuleByCanon140p2 c) (kind : c.matterKind = .otherAffair) (noMeeting : c.otherAffair = none) : And (CollegialRuleByCanon140p2 c) (Not (Canon119ProcedureCompliesByCanon140p2 c)) := by
  refine ⟨duty,?_⟩
  intro complied
  rw [Canon119ProcedureCompliesByCanon140p2,kind] at complied
  obtain ⟨affair,selected,_,_⟩ := complied
  rw [noMeeting] at selected
  cases selected
#print axioms worker1_c140p2_duty_before_meeting
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c140p2_no_mandate_exception_actual_c119 (c : CollegialDelegatesCase) (complied : CollegialRuleCompliesByCanon140p2 c) (noException : Not (MandateChangesCollegialRuleByCanon140p2 c)) : Canon119ProcedureCompliesByCanon140p2 c := collegial_delegates_without_mandate_exception_need_canon119_decision c complied noException
#print axioms worker1_c140p2_no_mandate_exception_actual_c119
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c140p2_alternate_requires_performance (c : CollegialDelegatesCase) (none : ∀ witness, Not (c.alternativeObserved witness c.multiple.affair)) : Not (CollegialMandateAlternativeCompliesByCanon140p2 c) := by
  rintro ⟨w,_,_,observed⟩
  exact none w observed
#print axioms worker1_c140p2_alternate_requires_performance
open CanonLaw.Stage4.ConcurrentExecutiveAuthority CanonLaw.Stage4.CollegialVoting in
theorem worker1_c140p2_nonmember_roster_block (c : CollegialDelegatesCase) (m : CollegialMeeting) p (present : p ∈ m.membersToConvoke) (notAuthorized : ∀ d, d ∈ c.multiple.delegates → Not (c.delegateRepresentedBy d p)) : Not (MeetingRepresentsAllDelegatesByCanon140p2 c m) := by
  intro represented
  obtain ⟨d,member,representation⟩ := represented.2.2 p present
  exact notAuthorized d member representation
#print axioms worker1_c140p2_nonmember_roster_block

-- CIC:140:p3@reconciled
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c140p3_missing_survey_no_presumption (c : MultipleDelegatesCase) (_none : c.explicitlySpecifiedStyle = none) (unknown : Not c.grantTermsSurveyComplete) : Not (PresumedStyleByCanon140p3 c) := fun h => unknown h.1
#print axioms worker1_c140p3_missing_survey_no_presumption
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c140p3_established_unselected_collegial (c : MultipleDelegatesCase) (_none : c.explicitlySpecifiedStyle = none) (actual : c.establishedGrantStyle c.grant .collegial) : And (ApplicableDelegationStyleByCanon140p3 c .collegial) (Not (PresumedStyleByCanon140p3 c)) := ⟨Or.inl actual,fun presumed => presumed.2 actual⟩
#print axioms worker1_c140p3_established_unselected_collegial
open CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c140p3_reviewed_silence_default (c : MultipleDelegatesCase) (survey : c.grantTermsSurveyComplete) (noContrary : Not (c.establishedGrantStyle c.grant .collegial)) : ApplicableDelegationStyleByCanon140p3 c .inSolidum := silent_grant_presumes_in_solidum c ⟨survey,noContrary⟩
#print axioms worker1_c140p3_reviewed_silence_default

-- CIC:141:main@reconciled
open CanonLaw.Stage4.Governance in
theorem worker1_c141_future_grant_no_responsibility (g : SuccessiveGrant) (t : CanonLaw.Ontology.Instant) (future : t.tick < g.grantedAt.tick) : Not (eligibleAtCanon141 g t) := fun active => Nat.not_le_of_lt future active.1
#print axioms worker1_c141_future_grant_no_responsibility
open CanonLaw.Stage4.Governance in
theorem worker1_c141_expired_not_eligible (g : SuccessiveGrant) (t : CanonLaw.Ontology.Instant) (expired : g.mandate.finish.tick < t.tick) : Not (eligibleAtCanon141 g t) := fun active => Nat.not_le_of_lt expired active.2.2.1
#print axioms worker1_c141_expired_not_eligible
open CanonLaw.Stage4.Governance in
theorem worker1_c141_earliest_from_complete_order (c : SuccessiveDelegations) t chosen (selected : firstUnrevoked? c.grants t = some chosen) other (member : other ∈ c.grants) (eligible : eligibleAtCanon141 other t) : chosen.grantedAt.tick ≤ other.grantedAt.tick := first_unrevoked_is_earliest_eligible c.grants c.chronology t chosen selected other member eligible
#print axioms worker1_c141_earliest_from_complete_order
open CanonLaw.Stage4.Governance in
theorem worker1_c141_incomplete_roster_no_duty (c : SuccessiveDelegations) t p (unknown : c.grantRosterComplete = false) : Not (ResponsibleDelegateDutyByCanon141 c t p) := by
  intro duty
  have known := duty.1
  rw [unknown] at known
  cases known
#print axioms worker1_c141_incomplete_roster_no_duty

-- CIC:142:p1@reconciled
open CanonLaw.Stage4.DelegatedPowerCessation in
theorem worker1_c142p1_actual_completed_case_limit (c : DelegationCessationCase) limit (actual : c.actualCaseLimit c.grantAct c.mandate limit) (exhausted : limit ≤ c.completedCases.length) : CeasedByCanon142p1 c := .casesExhausted ⟨limit,actual,exhausted⟩
#print axioms worker1_c142p1_actual_completed_case_limit
open CanonLaw.Stage4.DelegatedPowerCessation in
theorem worker1_c142p1_future_notice_no_revocation (c : DelegationCessationCase) (future : ∀ notice revocation time, c.directlyNotified notice revocation c.grantAct c.mandate.grantor c.mandate.delegate time → c.observedAt.tick < time.tick) : Not (DirectRevocationByCanon142p1 c) := by
  rintro ⟨act,event,issued,notice,notified,_,_,_,_,_,direct,_,_,within⟩
  exact Nat.not_lt_of_ge within (future notice act notified direct)
#print axioms worker1_c142p1_future_notice_no_revocation
open CanonLaw.Stage4.DelegatedPowerCessation in
theorem worker1_c142p1_no_grantor_acceptance (c : DelegationCessationCase) (none : ∀ act event resignation accepted, Not (c.acceptedByGrantor act event resignation c.grantAct c.mandate.grantor accepted)) : Not (AcceptedResignationByCanon142p1 c) := by
  rintro ⟨resignation,_,_,_,_,act,event,accepted,_,_,_,_,_,_,_,_,acceptance,_,_,_,_⟩
  exact none act event resignation accepted acceptance
#print axioms worker1_c142p1_no_grantor_acceptance
open CanonLaw.Stage4.DelegatedPowerCessation in
theorem worker1_c142p1_no_attached_expiry_clause (c : DelegationCessationCase) (none : Not (c.attachedExpiryClause c.grantAct c.mandate)) : Not (GrantorExpiryWithClauseByCanon142p1 c) := fun h => none h.1
#print axioms worker1_c142p1_no_attached_expiry_clause

-- CIC:142:p2@reconciled
open CanonLaw.Stage4.DelegatedPowerCessation in
theorem worker1_c142p2_actual_inadvertent_internal_lapse (c : LateInternalActCase) (internal : c.internalForumOnly c.action) (inadvertent : c.inadvertentlyPlacedAfterTerm c.action c.cessation.mandate.delegate c.term c.actTime) (fromGrant : c.exercisedFrom c.action c.cessation.grantAct c.cessation.mandate) (matter : c.cessation.mandate.coversMatter c.action) (survey : c.affectedScopeReviewed) (persons : ∀ p, c.actuallyAffected c.action p → c.cessation.mandate.coversPerson p) (otherwise : OtherCessationExcludedByCanon142p2 c) : ValidByCanon142p2 c := inadvertent_internal_forum_act_remains_valid_after_expiry c internal inadvertent fromGrant matter survey persons otherwise
#print axioms worker1_c142p2_actual_inadvertent_internal_lapse
open CanonLaw.Stage4.DelegatedPowerCessation in
theorem worker1_c142p2_actual_revocation_not_cured (c : LateInternalActCase) (revoked : DirectRevocationByCanon142p1 c.cessation) : Not (ValidByCanon142p2 c) := fun valid => valid.2.2.2.2.2.2.2.2.2.2.1 revoked
#print axioms worker1_c142p2_actual_revocation_not_cured
open CanonLaw.Stage4.DelegatedPowerCessation in
theorem worker1_c142p2_external_forum_no_exception (c : LateInternalActCase) (externalOrMixed : Not (c.internalForumOnly c.action)) : Not (ValidByCanon142p2 c) := fun h => externalOrMixed h.1
#print axioms worker1_c142p2_external_forum_no_exception
open CanonLaw.Stage4.DelegatedPowerCessation in
theorem worker1_c142p2_actual_scope_excess_not_cured (c : LateInternalActCase) p (affected : c.actuallyAffected c.action p) (outside : Not (c.cessation.mandate.coversPerson p)) : Not (ValidByCanon142p2 c) := fun h => outside (h.2.2.2.2.2.1 p affected)
#print axioms worker1_c142p2_actual_scope_excess_not_cured
