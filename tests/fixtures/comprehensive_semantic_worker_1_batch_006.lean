import CanonLaw.Stage4.CanonicalOfficeProvision
import CanonLaw.Stage4.ElectionBasics
import CanonLaw.Stage4.ElectionConvocation
import CanonLaw.Stage4.GroupPresentationAftermath
import CanonLaw.Stage4.GroupPresentationAlternativeRule
import CanonLaw.Stage4.GroupPresentationCompromise
import CanonLaw.Stage4.GroupPresentationElection
import CanonLaw.Stage4.GroupPresentationRoutes
import CanonLaw.Stage4.OfficeAuthorityAndPossession
import CanonLaw.Stage4.OfficeCompatibilityAndVacancy
import CanonLaw.Stage4.OfficeSuitability
import CanonLaw.Stage4.OrdinaryPowerContinuity
import CanonLaw.Stage4.PresentationAndElectionTime
import CanonLaw.Stage4.PresentationFailure
import CanonLaw.Stage4.SimpleOfficeNorms
import CanonLaw.Stage4.SubstitutedOfficeProvision
import CanonLaw.Stage4.SuppliedExecutivePower

-- CIC:143:p1@reconciled
open CanonLaw.Ontology CanonLaw.Stage4.OrdinaryPowerContinuity in
theorem worker1_c143p1_actual_loss_at_assessment
    (c : OrdinaryPowerCase) event
    (occurred : c.facts.facts.eventOccurred event c.assessment)
    (lost : c.actualLossOfOffice event c.holder c.office c.officeTenure) :
    CeasedByCanon143p1 c :=
  ⟨event,c.assessment,occurred,c.commencedByAssessment,Nat.le_refl _,lost⟩
#print axioms worker1_c143p1_actual_loss_at_assessment

open CanonLaw.Stage4.OrdinaryPowerContinuity in
theorem worker1_c143p1_prior_loss_does_not_end_new_power
    (c : OrdinaryPowerCase)
    (old : ∀ event time, c.facts.facts.eventOccurred event time →
      c.actualLossOfOffice event c.holder c.office c.officeTenure →
      time.tick < c.commencedAt.tick) :
    ¬ CeasedByCanon143p1 c :=
  earlier_office_loss_does_not_end_later_ordinary_power c old
#print axioms worker1_c143p1_prior_loss_does_not_end_new_power

open CanonLaw.Stage4.OrdinaryPowerContinuity in
theorem worker1_c143p1_no_loss_of_same_tenure
    (c : OrdinaryPowerCase)
    (noLoss : ∀ event, ¬ c.actualLossOfOffice event c.holder c.office c.officeTenure) :
    ¬ CeasedByCanon143p1 c :=
  fun ⟨event,_,_,_,_,loss⟩ => noLoss event loss
#print axioms worker1_c143p1_no_loss_of_same_tenure

open CanonLaw.Stage4.OrdinaryPowerContinuity in
theorem worker1_c143p1_future_loss_does_not_end_power_yet
    (c : OrdinaryPowerCase)
    (future : ∀ event time, c.facts.facts.eventOccurred event time →
      c.actualLossOfOffice event c.holder c.office c.officeTenure →
      c.assessment.tick < time.tick) :
    ¬ CeasedByCanon143p1 c := by
  rintro ⟨event,time,occurred,_,before,loss⟩
  exact (Nat.not_lt_of_ge before) (future event time occurred loss)
#print axioms worker1_c143p1_future_loss_does_not_end_power_yet

-- CIC:143:p2@reconciled
open CanonLaw.Ontology CanonLaw.Stage4.OrdinaryPowerContinuity in
theorem worker1_c143p2_legitimate_other_appellant_at_boundary
    (c : OrdinaryPowerChallengeCase)
    (_otherAppellant : c.challenger ≠ .physical c.power.holder)
    (legitimate : c.legitimate c.challenge c.challengeKind c.challenger)
    (atAssessment : c.challengeEvent.occurredAt = c.power.assessment)
    (pending : c.challengeStillPending c.challenge c.power.assessment)
    (survey : c.surveyComplete)
    (noException : ¬ SuspensionExceptionByCanon143p2 c) :
    DefaultSuspensionByCanon143p2 c :=
  legitimate_appeal_without_exception_suspends_ordinary_power c legitimate
    (by rw [atAssessment]; exact Nat.le_refl _) pending survey noException
#print axioms worker1_c143p2_legitimate_other_appellant_at_boundary

open CanonLaw.Stage4.OrdinaryPowerContinuity in
theorem worker1_c143p2_future_challenge_no_default_suspension
    (c : OrdinaryPowerChallengeCase)
    (future : c.power.assessment.tick < c.challengeEvent.occurredAt.tick) :
    ¬ DefaultSuspensionByCanon143p2 c :=
  fun suspended => (Nat.not_lt_of_ge suspended.2.1) future
#print axioms worker1_c143p2_future_challenge_no_default_suspension

open CanonLaw.Stage4.OrdinaryPowerContinuity in
theorem worker1_c143p2_resolved_challenge_no_default_suspension
    (c : OrdinaryPowerChallengeCase)
    (resolved : ¬ c.challengeStillPending c.challenge c.power.assessment) :
    ¬ DefaultSuspensionByCanon143p2 c :=
  fun suspended => resolved suspended.2.2.1
#print axioms worker1_c143p2_resolved_challenge_no_default_suspension

open CanonLaw.Stage4.OrdinaryPowerContinuity in
theorem worker1_c143p2_unselected_applicable_exception
    (c : OrdinaryPowerChallengeCase) (_unselected : c.lawException = none)
    law (applies : c.applicableException law c.challenge c.power.power c.power.assessment)
    (excepts : c.exceptsSuspension law c.challenge c.power.power) :
    ¬ DefaultSuspensionByCanon143p2 c :=
  identified_exception_blocks_default_suspension c law applies excepts
#print axioms worker1_c143p2_unselected_applicable_exception

open CanonLaw.Stage4.OrdinaryPowerContinuity in
theorem worker1_c143p2_incomplete_exception_review
    (c : OrdinaryPowerChallengeCase) (unknown : ¬ c.surveyComplete) :
    ¬ DefaultSuspensionByCanon143p2 c :=
  fun suspended => unknown suspended.2.2.2.1
#print axioms worker1_c143p2_incomplete_exception_review

-- CIC:144:p1@reconciled
open CanonLaw.Stage4.SuppliedExecutivePower in
theorem worker1_c144p1_actual_common_error_both_forums
    (c : SupplyCase) (q : SupplyQuestionId)
    (executive : c.target = .executivePower)
    (concerns : c.concernsCompetenceForAct q .fact c.target c.action c.actor c.jurisdiction c.actionTime)
    (actual : c.actualCommunityError q .fact c.action c.actor c.jurisdiction c.actionTime) :
    ExecutivePowerSuppliedByCanon144p1 c .external ∧
      ExecutivePowerSuppliedByCanon144p1 c .internal :=
  factual_common_error_supplies_both_forums c q executive ⟨concerns,Or.inl actual⟩
#print axioms worker1_c144p1_actual_common_error_both_forums

open CanonLaw.Stage4.SuppliedExecutivePower in
theorem worker1_c144p1_virtual_common_error_inclusive_reading
    (c : SupplyCase) (q : SupplyQuestionId)
    (executive : c.target = .executivePower)
    (concerns : c.concernsCompetenceForAct q .law c.target c.action c.actor c.jurisdiction c.actionTime)
    (reading : c.commonErrorReading = .actualOrVirtualCommunityError)
    (basis : c.objectiveBasisAptForCommunityError q .law c.action c.actor c.jurisdiction c.actionTime)
    (_noActual : ¬ c.actualCommunityError q .law c.action c.actor c.jurisdiction c.actionTime) :
    ExecutivePowerSuppliedByCanon144p1 c .external :=
  ⟨executive,.commonError q .law ⟨concerns,Or.inr ⟨reading,basis⟩⟩⟩
#print axioms worker1_c144p1_virtual_common_error_inclusive_reading

open CanonLaw.Stage4.SuppliedExecutivePower in
theorem worker1_c144p1_virtual_basis_alone_strict_reading
    (c : SupplyCase) (q : SupplyQuestionId)
    (reading : c.commonErrorReading = .actualCommunityErrorOnly)
    (_basis : c.objectiveBasisAptForCommunityError q .law c.action c.actor c.jurisdiction c.actionTime)
    (noActual : ¬ c.actualCommunityError q .law c.action c.actor c.jurisdiction c.actionTime) :
    ¬ CommonErrorByCanon144 c q .law := by
  intro h
  rcases h.2 with actual | ⟨inclusive,_⟩
  · exact noActual actual
  · rw [reading] at inclusive
    cases inclusive
#print axioms worker1_c144p1_virtual_basis_alone_strict_reading

open CanonLaw.Stage4.SuppliedExecutivePower in
theorem worker1_c144p1_same_question_doubt_suffices
    (c : SupplyCase) (q : SupplyQuestionId) (kind : ErrorKind)
    (executive : c.target = .executivePower)
    (concerns : c.concernsCompetenceForAct q kind c.target c.action c.actor c.jurisdiction c.actionTime)
    (positive : c.positiveDoubt q kind c.action c.actor c.jurisdiction c.actionTime)
    (probable : c.probableDoubt q kind c.action c.actor c.jurisdiction c.actionTime) :
    ExecutivePowerSuppliedByCanon144p1 c .internal :=
  ⟨executive,.probablePositiveDoubt q kind ⟨concerns,positive,probable⟩⟩
#print axioms worker1_c144p1_same_question_doubt_suffices

open CanonLaw.Stage4.SuppliedExecutivePower in
theorem worker1_c144p1_noncoincident_doubts_cannot_supply
    (c : SupplyCase) (forum : Forum)
    (noError : ∀ q kind, ¬ CommonErrorByCanon144 c q kind)
    (disjoint : ∀ q kind, c.positiveDoubt q kind c.action c.actor c.jurisdiction c.actionTime →
      ¬ c.probableDoubt q kind c.action c.actor c.jurisdiction c.actionTime) :
    ¬ ExecutivePowerSuppliedByCanon144p1 c forum := by
  intro supplied
  cases supplied.2 with
  | commonError q kind error => exact noError q kind error
  | probablePositiveDoubt q kind doubt => exact disjoint q kind doubt.2.1 doubt.2.2
#print axioms worker1_c144p1_noncoincident_doubts_cannot_supply

-- CIC:144:p2@reconciled
open CanonLaw.Stage4.SuppliedExecutivePower in
theorem worker1_c144p2_each_listed_faculty_scoped_both_forums
    (c : SupplyCase) (faculty : Faculty)
    (target : c.target = .specifiedFaculty faculty)
    (ground : SupplyGroundByCanon144 c) :
    FacultySuppliedByCanon144p2 c .external faculty ∧
      FacultySuppliedByCanon144p2 c .internal faculty :=
  specified_faculty_uses_same_supply_ground c faculty target ground
#print axioms worker1_c144p2_each_listed_faculty_scoped_both_forums

open CanonLaw.Stage4.SuppliedExecutivePower in
theorem worker1_c144p2_c966_ground_cannot_supply_marriage_faculty
    (c : SupplyCase) (forum : Forum)
    (target : c.target = .specifiedFaculty .canon966)
    (_ground : SupplyGroundByCanon144 c) :
    ¬ FacultySuppliedByCanon144p2 c forum .canon1111p1 := by
  apply different_faculty_not_supplied_by_this_case
  intro wrong
  rw [target] at wrong
  cases wrong
#print axioms worker1_c144p2_c966_ground_cannot_supply_marriage_faculty

open CanonLaw.Stage4.SuppliedExecutivePower in
theorem worker1_c144p2_executive_ground_not_automatic_faculty
    (c : SupplyCase) (forum : Forum) (faculty : Faculty)
    (executive : ExecutivePowerSuppliedByCanon144p1 c forum) :
    ¬ FacultySuppliedByCanon144p2 c forum faculty := by
  apply different_faculty_not_supplied_by_this_case
  intro wrong
  rw [executive.1] at wrong
  cases wrong
#print axioms worker1_c144p2_executive_ground_not_automatic_faculty

open CanonLaw.Stage4.SuppliedExecutivePower in
theorem worker1_c144p2_no_same_ground_no_faculty
    (c : SupplyCase) (forum : Forum) (faculty : Faculty)
    (_target : c.target = .specifiedFaculty faculty)
    (noGround : ¬ SupplyGroundByCanon144 c) :
    ¬ FacultySuppliedByCanon144p2 c forum faculty :=
  fun supplied => noGround supplied.2
#print axioms worker1_c144p2_no_same_ground_no_faculty

open CanonLaw.Stage4.SuppliedExecutivePower in
theorem worker1_c144p2_listed_canons_are_exactly_four (faculty : Faculty) :
    faculty = .canon882 ∨ faculty = .canon883 ∨ faculty = .canon966 ∨
    faculty = .canon1111p1 := by
  cases faculty <;> simp
#print axioms worker1_c144p2_listed_canons_are_exactly_four

-- CIC:145:p1@reconciled
open CanonLaw.Ontology CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c145p1_ecclesiastical_decree_constitutes_office
    (c : OfficeConstitutionCase) (decree : ActId)
    (constituted : c.constitutes (.ecclesiasticalDecree decree) c.office.identity)
    (stable : c.stableConstitution (.ecclesiasticalDecree decree) c.office.identity)
    (spiritual : c.spiritualPurposeOf c.office.identity) :
    IsOfficeByCanon145p1 c :=
  stable_spiritual_function_from_identified_ordinance_is_office c _ constituted stable spiritual
#print axioms worker1_c145p1_ecclesiastical_decree_constitutes_office

open CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c145p1_distinct_sources_cannot_combine
    (c : OfficeConstitutionCase)
    (temporary : ∀ source, c.constitutes source c.office.identity →
      ¬ c.stableConstitution source c.office.identity) :
    ¬ IsOfficeByCanon145p1 c := by
  rintro ⟨⟨source,constituted,stable⟩,_⟩
  exact temporary source constituted stable
#print axioms worker1_c145p1_distinct_sources_cannot_combine

open CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c145p1_missing_spiritual_purpose
    (c : OfficeConstitutionCase) (noSpiritual : ¬ c.spiritualPurposeOf c.office.identity) :
    ¬ IsOfficeByCanon145p1 c := fun office => noSpiritual office.2
#print axioms worker1_c145p1_missing_spiritual_purpose

-- CIC:145:p2@reconciled
open CanonLaw.Ontology CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c145p2_unselected_constituting_law_right
    (c : OfficeNormCase) (law : VersionId) right
    (_unselected : c.source ≠ .constitutingLaw law)
    (constitutes : c.lawConstitutes law c.office.identity)
    (defined : c.definesRight (.constitutingLaw law) c.office.identity right) :
    ProperOfficeRightByCanon145p2 c right := ⟨.constitutingLaw law,constitutes,defined⟩
#print axioms worker1_c145p2_unselected_constituting_law_right

open CanonLaw.Ontology CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c145p2_same_decree_constitutes_and_confers_obligation
    (c : OfficeNormCase) (decree : ActId) event time issuer recipient obligation
    (actEvent : c.facts.actEvent decree = some event)
    (occurred : c.facts.facts.eventOccurred event time)
    (actualIssuer : c.facts.facts.participant decree issuer .actor)
    (constituted : c.decreeConstitutes decree c.office.identity time)
    (conferred : c.decreeConfers decree c.office.identity recipient time)
    (competent : c.competentDecreeIssuer issuer decree c.office.identity time)
    (defined : c.definesObligation (.constitutingAndConferringDecree decree) c.office.identity obligation) :
    ProperOfficeObligationByCanon145p2 c obligation :=
  ⟨.constitutingAndConferringDecree decree,
    ⟨event,time,issuer,recipient,actEvent,occurred,actualIssuer,constituted,conferred,competent⟩,defined⟩
#print axioms worker1_c145p2_same_decree_constitutes_and_confers_obligation

open CanonLaw.Ontology CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c145p2_different_time_not_simultaneous_decree
    (c : OfficeNormCase) (decree : ActId)
    (noncoincident : ∀ time, c.decreeConstitutes decree c.office.identity time →
      ∀ recipient, ¬ c.decreeConfers decree c.office.identity recipient time) :
    ¬ SourcePermittedByCanon145p2 c (.constitutingAndConferringDecree decree) := by
  rintro ⟨event,time,issuer,recipient,_,_,_,constituted,conferred,_⟩
  exact noncoincident time constituted recipient conferred
#print axioms worker1_c145p2_different_time_not_simultaneous_decree

-- CIC:146:main@reconciled
open CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c146_complete_route_without_actual_provision_insufficient
    (c : ProvisionEvents) (_route : CompletedRouteByCanon147 c)
    (none : ¬ CanonicalProvisionByCanon146 c) :
    ¬ Canon146AcquisitionPrerequisites c :=
  no_identified_canonical_provision_blocks_canon146 c none
#print axioms worker1_c146_complete_route_without_actual_provision_insufficient

open CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c146_generic_unsuitability_not_local_automatic_invalidation
    (c : ProvisionEvents) (_notSuitable : ¬ c.provision.candidateSuitable)
    (route : CompletedRouteByCanon147 c)
    (provision : CanonicalProvisionByCanon146 c) :
    Canon146AcquisitionPrerequisites c := ⟨route,provision⟩
#print axioms worker1_c146_generic_unsuitability_not_local_automatic_invalidation

open CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c146_future_provision_cannot_support_present_acquisition
    (c : ProvisionEvents)
    (future : ∀ time, c.occurredAt c.provisionAct time →
      c.assessment.tick < time.tick) :
    ¬ Canon146AcquisitionPrerequisites c := by
  intro gate
  obtain ⟨time,occurred,before,_⟩ := gate.2
  exact (Nat.not_lt_of_ge before) (future time occurred)
#print axioms worker1_c146_future_provision_cannot_support_present_acquisition

-- CIC:147:main@reconciled
open CanonLaw.Ontology CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c147_free_conferral_same_actual_provision
    (c : ProvisionEvents) time (route : c.provision.route = .freeConferral)
    (confers : c.freeConferral c.provisionAct c.provision.office.identity c.provision.candidate)
    (competent : c.competentProvisionAt time) (occurred : c.occurredAt c.provisionAct time)
    (before : time.tick ≤ c.assessment.tick) :
    CompletedRouteByCanon147 c := .freeConferral time route confers competent occurred before
#print axioms worker1_c147_free_conferral_same_actual_provision

open CanonLaw.Ontology CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c147_presentation_institution_link
    (c : ProvisionEvents) present presentTime institutionTime
    (route : c.provision.route = .presentationAndInstallation)
    (presented : c.presentation present c.provision.office.identity c.provision.candidate)
    (instituted : c.institution c.provisionAct present c.provision.office.identity c.provision.candidate)
    (competent : c.competentProvisionAt institutionTime)
    (prior : c.priorActAt present presentTime institutionTime)
    (occurred : c.occurredAt c.provisionAct institutionTime)
    (before : institutionTime.tick ≤ c.assessment.tick) :
    CompletedRouteByCanon147 c :=
  .presentationInstitution present presentTime institutionTime route presented instituted competent prior occurred before
#print axioms worker1_c147_presentation_institution_link

open CanonLaw.Ontology CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c147_election_confirmation_same_election
    (c : ProvisionEvents) elect electTime confirmTime
    (route : c.provision.route = .electionAndConfirmation)
    (elected : c.election elect c.provision.office.identity c.provision.candidate)
    (confirmed : c.confirmation c.provisionAct elect c.provision.office.identity c.provision.candidate)
    (competent : c.competentProvisionAt confirmTime)
    (prior : c.priorActAt elect electTime confirmTime)
    (occurred : c.occurredAt c.provisionAct confirmTime)
    (before : confirmTime.tick ≤ c.assessment.tick) :
    CompletedRouteByCanon147 c :=
  .electionConfirmation elect electTime confirmTime route elected confirmed competent prior occurred before
#print axioms worker1_c147_election_confirmation_same_election

open CanonLaw.Ontology CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c147_postulation_admission_same_postulation
    (c : ProvisionEvents) postulate postulateTime admitTime
    (route : c.provision.route = .postulationAndAdmission)
    (postulated : c.postulation postulate c.provision.office.identity c.provision.candidate)
    (admitted : c.admission c.provisionAct postulate c.provision.office.identity c.provision.candidate)
    (competent : c.competentProvisionAt admitTime)
    (prior : c.priorActAt postulate postulateTime admitTime)
    (occurred : c.occurredAt c.provisionAct admitTime)
    (before : admitTime.tick ≤ c.assessment.tick) :
    CompletedRouteByCanon147 c :=
  .postulationAdmission postulate postulateTime admitTime route postulated admitted competent prior occurred before
#print axioms worker1_c147_postulation_admission_same_postulation

open CanonLaw.Ontology CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c147_simple_election_actual_acceptance
    (c : ProvisionEvents) elect electTime acceptTime
    (route : c.provision.route = .simpleElectionAndAcceptance)
    (noConfirmation : c.noConfirmationRequired elect electTime)
    (elected : c.election elect c.provision.office.identity c.provision.candidate)
    (accepted : c.acceptance c.provisionAct elect c.provision.office.identity c.provision.candidate)
    (actor : c.facts.facts.participant c.provisionAct (.physical c.provision.candidate) .actor)
    (prior : c.priorActAt elect electTime acceptTime)
    (occurred : c.occurredAt c.provisionAct acceptTime)
    (before : acceptTime.tick ≤ c.assessment.tick) :
    CompletedRouteByCanon147 c :=
  identified_simple_election_and_acceptance_completes_canon147_route
    c elect electTime acceptTime route noConfirmation elected accepted actor prior occurred before
#print axioms worker1_c147_simple_election_actual_acceptance

open CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c147_confirmation_required_blocks_simple_election
    (c : ProvisionEvents) (route : c.provision.route = .simpleElectionAndAcceptance)
    (requires : ∀ elect time, c.confirmationRequired elect c.provision.office.identity time) :
    ¬ CompletedRouteByCanon147 c := by
  intro completed
  cases completed with
  | freeConferral _ other _ _ _ _ => cases (route.symm.trans other)
  | presentationInstitution _ _ _ other _ _ _ _ _ _ => cases (route.symm.trans other)
  | electionConfirmation _ _ _ other _ _ _ _ _ _ => cases (route.symm.trans other)
  | postulationAdmission _ _ _ other _ _ _ _ _ _ => cases (route.symm.trans other)
  | simpleElectionAcceptance elect time _ _ noConfirmation _ _ _ _ _ _ =>
    exact noConfirmation.2 (requires elect time)
#print axioms worker1_c147_confirmation_required_blocks_simple_election

open CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c147_no_prior_same_presentation_blocks_institution
    (c : ProvisionEvents) (route : c.provision.route = .presentationAndInstallation)
    (none : ∀ present, ¬ c.institution c.provisionAct present c.provision.office.identity c.provision.candidate) :
    ¬ CompletedRouteByCanon147 c := by
  intro completed
  cases completed with
  | freeConferral _ other _ _ _ _ => cases (route.symm.trans other)
  | presentationInstitution present _ _ _ _ instituted _ _ _ _ => exact none present instituted
  | electionConfirmation _ _ _ other _ _ _ _ _ _ => cases (route.symm.trans other)
  | postulationAdmission _ _ _ other _ _ _ _ _ _ => cases (route.symm.trans other)
  | simpleElectionAcceptance _ _ _ other _ _ _ _ _ _ _ => cases (route.symm.trans other)
#print axioms worker1_c147_no_prior_same_presentation_blocks_institution

open CanonLaw.Stage4.CanonicalOfficeProvision in
theorem worker1_c147_future_final_provision_no_completed_route
    (c : ProvisionEvents) (future : ∀ time, c.occurredAt c.provisionAct time →
      c.assessment.tick < time.tick) :
    ¬ CompletedRouteByCanon147 c := by
  intro completed
  obtain ⟨time,occurred,before⟩ := completed_route_identifies_actual_provision_event c completed
  exact (Nat.not_lt_of_ge before) (future time occurred)
#print axioms worker1_c147_future_final_provision_no_completed_route

-- CIC:148:main@reconciled
open CanonLaw.Stage4.OfficeAuthorityAndPossession in
theorem worker1_c148_structural_competence_before_actual_provision
    (c : OfficeStructuralAuthority)
    (erect : c.mayErect c.provision.authority c.provision.office.identity c.assessment)
    (change : c.mayChange c.provision.authority c.provision.office.identity c.assessment)
    (suppress : c.maySuppress c.provision.authority c.provision.office.identity c.assessment)
    (survey : c.exceptionSurveyComplete) (none : ¬ HasCanon148Exception c) :
    CompetentToProvideByCanon148 c :=
  structural_authority_without_exception_may_provide c erect change suppress survey none
#print axioms worker1_c148_structural_competence_before_actual_provision

open CanonLaw.Stage4.OfficeAuthorityAndPossession in
theorem worker1_c148_actual_unselected_law_blocks_default
    (c : OfficeStructuralAuthority) (_unselected : c.selectedException = none) witness
    (applies : c.applicableProvisionLaw witness c.proposedProvision c.provision.authority
      c.provision.office.identity c.assessment)
    (otherwise : c.establishesOtherwise witness c.proposedProvision c.provision.authority c.provision.office.identity) :
    ¬ CompetentToProvideByCanon148 c :=
  applicable_other_provision_blocks_canon148_default c ⟨witness,applies,otherwise⟩
#print axioms worker1_c148_actual_unselected_law_blocks_default

open CanonLaw.Stage4.OfficeAuthorityAndPossession in
theorem worker1_c148_no_suppression_authority_no_default
    (c : OfficeStructuralAuthority)
    (noSuppress : ¬ c.maySuppress c.provision.authority c.provision.office.identity c.assessment) :
    ¬ CompetentToProvideByCanon148 c := by
  intro route
  cases route with
  | structuralAuthority _ _ suppress _ _ => exact noSuppress suppress
#print axioms worker1_c148_no_suppression_authority_no_default

-- CIC:149:p1@reconciled
open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p1_communion_and_complete_applicable_qualities
    (c : SuitabilityCase)
    (communion : c.inChurchCommunion c.provision.candidate c.assessmentTime)
    (complete : c.qualitySurveyComplete)
    (possessed : ∀ source quality, ApplicableQualityRequirement c source quality →
      c.possessesQuality c.provision.candidate quality c.assessmentTime) :
    PromotableByCanon149p1 c := ⟨communion,⟨complete,possessed⟩⟩
#print axioms worker1_c149p1_communion_and_complete_applicable_qualities

open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p1_missing_applicable_quality_blocks_promotion
    (c : SuitabilityCase) source quality
    (required : ApplicableQualityRequirement c source quality)
    (missing : ¬ c.possessesQuality c.provision.candidate quality c.assessmentTime) :
    ¬ PromotableByCanon149p1 c :=
  fun promotable => missing (promotable.2.2 source quality required)
#print axioms worker1_c149p1_missing_applicable_quality_blocks_promotion

open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p1_incomplete_requirements_survey_no_positive_gate
    (c : SuitabilityCase) (incomplete : ¬ c.qualitySurveyComplete) :
    ¬ PromotableByCanon149p1 c :=
  fun promotable => incomplete promotable.2.1
#print axioms worker1_c149p1_incomplete_requirements_survey_no_positive_gate

open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p1_inapplicable_source_not_quality_requirement
    (c : SuitabilityCase) source quality
    (notApplicable : ¬ c.sourceApplicable source c.provisionAct c.provision.office.identity c.assessmentTime)
    (_required : c.requiredQuality source c.provision.office.identity quality) :
    ¬ ApplicableQualityRequirement c source quality :=
  fun requirement => notApplicable requirement.1
#print axioms worker1_c149p1_inapplicable_source_not_quality_requirement

-- CIC:149:p2@reconciled
open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p2_actual_express_defect_invalid
    (c : SuitabilityCase) source quality
    (actual : ActualProvisionByCanon149 c)
    (required : ApplicableQualityRequirement c source quality)
    (express : c.expresslyRequiredForValidity source c.provision.office.identity quality)
    (absent : ¬ c.possessesQuality c.provision.candidate quality c.assessmentTime) :
    InvalidForExpressQualityDefectByCanon149p2 c :=
  missing_expressly_validity_required_quality_invalidates c source quality actual required express absent
#print axioms worker1_c149p2_actual_express_defect_invalid

open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p2_nonexpress_defect_actual_provision_rescindable
    (c : SuitabilityCase) (actual : ActualProvisionByCanon149 c)
    (defect : NonexpressQualityDefect c) (survey : c.qualitySurveyComplete)
    (validitySurvey : c.validityRequirementSurveyComplete)
    (noExpress : ¬ ExpressValidityDefect c) :
    ValidAgainstNonexpressQualityDefectByCanon149p2 c ∧ RescindableForNonexpressDefectByCanon149p2 c :=
  nonexpress_defect_is_valid_against_this_defect_but_rescindable
    c actual defect survey validitySurvey noExpress
#print axioms worker1_c149p2_nonexpress_defect_actual_provision_rescindable

open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p2_invalidity_needs_actual_provision
    (c : SuitabilityCase) (noProvision : ¬ ActualProvisionByCanon149 c) :
    ¬ InvalidForExpressQualityDefectByCanon149p2 c := by
  intro invalid
  cases invalid with
  | express actual _ => exact noProvision actual
#print axioms worker1_c149p2_invalidity_needs_actual_provision

open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p2_incomplete_validity_survey_no_rescindable_conclusion
    (c : SuitabilityCase) (unknown : ¬ c.validityRequirementSurveyComplete) :
    ¬ RescindableForNonexpressDefectByCanon149p2 c :=
  fun rescindable => unknown rescindable.2.2.2.1
#print axioms worker1_c149p2_incomplete_validity_survey_no_rescindable_conclusion

open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p2_no_actual_rescission_does_not_negate_eligibility
    (c : RescissionCase) (eligible : RescindableForNonexpressDefectByCanon149p2 c.suitability)
    (noDecision : ¬ ActualRescissionDecision c) :
    RescindableForNonexpressDefectByCanon149p2 c.suitability ∧ ¬ RescissionRouteByCanon149p2 c := by
  refine ⟨eligible,?_⟩
  intro route
  cases route with
  | competentDecree _ actual _ => exact noDecision actual
  | tribunalSentence _ actual _ => exact noDecision actual
#print axioms worker1_c149p2_no_actual_rescission_does_not_negate_eligibility

open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p2_actual_same_provision_tribunal_sentence
    (c : RescissionCase) (eligible : RescindableForNonexpressDefectByCanon149p2 c.suitability)
    (actual : ActualRescissionDecision c)
    (sentence : c.administrativeTribunalSentenceRescinds c.decision c.suitability.provisionAct
      c.decisionActor c.suitability.provision.office.identity c.suitability.provision.candidate c.decisionTime) :
    RescissionRouteByCanon149p2 c :=
  .tribunalSentence eligible actual sentence
#print axioms worker1_c149p2_actual_same_provision_tribunal_sentence

-- CIC:149:p3@reconciled
open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p3_simoniacal_actual_provision_despite_qualities
    (c : SuitabilityCase) (actual : ActualProvisionByCanon149 c)
    (simony : c.simonyInProvision c.provisionAct c.provision.office.identity c.provision.candidate c.assessmentTime)
    (qualities : AllRequiredQualitiesPresent c) :
    InvalidForSimonyByCanon149p3 c :=
  simoniacal_provision_invalid_independently_of_qualities c actual simony qualities
#print axioms worker1_c149p3_simoniacal_actual_provision_despite_qualities

open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p3_unperformed_provision_no_actual_invalidity
    (c : SuitabilityCase) (notActual : ¬ ActualProvisionByCanon149 c) :
    ¬ InvalidForSimonyByCanon149p3 c := by
  intro invalid
  cases invalid with
  | simony actual _ => exact notActual actual
#print axioms worker1_c149p3_unperformed_provision_no_actual_invalidity

open CanonLaw.Stage4.OfficeSuitability in
theorem worker1_c149p3_missing_same_provision_simony
    (c : SuitabilityCase)
    (notSimoniacal : ¬ c.simonyInProvision c.provisionAct c.provision.office.identity c.provision.candidate c.assessmentTime) :
    ¬ InvalidForSimonyByCanon149p3 c := by
  intro invalid
  cases invalid with
  | simony _ simony => exact notSimoniacal simony
#print axioms worker1_c149p3_missing_same_provision_simony

-- CIC:150:main@reconciled
open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c150_prospective_bar_without_actual_conferral
    (c : ConferralCase)
    (care : c.fullCareOfSouls c.provision.office.identity c.instant)
    (required : c.priestlyExerciseRequiredForCare c.provision.office.identity c.instant)
    (unordained : ¬ c.priestAt c.provision.candidate c.instant)
    (notActual : ¬ ActualConferralByCanon150 c) :
    CannotValidlyConferByCanon150 c ∧ ¬ InvalidByCanon150 c := by
  refine ⟨⟨care,required,unordained⟩,?_⟩
  intro invalid
  cases invalid with
  | unordained actual _ => exact notActual actual
#print axioms worker1_c150_prospective_bar_without_actual_conferral

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c150_actual_conferral_unordained_both_requirements
    (c : ConferralCase) (actual : ActualConferralByCanon150 c)
    (care : c.fullCareOfSouls c.provision.office.identity c.instant)
    (required : c.priestlyExerciseRequiredForCare c.provision.office.identity c.instant)
    (unordained : ¬ c.priestAt c.provision.candidate c.instant) :
    InvalidByCanon150 c := canon150_excludes_unordained c actual care required unordained
#print axioms worker1_c150_actual_conferral_unordained_both_requirements

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c150_full_care_without_necessary_priestly_exercise
    (c : ConferralCase) (_care : c.fullCareOfSouls c.provision.office.identity c.instant)
    (noNeed : ¬ c.priestlyExerciseRequiredForCare c.provision.office.identity c.instant) :
    ¬ CannotValidlyConferByCanon150 c := fun barred => noNeed barred.2.1
#print axioms worker1_c150_full_care_without_necessary_priestly_exercise

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c150_priest_at_conferral_no_local_bar
    (c : ConferralCase) (ordained : c.priestAt c.provision.candidate c.instant) :
    ¬ InvalidByCanon150 c := canon150_no_invalidation_for_priest c ordained
#print axioms worker1_c150_priest_at_conferral_no_local_bar

-- CIC:151:main@reconciled
open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c151_unjustified_elapsed_deferral
    (c : SoulCareVacancy) time (care : Canon151Duty c)
    (delay : Canon151Deferred c time)
    (none : ¬ c.graveCauseJustifiesDelay c.authority c.office c.vacancy.id time) :
    ¬ Canon151DutySatisfied c :=
  canon151_unjustified_delay_violates_duty c time care delay none
#print axioms worker1_c151_unjustified_elapsed_deferral

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c151_actual_same_vacancy_filled_at_feasible_instant
    (c : SoulCareVacancy) time
    (filled : ActualProvisionByCanon151 c time) :
    ¬ Canon151Deferred c time :=
  canon151_at_first_feasible_instant_not_delayed c time filled
#print axioms worker1_c151_actual_same_vacancy_filled_at_feasible_instant

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c151_assessment_instant_not_elapsed_delay
    (c : SoulCareVacancy) : ¬ Canon151Deferred c c.assessmentTime :=
  fun delay => (Nat.lt_irrefl _) delay.2.1
#print axioms worker1_c151_assessment_instant_not_elapsed_delay

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c151_complete_review_and_all_delays_grave_cause
    (c : SoulCareVacancy) (complete : c.deferralSurveyComplete)
    (causes : ∀ time, Canon151Deferred c time →
      c.graveCauseJustifiesDelay c.authority c.office c.vacancy.id time) :
    Canon151DutySatisfied c :=
  canon151_grave_cause_satisfies_this_condition c complete causes
#print axioms worker1_c151_complete_review_and_all_delays_grave_cause

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c151_unknown_provision_survey_no_proved_deferral
    (c : SoulCareVacancy) time
    (unknown : ¬ c.provisionSurveyComplete c.vacancy.id time) :
    ¬ Canon151Deferred c time :=
  fun delay => unknown delay.2.2.2.1
#print axioms worker1_c151_unknown_provision_survey_no_proved_deferral

-- CIC:152:main@reconciled
open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c152_three_office_combination_without_declared_pair_conflict
    (c : JointOfficeCase) (_three : 3 ≤ c.offices.length)
    (_noPairFlag : ∀ a ∈ c.offices, ∀ b ∈ c.offices, ¬ a.incompatibleWith b.identity)
    (impossible : ¬ c.canFulfillTogether c.person
      (c.offices.map CanonLaw.Stage4.Offices.OfficeDefinition.identity) c.assessment) :
    ProhibitedJointConferralByCanon152 c := impossible
#print axioms worker1_c152_three_office_combination_without_declared_pair_conflict

open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c152_prospective_prohibition_without_actual_conferral
    (c : JointOfficeCase) (prohibited : ProhibitedJointConferralByCanon152 c)
    (notActual : ∀ office ∈ c.offices, ¬ ActualConferralInCombination c office) :
    ProhibitedJointConferralByCanon152 c ∧ ¬ ConferralViolatesCanon152 c := by
  refine ⟨prohibited,?_⟩
  intro violated
  obtain ⟨office,member,actual⟩ := violated.2.1
  exact notActual office member actual
#print axioms worker1_c152_prospective_prohibition_without_actual_conferral

open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c152_actual_conferral_in_incompatible_combination
    (c : JointOfficeCase) (prohibited : ProhibitedJointConferralByCanon152 c)
    (actual : ∃ office ∈ c.offices, ActualConferralInCombination c office)
    (combined : ∀ office ∈ c.offices, c.continuingAssignment c.person office.identity c.assessment ∨
      ActualConferralInCombination c office) :
    ConferralViolatesCanon152 c := ⟨prohibited,actual,combined⟩
#print axioms worker1_c152_actual_conferral_in_incompatible_combination

open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c152_jointly_fulfillable_no_local_conflict
    (c : JointOfficeCase)
    (possible : c.canFulfillTogether c.person
      (c.offices.map CanonLaw.Stage4.Offices.OfficeDefinition.identity) c.assessment) :
    ¬ ProhibitedJointConferralByCanon152 c :=
  actual_joint_fulfillability_excludes_canon152_conflict c possible
#print axioms worker1_c152_jointly_fulfillable_no_local_conflict

-- CIC:153:p1@reconciled
open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c153p1_nonvacant_without_exception_stays_invalid
    (c : VacancyProvisionCase)
    (occupied : ¬ c.vacantByLawAt c.office c.providedAt)
    (complete : c.anticipatorySurveyComplete)
    (none : ¬ AnticipatoryProvisionByCanon153p2 c)
    (later : c.laterVacancyAt.isSome) : InvalidByCanon153p1 c :=
  later_vacancy_does_not_validate_nonvacant_provision c occupied complete none later
#print axioms worker1_c153p1_nonvacant_without_exception_stays_invalid

open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c153p1_permitted_anticipation_not_nonvacancy_invalidity
    (c : VacancyProvisionCase)
    (_occupied : ¬ c.vacantByLawAt c.office c.providedAt)
    (anticipatory : AnticipatoryProvisionByCanon153p2 c) :
    ¬ InvalidByCanon153p1 c :=
  permitted_anticipatory_provision_excludes_canon153p1_invalidity c anticipatory
#print axioms worker1_c153p1_permitted_anticipation_not_nonvacancy_invalidity

open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c153p1_unknown_term_exception_review_no_invalidity
    (c : VacancyProvisionCase) (incomplete : ¬ c.anticipatorySurveyComplete) :
    ¬ InvalidByCanon153p1 c := by
  intro invalid
  cases invalid with
  | nonvacant _ review _ => exact incomplete review
#print axioms worker1_c153p1_unknown_term_exception_review_no_invalidity

-- CIC:153:p2@reconciled
open CanonLaw.Ontology CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c153p2_exact_calendar_boundary_inclusive
    (c : VacancyProvisionCase) expires
    (term : c.legalFixedTermExpiresAt c.office c.incumbentTerm c.providedAt expires)
    (_unselected : c.fixedTermExpiresAt = none)
    (boundary : c.dateAt c.providedAt = SixMonthsPriorDateByCanon153p2 c expires)
    (beforeExpiry : c.providedAt.tick < expires.tick) :
    AnticipatoryProvisionByCanon153p2 c :=
  ⟨expires,term,by rw [boundary]; exact Nat.le_refl _,beforeExpiry⟩
#print axioms worker1_c153p2_exact_calendar_boundary_inclusive

open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c153p2_preceding_calendar_date_too_early
    (c : VacancyProvisionCase) expires
    (fixed : c.legalFixedTermExpiresAt c.office c.incumbentTerm c.providedAt expires)
    (earlier : c.calendar.ordinalDay (c.dateAt c.providedAt) <
      c.calendar.ordinalDay (SixMonthsPriorDateByCanon153p2 c expires)) :
    ¬ AnticipatoryProvisionByCanon153p2 c :=
  provision_more_than_six_months_early_has_no_anticipatory_route c expires fixed earlier
#print axioms worker1_c153p2_preceding_calendar_date_too_early

open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c153p2_six_calendar_months_not_arbitrary_days
    (c : VacancyProvisionCase) expires :
    c.calendar.monthSerial (SixMonthsPriorDateByCanon153p2 c expires).year
      (SixMonthsPriorDateByCanon153p2 c expires).month + 6 =
    c.calendar.monthSerial (c.dateAt expires).year (c.dateAt expires).month :=
  c.sixMonthsEarlierMonthCoherent (c.dateAt expires)
#print axioms worker1_c153p2_six_calendar_months_not_arbitrary_days

open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c153p2_missing_corresponding_day_uses_month_end
    (c : VacancyProvisionCase) expires
    (shorter : c.calendar.model.lastDay
      (c.sixMonthsEarlierMonth (c.dateAt expires)).1
      (c.sixMonthsEarlierMonth (c.dateAt expires)).2 < (c.dateAt expires).day) :
    (SixMonthsPriorDateByCanon153p2 c expires).day =
      c.calendar.model.lastDay
        (c.sixMonthsEarlierMonth (c.dateAt expires)).1
        (c.sixMonthsEarlierMonth (c.dateAt expires)).2 := by
  unfold SixMonthsPriorDateByCanon153p2 CanonLaw.Stage4.TimeComputation.correspondingOrLast
  exact Nat.min_eq_right (Nat.le_of_lt shorter)
#print axioms worker1_c153p2_missing_corresponding_day_uses_month_end

open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c153p2_scheduled_expiration_not_actual_vacancy
    (c : VacancyProvisionCase) expires
    (_term : c.legalFixedTermExpiresAt c.office c.incumbentTerm c.providedAt expires)
    (_anticipation : AnticipatoryProvisionByCanon153p2 c)
    (laterVacancy : ∀ vacancy, VacancyOfTermByCanon153p2 c vacancy → expires.tick < vacancy.tick) :
    ¬ EffectTimeByCanon153p2 c expires :=
  anticipatory_provision_has_no_effect_before_vacancy c expires laterVacancy
#print axioms worker1_c153p2_scheduled_expiration_not_actual_vacancy

open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c153p2_actual_vacancy_day_and_time_effect
    (c : VacancyProvisionCase) vacancy
    (anticipation : AnticipatoryProvisionByCanon153p2 c)
    (actual : VacancyOfTermByCanon153p2 c vacancy) :
    EffectDayByCanon153p2 c (c.dateAt vacancy) ∧ EffectTimeByCanon153p2 c vacancy :=
  ⟨⟨anticipation,⟨vacancy,actual,rfl⟩⟩,⟨anticipation,⟨vacancy,actual,Nat.le_refl _⟩⟩⟩
#print axioms worker1_c153p2_actual_vacancy_day_and_time_effect

open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c153p2_anticipation_without_actual_vacancy_yet
    (c : VacancyProvisionCase) t (anticipation : AnticipatoryProvisionByCanon153p2 c)
    (none : ∀ vacancy, ¬ VacancyOfTermByCanon153p2 c vacancy) :
    AnticipatoryProvisionByCanon153p2 c ∧ ¬ EffectTimeByCanon153p2 c t := by
  refine ⟨anticipation,?_⟩
  rintro ⟨_,vacancy,actual,_⟩
  exact none vacancy actual
#print axioms worker1_c153p2_anticipation_without_actual_vacancy_yet

-- CIC:153:p3@reconciled
open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c153p3_actual_promise_has_no_juridic_effect
    (c : OfficePromiseCase) :
    c.facts.facts.eventOccurred c.event.id c.event.occurredAt ∧
      ¬ JuridicEffectFromPromiseAloneByCanon153p3 c :=
  ⟨c.occurred,promise_alone_has_no_juridic_effect c⟩
#print axioms worker1_c153p3_actual_promise_has_no_juridic_effect

open CanonLaw.Stage4.OfficeCompatibilityAndVacancy in
theorem worker1_c153p3_independent_provision_not_derived_from_promise
    (c : OfficePromiseCase) (independentProvision : Prop)
    (actualIndependentProvision : independentProvision) :
    independentProvision ∧ ¬ JuridicEffectFromPromiseAloneByCanon153p3 c :=
  ⟨actualIndependentProvision,promise_alone_has_no_juridic_effect c⟩
#print axioms worker1_c153p3_independent_provision_not_derived_from_promise

-- CIC:154:main@reconciled
open CanonLaw.Stage4.OfficeAuthorityAndPossession in
theorem worker1_c154_prior_proper_declaration_same_letter
    (c : IllegitimatePossessionCase)
    (declaration : PriorDeclarationByCanon154 c)
    (letter : c.letterOf c.conferralLetter c.proposedConferral c.provision.office.identity
      c.provision.candidate c.provision.authority)
    (mention : c.mentionsDeclaration c.conferralLetter c.declaration) :
    MayConferDespitePossessionByCanon154 c :=
  lawful_vacancy_and_documented_declaration_allow_conferral c declaration letter mention
#print axioms worker1_c154_prior_proper_declaration_same_letter

open CanonLaw.Stage4.OfficeAuthorityAndPossession in
theorem worker1_c154_late_declaration_no_permission
    (c : IllegitimatePossessionCase)
    (late : c.conferralTime.tick < c.declarationEvent.occurredAt.tick) :
    ¬ MayConferDespitePossessionByCanon154 c := by
  intro permission
  cases permission with
  | declaredAndMentioned prior _ _ => exact (Nat.not_lt_of_ge prior.2.2) late
#print axioms worker1_c154_late_declaration_no_permission

open CanonLaw.Stage4.OfficeAuthorityAndPossession in
theorem worker1_c154_wrong_conferral_letter_no_local_permission
    (c : IllegitimatePossessionCase)
    (wrong : ¬ c.letterOf c.conferralLetter c.proposedConferral c.provision.office.identity
      c.provision.candidate c.provision.authority) :
    ¬ MayConferDespitePossessionByCanon154 c := by
  intro permission
  cases permission with
  | declaredAndMentioned _ letter _ => exact wrong letter
#print axioms worker1_c154_wrong_conferral_letter_no_local_permission

open CanonLaw.Stage4.OfficeAuthorityAndPossession in
theorem worker1_c154_legally_vacant_despite_possession
    (c : IllegitimatePossessionCase) :
    c.provision.officeVacant ∧ c.possesses c.possessor c.provision.office.identity c.conferralTime :=
  ⟨legal_vacancy_survives_illegitimate_factual_possession c,c.actualPossession⟩
#print axioms worker1_c154_legally_vacant_despite_possession

-- CIC:155:main@reconciled
open CanonLaw.Stage4.SubstitutedOfficeProvision in
theorem worker1_c155_actual_substitution_no_derivative_power
    {S : Type} (c : SubstitutedProvisionCase S) (actual : ActualSubstitutedConferral c) :
    NoDerivativePowerByCanon155 c := substitute_does_not_gain_power_from_this_conferral c actual
#print axioms worker1_c155_actual_substitution_no_derivative_power

open CanonLaw.Stage4.SubstitutedOfficeProvision in
theorem worker1_c155_status_matches_ordinary_for_same_appointee_time
    {S : Type} (c : SubstitutedProvisionCase S) claim
    (actual : ActualSubstitutedConferral c) :
    StatusAfterSubstitutedProvision c claim ↔
      c.ordinaryStatus c.provision.candidate c.provision.office.identity c.conferralTime claim :=
  substituted_status_matches_ordinary_status c claim actual
#print axioms worker1_c155_status_matches_ordinary_for_same_appointee_time

open CanonLaw.Stage4.SubstitutedOfficeProvision in
theorem worker1_c155_qualified_but_not_actually_conferred_no_status
    {S : Type} (c : SubstitutedProvisionCase S) claim
    (_qualified : QualifiedSubstitution c) (none : ¬ ActualSubstitutedConferral c) :
    ¬ StatusAfterSubstitutedProvision c claim ∧ ¬ NoDerivativePowerByCanon155 c := by
  refine ⟨no_completed_provision_no_canon155_status c claim none,?_⟩
  intro h
  cases h with
  | substitutionAlone actual => exact none actual
#print axioms worker1_c155_qualified_but_not_actually_conferred_no_status

open CanonLaw.Stage4.SubstitutedOfficeProvision in
theorem worker1_c155_independent_power_title_not_extinguished
    {S : Type} (c : SubstitutedProvisionCase S) (actual : ActualSubstitutedConferral c)
    (independentTitle : Prop) (title : independentTitle) :
    independentTitle ∧ NoDerivativePowerByCanon155 c :=
  ⟨title,substitute_does_not_gain_power_from_this_conferral c actual⟩
#print axioms worker1_c155_independent_power_title_not_extinguished

-- CIC:156:main@reconciled
open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c156_actual_provision_duty_without_generic_completion
    (m : WritingModel) (c : ProvisionWritingCase)
    (_notMarked : ¬ c.provision.routeCompleted)
    (actual : Canon156Duty c)
    (unrelated : ∀ w, m.recorded w → ¬ recordsProvision w c) :
    Canon156Duty c ∧ ¬ Canon156DutySatisfied m c :=
  ⟨actual,completed_provision_without_matching_writing_violates_canon156 m c actual unrelated⟩
#print axioms worker1_c156_actual_provision_duty_without_generic_completion

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c156_same_office_candidate_wrong_act_record
    (w : ProvisionWriting) (c : ProvisionWritingCase)
    (_sameOffice : w.office = c.provision.office.identity)
    (_sameCandidate : w.candidate = c.provision.candidate)
    (_sameAuthority : w.authority = c.provision.authority)
    (wrongAct : w.provisionAct ≠ c.act) :
    ¬ recordsProvision w c :=
  fun record => wrongAct record.1
#print axioms worker1_c156_same_office_candidate_wrong_act_record

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c156_future_record_not_past_compliance
    (w : ProvisionWriting) (c : ProvisionWritingCase)
    (future : c.reviewedAt.tick < w.recordedAt.tick) :
    ¬ recordsProvision w c :=
  fun record => (Nat.not_lt_of_ge record.2.2.2.2) future
#print axioms worker1_c156_future_record_not_past_compliance

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c156_actual_same_record_satisfies
    (m : WritingModel) (c : ProvisionWritingCase) w
    (recorded : m.recorded w) (same : recordsProvision w c) :
    Canon156DutySatisfied m c :=
  matching_writing_satisfies_canon156 m c w recorded same
#print axioms worker1_c156_actual_same_record_satisfies

-- CIC:157:main@reconciled
open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c157_own_juridic_church_proposed_free_conferral
    (c : BishopConferralCase) (route : c.provision.route = .freeConferral)
    (bishop : c.diocesanBishopOf c.provision.authority c.church c.instant)
    (belongs : c.officeInChurch c.provision.office.identity c.church c.instant)
    (survey : c.exceptionSurveyComplete) (none : ¬ HasExplicitContraryLawByCanon157 c) :
    Canon157DefaultCompetence c :=
  own_church_bishop_can_freely_confer c route bishop belongs survey none
#print axioms worker1_c157_own_juridic_church_proposed_free_conferral

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c157_explicit_applicable_law_blocks_default
    (c : BishopConferralCase) law
    (applies : c.applicableLaw law c.proposedConferral c.provision.authority
      c.provision.office.identity c.church c.instant)
    (otherwise : c.explicitlyEstablishesOtherwise law c.proposedConferral c.provision.authority
      c.provision.office.identity c.church) :
    ¬ Canon157DefaultCompetence c :=
  contrary_law_blocks_canon157_default c ⟨law,applies,otherwise⟩
#print axioms worker1_c157_explicit_applicable_law_blocks_default

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c157_not_own_church_no_default
    (c : BishopConferralCase)
    (outside : ¬ c.officeInChurch c.provision.office.identity c.church c.instant) :
    ¬ Canon157DefaultCompetence c :=
  outside_particular_church_blocks_canon157_default c outside
#print axioms worker1_c157_not_own_church_no_default

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c157_incomplete_law_survey
    (c : BishopConferralCase) (unknown : ¬ c.exceptionSurveyComplete) :
    ¬ Canon157DefaultCompetence c := fun competence => unknown competence.2.2.2.1
#print axioms worker1_c157_incomplete_law_survey

-- CIC:158:p1@reconciled
open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c158p1_default_useful_time_correct_authority
    (c : PresentationCase) (actual : ActualPresentationByCanon158p1 c)
    (rightAndAuthority : PresentationRightAndRecipientByCanon158p1 c)
    (toAuthority : c.presentedTo c.presentation c.installer)
    (afterNotice : c.noticedAt.tick ≤ c.presentedAt.tick)
    (review : c.alternateSurveyComplete) (none : ¬ HasAlternateDeadlineByCanon158p1 c)
    (within : WithinDefaultUsefulPresentationPeriod c) : TimelyByCanon158p1 c :=
  ⟨actual,rightAndAuthority,toAuthority,afterNotice,Or.inl ⟨review,none,within⟩⟩
#print axioms worker1_c158p1_default_useful_time_correct_authority

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c158p1_unaware_or_unable_ticks_zero
    (c : PresentationCase)
    (unable : ∀ offset ∈ PresentationTickOffsets c,
      ¬ (c.awareOfRightAt c.rightHolder c.office ⟨c.firstCountedDay.tick + offset⟩ ∧
        c.ableToExerciseAt c.rightHolder c.office ⟨c.firstCountedDay.tick + offset⟩)) :
    ActualUsefulPresentationTicks c = 0 :=
  unaware_or_unable_ticks_do_not_count c unable
#print axioms worker1_c158p1_unaware_or_unable_ticks_zero

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c158p1_full_ninety_useful_days_elapsed
    (c : PresentationCase)
    (elapsed : ActualUsefulPresentationTicks c = 90 * 24 * c.ticksPerHour)
    (none : ¬ HasAlternateDeadlineByCanon158p1 c) :
    ¬ TimelyByCanon158p1 c :=
  late_without_contrary_law_blocks_canon158_presentation c (by rw [elapsed]; exact Nat.le_refl _) none
#print axioms worker1_c158p1_full_ninety_useful_days_elapsed

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c158p1_unknown_useful_status_no_default
    (c : PresentationCase) offset (member : offset ∈ PresentationTickOffsets c)
    (unknown : c.usefulTickStatus ⟨c.firstCountedDay.tick + offset⟩ = none) :
    ¬ WithinDefaultUsefulPresentationPeriod c :=
  fun within => within.2.1 offset member unknown
#print axioms worker1_c158p1_unknown_useful_status_no_default

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c158p1_unselected_actual_legitimate_alternate
    (c : PresentationCase) law endpoint (_unselected : c.alternateDeadline = none)
    (actual : ActualPresentationByCanon158p1 c)
    (rightAndAuthority : PresentationRightAndRecipientByCanon158p1 c)
    (toAuthority : c.presentedTo c.presentation c.installer)
    (afterNotice : c.noticedAt.tick ≤ c.presentedAt.tick)
    (alternate : c.legitimateAlternate law endpoint c.rightHolder c.office c.vacancyNotice)
    (within : c.presentedAt.tick ≤ endpoint.tick) :
    TimelyByCanon158p1 c :=
  ⟨actual,rightAndAuthority,toAuthority,afterNotice,Or.inr ⟨law,endpoint,alternate,within⟩⟩
#print axioms worker1_c158p1_unselected_actual_legitimate_alternate

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c158p1_wrong_authority_even_if_named_recipient
    (c : PresentationCase) (_recipient : c.presentedTo c.presentation c.installer)
    (incompetent : ¬ c.competentToInstitute c.installer c.office c.presentedAt) :
    ¬ TimelyByCanon158p1 c := fun timely => incompetent timely.2.1.2.2
#print axioms worker1_c158p1_wrong_authority_even_if_named_recipient

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c158p1_not_yet_actual_presentation
    (c : PresentationCase) (noActual : ¬ ActualPresentationByCanon158p1 c) :
    ¬ TimelyByCanon158p1 c := fun timely => noActual timely.1
#print axioms worker1_c158p1_not_yet_actual_presentation

-- CIC:158:p2@reconciled
open CanonLaw.Stage4.GroupPresentationRoutes in
theorem worker1_c158p2_designation_duty_without_demonstrated_selection
    (c : GroupDesignationCase) (duty : GroupDesignationDutyByCanon158p2 c)
    (none : ∀ d ∈ c.designations,
      d.route.body ≠ c.body ∨ d.route.presentation ≠ c.presentation) :
    GroupDesignationDutyByCanon158p2 c ∧ ¬ GroupDesignationCompliesByCanon158p2 c :=
  ⟨duty,missing_demonstrated_designation_blocks_compliance c duty none⟩
#print axioms worker1_c158p2_designation_duty_without_demonstrated_selection

open CanonLaw.Stage4.GroupPresentationRoutes in
theorem worker1_c158p2_verified_designation_same_body_and_candidate_act
    (c : GroupDesignationCase) d (member : d ∈ c.designations)
    (body : d.route.body = c.body) (presentation : d.route.presentation = c.presentation) :
    GroupDesignationCompliesByCanon158p2 c :=
  fun _ => ⟨d,member,body,presentation⟩
#print axioms worker1_c158p2_verified_designation_same_body_and_candidate_act

open CanonLaw.Stage4.GroupPresentationElection in
theorem worker1_c158p2_only_actual_scrutiny_requires_tally
    (c : OrdinaryGroupCase) (firstDuty : CanonLaw.Stage4.ElectionRecord.TellerDutyFulfilledByCanon173p2 c.firstTally)
    (firstValid : ¬ CanonLaw.Stage4.ElectionBasics.IneffectiveByCanon173p3 c.firstTally.tally)
    (secondAbsent : c.secondTally = none) (thirdAbsent : c.thirdTally = none)
    (archive : CanonLaw.Stage4.ElectionRecord.ElectionArchiveDutyFulfilledByCanon173p4 c.archive) :
    OrdinaryTallyAndRecord c := by
  refine ⟨firstDuty,firstValid,?_ ,?_,archive⟩
  · intro tally selected
    rw [secondAbsent] at selected
    cases selected
  · intro tally selected
    rw [thirdAbsent] at selected
    cases selected
#print axioms worker1_c158p2_only_actual_scrutiny_requires_tally

open CanonLaw.Stage4.GroupPresentationElection in
theorem worker1_c158p2_held_second_scrutiny_requires_actual_tally
    (c : OrdinaryGroupCase)
    (held : c.proclamation.election.scrutinyHeld c.proclamation.election.eventId 2 c.proclamation.election.second.votes)
    (none : c.secondTally = none) : False := by
  obtain ⟨tally,selected⟩ := c.secondTallyRequired held
  rw [none] at selected
  cases selected
#print axioms worker1_c158p2_held_second_scrutiny_requires_actual_tally

open CanonLaw.Stage4.GroupPresentationElection in
theorem worker1_c158p2_elapsed_full_useful_period_no_ordinary_selection
    (c : OrdinaryGroupCase)
    (elapsed : 90 * 24 * c.electionClock.ticksPerHour ≤ c.electionClock.counted c.selectionResultTime) :
    ¬ OrdinaryDesignationRequirements c :=
  election_after_useful_deadline_blocks_ordinary_designation c elapsed
#print axioms worker1_c158p2_elapsed_full_useful_period_no_ordinary_selection

open CanonLaw.Stage4.GroupPresentationRoutes in
theorem worker1_c158p2_required_confirmation_not_omitted
    (d : DemonstratedGroupDesignation)
    (required : d.accepted.confirmationRequired) (none : d.confirmation = none) :
    False := by
  obtain ⟨c,selected,_⟩ := d.confirmationWhenRequired required
  rw [none] at selected
  cases selected
#print axioms worker1_c158p2_required_confirmation_not_omitted

open CanonLaw.Stage4.GroupPresentationAftermath in
theorem worker1_c158p2_designation_not_full_office
    (c : AftermathCase) : ¬ OfficeAcquiredFromDesignationAloneByCanon158p2 c :=
  designation_alone_does_not_acquire_office c
#print axioms worker1_c158p2_designation_not_full_office

open CanonLaw.Stage4.GroupPresentationAftermath in
theorem worker1_c158p2_actual_institution_same_appointment
    (c : InstitutionAfterDesignationCase) (actual : ActualInstitutionAfterGroupDesignation c) :
    CanonLaw.Stage4.CanonicalOfficeProvision.Canon146AcquisitionPrerequisites c.provision ∧
      CanonLaw.Stage4.PresentationAndElectionTime.ActualPresentationByCanon158p1 c.group.route.presentation :=
  ⟨actual_institution_supports_canonical_provision_gate c actual,institution_requires_same_actual_presentation c actual⟩
#print axioms worker1_c158p2_actual_institution_same_appointment

open CanonLaw.Stage4.GroupPresentationAftermath in
theorem worker1_c158p2_no_institution_for_exact_presentation
    (c : InstitutionAfterDesignationCase)
    (none : ¬ c.provision.institution c.provision.provisionAct c.group.route.presentation.presentation
      c.provision.provision.office.identity c.provision.provision.candidate) :
    ¬ ActualInstitutionAfterGroupDesignation c := by
  rintro ⟨_,time,instituted,_⟩
  exact none instituted
#print axioms worker1_c158p2_no_institution_for_exact_presentation

open CanonLaw.Stage4.GroupPresentationAftermath in
theorem worker1_c158p2_no_independent_office_election_no_conditional_effect
    (c : IndependentOfficeElectionCase) time outcome
    (none : ¬ c.independentlyQualifiesAsOfficeElection c.accepted.resultEvent
      c.accepted.office c.accepted.person) :
    ¬ ConditionalOfficeEffectFromIndependentElection c time outcome :=
  fun effect => none effect.1
#print axioms worker1_c158p2_no_independent_office_election_no_conditional_effect

-- CIC:159:main@reconciled
open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c159_elapsed_reviewed_silence_without_express_consent
    (c : CandidateIntentionCase) (_silent : ¬ ExpressConsentByCanon159 c)
    (after : c.questionedAt.tick ≤ c.presentation.presentedAt.tick)
    (willingnessReview : c.willingnessSurveyComplete)
    (notUnwilling : ¬ c.unwillingAtPresentation c.presentation.candidate c.presentation.presentation c.presentation.presentedAt)
    (responseReview : c.responseSurveyComplete) (timingReview : RefusalTimingReviewedByCanon159 c)
    (none : ¬ DeclinedWithinEightUsefulDays c)
    (elapsed : c.responseClock.elapsedDays c.presentation.presentedAt 8) :
    PresentableByCanon159 c :=
  consulted_candidate_without_refusal_after_period_is_presentable
    c after willingnessReview notUnwilling responseReview timingReview none elapsed
#print axioms worker1_c159_elapsed_reviewed_silence_without_express_consent

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c159_actual_express_consent
    (c : CandidateIntentionCase)
    (after : c.questionedAt.tick ≤ c.presentation.presentedAt.tick)
    (willingnessReview : c.willingnessSurveyComplete)
    (notUnwilling : ¬ c.unwillingAtPresentation c.presentation.candidate c.presentation.presentation c.presentation.presentedAt)
    (responseReview : c.responseSurveyComplete) (timingReview : RefusalTimingReviewedByCanon159 c)
    (none : ¬ DeclinedWithinEightUsefulDays c)
    (consent : ExpressConsentByCanon159 c) :
    PresentableByCanon159 c :=
  willing_candidate_with_no_declination_is_presentable
    c after willingnessReview notUnwilling responseReview timingReview none consent
#print axioms worker1_c159_actual_express_consent

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c159_silence_before_expiry_not_permission
    (c : CandidateIntentionCase)
    (noConsent : ¬ ExpressConsentByCanon159 c)
    (notElapsed : ¬ c.responseClock.elapsedDays c.presentation.presentedAt 8) :
    ¬ PresentableByCanon159 c := by
  intro presentable
  exact presentable.2.2.2.2.2.2.elim noConsent notElapsed
#print axioms worker1_c159_silence_before_expiry_not_permission

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c159_actual_unselected_timely_refusal_blocks
    (c : CandidateIntentionCase) (_unselected : c.refusalAct = none) act time
    (actual : ActualRefusalByCanon159 c act time)
    (within : c.responseClock.withinDays time 8) :
    ¬ PresentableByCanon159 c :=
  timely_refusal_blocks_canon159_presentation c ⟨act,time,actual,within⟩
#print axioms worker1_c159_actual_unselected_timely_refusal_blocks

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c159_actual_unwilling_blocks_even_after_period
    (c : CandidateIntentionCase)
    (_elapsed : c.responseClock.elapsedDays c.presentation.presentedAt 8)
    (unwilling : c.unwillingAtPresentation c.presentation.candidate c.presentation.presentation c.presentation.presentedAt) :
    ¬ PresentableByCanon159 c :=
  unwilling_candidate_cannot_be_presented c unwilling
#print axioms worker1_c159_actual_unwilling_blocks_even_after_period

-- CIC:160:p1@reconciled
open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c160p1_single_nominee_same_right
    (c : PresentationCase) (_one : c.nominees.length = 1)
    (right : HoldsPresentationRightForSlate c) (nonempty : c.nominees ≠ []) :
    Canon160SlateAllowed c := canon160_many_candidates_same_right c right nonempty
#print axioms worker1_c160p1_single_nominee_same_right

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c160p1_multiple_simultaneous_or_successive
    (c : PresentationCase) (_several : 2 ≤ c.nominees.length)
    (right : HoldsPresentationRightForSlate c) (nonempty : c.nominees ≠ []) :
    Canon160SlateAllowed { c with timing := .simultaneous } ∧
    Canon160SlateAllowed { c with timing := .successive } :=
  canon160_timing_independent c right nonempty
#print axioms worker1_c160p1_multiple_simultaneous_or_successive

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c160p1_right_lost_at_later_nomination_blocks_slate
    (c : PresentationCase) p (member : p ∈ c.nominees)
    (lost : ¬ c.hasRight c.presenter c.office c.vacancy (c.nominationAt p)) :
    ¬ Canon160SlateAllowed c :=
  fun slate => lost (slate.1 p member)
#print axioms worker1_c160p1_right_lost_at_later_nomination_blocks_slate

-- CIC:160:p2@reconciled
open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c160p2_physical_self_even_through_agent
    (c : PresentationCase) p (presenter : c.presenter = .physical p)
    (member : p ∈ c.nominees) (_otherActor : c.nominationActor p ≠ .physical p) :
    ¬ Canon160PresentationAllowed c :=
  canon160_physical_holder_cannot_nominate_self c p presenter member
#print axioms worker1_c160p2_physical_self_even_through_agent

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c160p2_self_actor_without_genuine_collective_designation
    (c : PresentationCase) p (member : p ∈ c.nominees)
    (actor : c.nominationActor p = .physical p)
    (none : ¬ CollectiveMemberPresentation c p) :
    ¬ Canon160PresentationAllowed c :=
  canon160_self_presentation_forbidden c ⟨p,member,Or.inr ⟨actor,none⟩⟩
#print axioms worker1_c160p2_self_actor_without_genuine_collective_designation

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c160p2_genuine_collective_member_exception
    (c : PresentationCase) college
    (realGroup : c.presenter = .group college)
    (actualGroupDesignation : ∀ p ∈ c.nominees, c.nominationActor p = .physical p →
      CollectiveMemberPresentation c p)
    (authorized : ∀ p ∈ c.nominees, c.presenterAuthorized (c.nominationAct p) (c.nominationActor p)
      c.presenter c.office c.vacancy (c.nominationAt p))
    (right : HoldsPresentationRightForSlate c) (nonempty : c.nominees ≠ []) :
    Canon160PresentationAllowed c :=
  canon160_college_may_present_member c college realGroup actualGroupDesignation authorized right nonempty
#print axioms worker1_c160p2_genuine_collective_member_exception

open CanonLaw.Stage4.SimpleOfficeNorms in
theorem worker1_c160p2_unapproved_representative_no_permission
    (c : PresentationCase) p (member : p ∈ c.nominees)
    (unauthorized : ¬ c.presenterAuthorized (c.nominationAct p) (c.nominationActor p)
      c.presenter c.office c.vacancy (c.nominationAt p)) :
    ¬ Canon160PresentationAllowed c :=
  fun allowed => unauthorized (allowed.2.1 p member)
#print axioms worker1_c160p2_unapproved_representative_no_permission

-- CIC:161:p1@reconciled
open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c161p1_first_distinct_candidate_within_useful_month
    (c : ReplacementCase) (proposal : IdentifiedReplacementProposal c) (finding : ActualFirstUnsuitabilityFinding c)
    (after : c.firstFindingAt.tick ≤ c.replacementAt.tick)
    (different : c.replacementCandidate ≠ c.presentation.candidate)
    (survey : c.replacementLawSurveyComplete) (noneOverride : ¬ HasReplacementOverrideByCanon161p1 c)
    (history : c.priorReplacementSurveyComplete) (nonePrior : ¬ EarlierUnsuitabilityReplacement c)
    (within : c.findingClock.withinDays c.replacementAt 30) :
    FirstReplacementByCanon161p1 c :=
  ⟨proposal,finding,after,Or.inl ⟨different,survey,noneOverride,history,nonePrior,within⟩⟩
#print axioms worker1_c161p1_first_distinct_candidate_within_useful_month

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c161p1_prior_actual_replacement_exhausts_default
    (c : ReplacementCase) (prior : EarlierUnsuitabilityReplacement c)
    (noneOverride : ¬ HasReplacementOverrideByCanon161p1 c) :
    ¬ FirstReplacementByCanon161p1 c := by
  intro replacement
  rcases replacement.2.2.2 with ⟨_,_,_,_,none,_⟩ | ⟨law,applies,_⟩
  · exact none prior
  · exact noneOverride ⟨law,applies⟩
#print axioms worker1_c161p1_prior_actual_replacement_exhausts_default

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c161p1_full_useful_month_elapsed_blocks_default
    (c : ReplacementCase)
    (elapsed : c.findingClock.counted c.replacementAt = 30 * 24 * c.findingClock.ticksPerHour)
    (noneOverride : ¬ HasReplacementOverrideByCanon161p1 c) :
    ¬ FirstReplacementByCanon161p1 c :=
  late_replacement_after_unsuitability_is_unavailable c (by rw [elapsed]; exact Nat.le_refl _) noneOverride
#print axioms worker1_c161p1_full_useful_month_elapsed_blocks_default

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c161p1_same_candidate_no_default
    (c : ReplacementCase) (same : c.replacementCandidate = c.presentation.candidate)
    (noneOverride : ¬ HasReplacementOverrideByCanon161p1 c) :
    ¬ FirstReplacementByCanon161p1 c := by
  intro replacement
  rcases replacement.2.2.2 with ⟨different,_,_,_,_,_⟩ | ⟨law,applies,_⟩
  · exact different same
  · exact noneOverride ⟨law,applies⟩
#print axioms worker1_c161p1_same_candidate_no_default

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c161p1_actual_override_may_authorize_replacement
    (c : ReplacementCase) law
    (proposal : IdentifiedReplacementProposal c)
    (finding : ActualFirstUnsuitabilityFinding c)
    (after : c.firstFindingAt.tick ≤ c.replacementAt.tick)
    (applies : c.applicableReplacementLaw law c.presentation.rightHolder
      c.presentation.office c.presentation.vacancyNotice c.replacementAt)
    (permits : c.authorizesProposedReplacement law c.replacementAct c.replacementCandidate) :
    FirstReplacementByCanon161p1 c := ⟨proposal,finding,after,Or.inr ⟨law,applies,permits⟩⟩
#print axioms worker1_c161p1_actual_override_may_authorize_replacement

-- CIC:161:p2@reconciled
open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c161p2_actual_termination_first_notice_useful_month
    (c : ReplacementCase) trigger time notice noticedAt
    (proposal : IdentifiedReplacementProposal c)
    (actual : ActualTerminationBeforeInstitution c trigger time)
    (firstNotice : ActualFirstTerminationNotice c trigger notice noticedAt)
    (order : time.tick ≤ noticedAt.tick)
    (starts : c.terminationClock.start = noticedAt)
    (within : c.terminationClock.withinDays c.replacementAt 30) :
    RenunciationOrDeathReplacementByCanon161p2 c :=
  ⟨proposal,trigger,time,notice,noticedAt,actual,firstNotice,order,starts,within⟩
#print axioms worker1_c161p2_actual_termination_first_notice_useful_month

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c161p2_actual_prior_institution_blocks_termination_route
    (c : ReplacementCase) trigger time
    (_summaryMissing : c.installationAt = none)
    (instituted : InstitutionAlreadyOccurredBy c time) :
    ¬ ActualTerminationBeforeInstitution c trigger time :=
  fun actual => actual.2.2.2.2.2.2 instituted
#print axioms worker1_c161p2_actual_prior_institution_blocks_termination_route

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c161p2_later_notice_not_first
    (c : ReplacementCase) trigger laterNotice earlierNotice later earlier
    (actualEarlier : c.presentation.facts.eventOccurred earlierNotice earlier)
    (relates : c.noticeOfTermination earlierNotice trigger c.presentation.rightHolder c.presentation.presentation)
    (late : earlier.tick < later.tick) :
    ¬ ActualFirstTerminationNotice c trigger laterNotice later :=
  fun notice => (Nat.not_lt_of_ge (notice.2.2.2 earlierNotice earlier actualEarlier relates)) late
#print axioms worker1_c161p2_later_notice_not_first

open CanonLaw.Stage4.PresentationAndElectionTime in
theorem worker1_c161p2_full_thirty_useful_days_elapsed_no_route
    (c : ReplacementCase)
    (elapsed : c.terminationClock.counted c.replacementAt = 30 * 24 * c.terminationClock.ticksPerHour) :
    ¬ RenunciationOrDeathReplacementByCanon161p2 c :=
  replacement_after_known_notice_month_is_unavailable c (by rw [elapsed]; exact Nat.le_refl _)
#print axioms worker1_c161p2_full_thirty_useful_days_elapsed_no_route

-- CIC:162:main@reconciled
open CanonLaw.Stage4.PresentationFailure in
 theorem worker1_c162_expired_initial_window_without_timely_presentation
    (c : PresentationHistory) (elapsed : InitialPresentationDeadlineElapsed c)
    (noneTimely : ∀ p, p ∈ c.presentations → ¬ CanonLaw.Stage4.PresentationAndElectionTime.TimelyByCanon158p1 p) :
    PresentationRightLostByCanon162 c := .noTimelyPresentation (Or.inl ⟨elapsed,noneTimely⟩)
#print axioms worker1_c162_expired_initial_window_without_timely_presentation

open CanonLaw.Stage4.PresentationFailure in
 theorem worker1_c162_no_actual_elapsed_window_blocks_omission
    (c : PresentationHistory) (initial : ¬ InitialPresentationDeadlineElapsed c)
    (noReplacementElapsed : ∀ w, w ∈ c.windows → ¬ ReplacementDeadlineElapsed c w) :
    ¬ NoTimelyPresentationByCanon162 c := by
  rintro (⟨expired,_⟩ | ⟨w,member,_,expired,_⟩)
  · exact initial expired
  · exact noReplacementElapsed w member expired
#print axioms worker1_c162_no_actual_elapsed_window_blocks_omission

open CanonLaw.Stage4.PresentationFailure CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c162_timely_initial_does_not_discharge_expired_replacement
    (c : PresentationHistory) (p : PresentationCase) (w : ReplacementWindow)
    (_initial : TimelyByCanon158p1 p) (window : w ∈ c.windows)
    (remaining : c.windowRemainsToBeExercised w c.holder c.office c.vacancyNotice)
    (elapsed : ReplacementDeadlineElapsed c w)
    (noReplacement : ∀ r, r ∈ c.replacements → ¬ ReplacementSatisfiesWindow r w) :
    PresentationRightLostByCanon162 c := .noTimelyPresentation (Or.inr ⟨w,window,remaining,elapsed,noReplacement⟩)
#print axioms worker1_c162_timely_initial_does_not_discharge_expired_replacement

open CanonLaw.Stage4.PresentationFailure CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c162_complete_history_includes_actual_replacement
    (c : PresentationHistory) (r : ReplacementCase)
    (member : r.presentation ∈ c.presentations) (before : r.replacementAt.tick ≤ c.assessment.tick)
    (actual : ActualReplacementOccurred r) : r ∈ c.replacements :=
  c.completeReplacements r member before actual
#print axioms worker1_c162_complete_history_includes_actual_replacement

open CanonLaw.Stage4.PresentationFailure CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c162_timely_exercise_blocks_omission_all_windows
    (c : PresentationHistory) (p : PresentationCase) (member : p ∈ c.presentations)
    (timely : TimelyByCanon158p1 p)
    (replacement : ∀ w, w ∈ c.windows → ∃ r, r ∈ c.replacements ∧ ReplacementSatisfiesWindow r w) :
    ¬ NoTimelyPresentationByCanon162 c := by
  rintro (⟨_,noneTimely⟩ | ⟨w,inWindows,_,_,noneTimely⟩)
  · exact noneTimely p member timely
  · obtain ⟨r,inReplacements,satisfies⟩ := replacement w inWindows
    exact noneTimely r inReplacements satisfies
#print axioms worker1_c162_timely_exercise_blocks_omission_all_windows

open CanonLaw.Stage4.PresentationFailure in
 theorem worker1_c162_two_distinct_act_findings_lose_same_case_right
    (c : PresentationHistory) (twice : TwiceUnsuitableByCanon162 c) :
    PresentationRightLostByCanon162 c := two_distinct_unsuitable_presentations_lose_right c twice
#print axioms worker1_c162_two_distinct_act_findings_lose_same_case_right

open CanonLaw.Stage4.PresentationFailure in
 theorem worker1_c162_provision_permission_without_actual_provision
    (c : FreeProvisionAfterPresentationLoss) (lost : PresentationRightLostByCanon162 c.history)
    (competent : c.competentToInstitute c.provider c.history.office c.provisionTime)
    (vacant : c.vacantByLaw c.history.office c.provisionTime)
    (proposed : c.offersFreeProvision c.provisionAct c.provider c.history.office c.appointee c.provisionTime)
    (assent : ProperOrdinaryAssentByCanon162 c)
    (notActual : ¬ c.actualProvision c.provisionAct c.provider c.history.office c.appointee c.provisionTime) :
    FreeProvisionPermissionByCanon162 c ∧ ¬ FreeProvisionByCanon162 c :=
  ⟨⟨lost,competent,vacant,proposed,assent⟩,fun actual => notActual actual.2.2.2⟩
#print axioms worker1_c162_provision_permission_without_actual_provision

open CanonLaw.Stage4.PresentationFailure in
 theorem worker1_c162_missing_proper_ordinary_assent_blocks_permission
    (c : FreeProvisionAfterPresentationLoss) (noAssent : ¬ ProperOrdinaryAssentByCanon162 c) :
    ¬ FreeProvisionPermissionByCanon162 c := missing_ordinary_assent_blocks_free_provision c noAssent
#print axioms worker1_c162_missing_proper_ordinary_assent_blocks_permission

-- CIC:163:main@reconciled
open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c163_single_accepted_candidate_triggers_duty
    (c : InstallationCase) (p : PresentationCase)
    (competent : c.competentToInstitute c.installer c.office c.assessment)
    (vacant : c.vacantByLaw c.office c.assessment) (eligible : EligibleByCanon163 c p) :
    InstallationDutyByCanon163 c := ⟨competent,vacant,Or.inl ⟨p,eligible⟩⟩
#print axioms worker1_c163_single_accepted_candidate_triggers_duty

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c163_plural_route_and_single_actual_appointment
    (c : InstallationCase) (p q : PresentationCase)
    (competent : c.competentToInstitute c.installer c.office c.assessment)
    (vacant : c.vacantByLaw c.office c.assessment)
    (suitableP : SuitablePresentedByCanon163 c p) (suitableQ : SuitablePresentedByCanon163 c q)
    (different : p.candidate ≠ q.candidate) (accepted : ActualAcceptanceByCanon163 c q)
    (actual : ActualInstitutionByCanon163 c q) (_notOther : ¬ ActualInstitutionByCanon163 c p) :
    InstallationDutyFulfilledByCanon163 c :=
  ⟨⟨competent,vacant,Or.inr ⟨p,q,suitableP,suitableQ,different⟩⟩,q,⟨suitableQ,accepted⟩,actual⟩
#print axioms worker1_c163_plural_route_and_single_actual_appointment

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c163_unaccepted_single_candidate_no_duty
    (c : InstallationCase) (none : ∀ p, ¬ ActualAcceptanceByCanon163 c p)
    (notSeveral : ¬ SeveralSuitableByCanon163 c) : ¬ InstallationDutyByCanon163 c :=
  no_eligible_and_no_several_suitable_no_canon163_duty c (fun p e => none p e.2) notSeveral
#print axioms worker1_c163_unaccepted_single_candidate_no_duty

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c163_duty_does_not_perform_institution
    (c : InstallationCase) (duty : InstallationDutyByCanon163 c)
    (none : ∀ p, ¬ ActualInstitutionByCanon163 c p) :
    InstallationDutyByCanon163 c ∧ ¬ InstallationDutyFulfilledByCanon163 c :=
  ⟨duty,fun ⟨_,p,_,actual⟩ => none p actual⟩
#print axioms worker1_c163_duty_does_not_perform_institution

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c163_unpresented_candidate_appointment_not_fulfillment
    (c : InstallationCase)
    (none : ∀ p, ActualInstitutionByCanon163 c p → ¬ SuitablePresentedByCanon163 c p) :
    ¬ InstallationDutyFulfilledByCanon163 c :=
  installing_unpresented_candidate_does_not_fulfill_canon163 c none
#print axioms worker1_c163_unpresented_candidate_appointment_not_fulfillment

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c163_same_candidate_multiple_presentations_not_plural
    (c : InstallationCase) (same : ∀ p q, SuitablePresentedByCanon163 c p →
      SuitablePresentedByCanon163 c q → p.candidate = q.candidate) : ¬ SeveralSuitableByCanon163 c :=
  fun ⟨p,q,first,second,different⟩ => different (same p q first second)
#print axioms worker1_c163_same_candidate_multiple_presentations_not_plural

-- CIC:164:main@reconciled
open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c164_canonical_election_observes_undisplaced_prescript
    (c : ElectionDeadlineCase) (ref : CanonLaw.CanonRef) (following : FollowingElectionPrescript ref)
    (canonical : c.canonicalElectionFor c.college c.office c.vacancyNotice c.assessmentAt)
    (complete : c.contraryLawSurveyComplete ref) (noOther : ¬ ContraryRuleByCanon164 c ref) :
    DefaultElectionRuleByCanon164 c ref := ⟨following,canonical,complete,noOther⟩
#print axioms worker1_c164_canonical_election_observes_undisplaced_prescript

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c164_contrary_p2_does_not_remove_p1_default
    (c : ElectionDeadlineCase)
    (canonical : c.canonicalElectionFor c.college c.office c.vacancyNotice c.assessmentAt)
    (complete : c.contraryLawSurveyComplete ⟨166,some 1,none⟩)
    (noOther : ¬ ContraryRuleByCanon164 c ⟨166,some 1,none⟩)
    (other : ContraryRuleByCanon164 c ⟨166,some 2,none⟩) :
    DefaultElectionRuleByCanon164 c ⟨166,some 1,none⟩ ∧
    ¬ DefaultElectionRuleByCanon164 c ⟨166,some 2,none⟩ :=
  ⟨⟨by simp [FollowingElectionPrescript],canonical,complete,noOther⟩,contrary_rule_blocks_only_its_own_default_canon c _ other⟩
#print axioms worker1_c164_contrary_p2_does_not_remove_p1_default

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c164_incomplete_survey_blocks_default
    (c : ElectionDeadlineCase) (ref : CanonLaw.CanonRef)
    (incomplete : ¬ c.contraryLawSurveyComplete ref) : ¬ DefaultElectionRuleByCanon164 c ref :=
  fun duty => incomplete duty.2.2.1
#print axioms worker1_c164_incomplete_survey_blocks_default

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c164_following_prescript_boundary :
    FollowingElectionPrescript ⟨165,none,none⟩ ∧ FollowingElectionPrescript ⟨179,some 5,none⟩ ∧
    ¬ FollowingElectionPrescript ⟨164,none,none⟩ ∧ ¬ FollowingElectionPrescript ⟨180,none,none⟩ ∧
    ¬ FollowingElectionPrescript ⟨179,some 6,none⟩ := by simp [FollowingElectionPrescript]
#print axioms worker1_c164_following_prescript_boundary

-- CIC:165:main@reconciled
open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c165_default_duty_before_election
    (c : ElectionDeadlineCase) (right : c.rightOfElection c.college c.office c.vacantNoticeAt)
    (vacant : c.vacancyEstablished c.office c.vacantNoticeAt)
    (defaultRule : DefaultElectionRuleByCanon164 c ⟨165,none,none⟩)
    (review : c.contraryStatuteSurveyComplete) (noStatute : ¬ ContraryStatuteByCanon165 c) :
    DefaultElectionDeadlineDutyByCanon165 c := ⟨right,vacant,defaultRule,review,noStatute⟩
#print axioms worker1_c165_default_duty_before_election

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c165_full_useful_period_and_successive_authority_duty
    (c : ElectionDeadlineCase) (defaultDuty : DefaultElectionDeadlineDutyByCanon165 c)
    (elapsed : c.electionClock.elapsedDays c.assessmentAt 90) (history : c.electionSurveyComplete)
    (review : c.electionTimelinessReviewComplete)
    (none : ∀ event time, ¬ TimelyCompletedElectionByCanon165 c event time)
    (vacant : c.vacancyEstablished c.office c.assessmentAt)
    (authority : c.ecclesiasticalAuthorityAt c.ecclesiasticalAuthority c.assessmentAt)
    (successive : c.successiveProvisionRight c.ecclesiasticalAuthority c.office c.assessmentAt) :
    FreeProvisionDutyByCanon165 c :=
  ⟨⟨defaultDuty,elapsed,history,review,none⟩,vacant,authority,Or.inr successive⟩
#print axioms worker1_c165_full_useful_period_and_successive_authority_duty

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c165_actual_timely_result_blocks_takeover
    (c : ElectionDeadlineCase) event time (timely : TimelyCompletedElectionByCanon165 c event time) :
    ¬ FreeProvisionDutyByCanon165 c := timely_election_blocks_default_canon165_takeover c event time timely
#print axioms worker1_c165_actual_timely_result_blocks_takeover

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c165_actual_contrary_statute_blocks_default
    (c : ElectionDeadlineCase) (other : ContraryStatuteByCanon165 c) :
    ¬ DefaultElectionDeadlineDutyByCanon165 c := contrary_statute_blocks_default_election_deadline c other
#print axioms worker1_c165_actual_contrary_statute_blocks_default

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c165_opening_does_not_establish_timely_result
    (c : ElectionDeadlineCase) opening time
    (_opening : c.facts.eventOccurred opening time)
    (notCompleted : ¬ c.completedEffectiveElection opening c.college c.office c.vacancyNotice time) :
    ¬ TimelyCompletedElectionByCanon165 c opening time := fun timely => notCompleted timely.1.2.2.2
#print axioms worker1_c165_opening_does_not_establish_timely_result

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c165_completed_election_at_full_useful_period_not_timely
    (c : ElectionDeadlineCase) event time
    (elapsed : c.electionClock.counted time = 90 * 24 * c.electionClock.ticksPerHour) :
    ¬ TimelyCompletedElectionByCanon165 c event time := by
  intro timely
  exact (Nat.not_lt_of_ge (by rw [elapsed]; exact Nat.le_refl _)) timely.2.2.2.2
#print axioms worker1_c165_completed_election_at_full_useful_period_not_timely

open CanonLaw.Stage4.PresentationAndElectionTime in
 theorem worker1_c165_duty_not_actual_free_provision
    (c : ElectionDeadlineCase) (duty : FreeProvisionDutyByCanon165 c)
    (none : ∀ act person time, ¬ c.provisionFor act c.ecclesiasticalAuthority c.office person time) :
    FreeProvisionDutyByCanon165 c ∧ ¬ ActualFreeProvisionByCanon165 c := by
  refine ⟨duty,?_⟩
  rintro ⟨_,act,event,person,time,_,_,_,_,_,_,_,provision⟩
  exact none act person time provision
#print axioms worker1_c165_duty_not_actual_free_provision

-- CIC:166:p1@reconciled
open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c166p1_presider_duty_exists_before_any_notice
    (c : ConvocationPlan) p (planned : c.plannedConvocation c.election c.college c.planningTime)
    (presider : c.presidesOver c.presider c.college c.planningTime)
    (member : c.memberAt p c.college c.planningTime) : ConvocationDutyByCanon166p1 c p :=
  ⟨planned,presider,member⟩
#print axioms worker1_c166p1_presider_duty_exists_before_any_notice

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c166p1_personal_call_quasidomicile_at_actual_delivery
    (c : ConvocationCase) p event time place
    (actualPlace : c.noticePlace event p place) (quasi : c.quasiDomicileAt p place time) :
    PersonalNoticePlaceValidByCanon166p1 c p event time := ⟨place,actualPlace,Or.inr (Or.inl quasi)⟩
#print axioms worker1_c166p1_personal_call_quasidomicile_at_actual_delivery

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c166p1_actual_nonpersonal_call_no_place_requirement
    (c : ConvocationCase) p event time (actual : c.election.facts.facts.eventOccurred event time)
    (before : time.tick ≤ c.election.event.occurredAt.tick)
    (same : c.callForElection event c.election.event.id c.election.college)
    (presider : c.presidesOver c.presider c.election.college time)
    (notifiedBy : c.notifiedBy event c.presider p) (notified : c.notifiedPerson event p)
    (notRequired : ¬ c.personallyRequired p) : ActualCallToMemberByCanon166p1 c p :=
  ⟨event,time,actual,before,same,presider,notifiedBy,notified,fun required => False.elim (notRequired required)⟩
#print axioms worker1_c166p1_actual_nonpersonal_call_no_place_requirement

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c166p1_no_call_does_not_remove_duty
    (c : ConvocationCase) p
    (planned : c.plannedConvocation c.election.event.id c.election.college c.planningTime)
    (presider : c.presidesOver c.presider c.election.college c.planningTime)
    (member : c.memberAtPlanning p c.election.college c.planningTime)
    (noCall : ¬ ActualCallToMemberByCanon166p1 c p) :
    ConvocationDutyByCanon166p1 c.plan p ∧ ¬ ConvocationDutyFulfilledByCanon166p1 c :=
  ⟨⟨planned,presider,member⟩,member_not_called_violates_convocation_duty c p member noCall⟩
#print axioms worker1_c166p1_no_call_does_not_remove_duty

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c166p1_wrong_actual_personal_place_blocks_validity
    (c : ConvocationCase) p event time
    (none : ∀ place, ¬ c.domicileAt p place time ∧ ¬ c.quasiDomicileAt p place time ∧ ¬ c.residenceAt p place time) :
    ¬ PersonalNoticePlaceValidByCanon166p1 c p event time :=
  valid_personal_notice_needs_identified_home_or_residence c p event time none
#print axioms worker1_c166p1_wrong_actual_personal_place_blocks_validity

-- CIC:166:p2@reconciled
open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c166p2_confirmed_election_timely_recourse_requires_rescission
    (c : ConvocationCase) p (confirmed : c.confirmed) (valid : ValidAgainstOmissionByCanon166p2 c p)
    (proved : c.proofOfOversightAndAbsence p c.election.event.id)
    (competent : c.competentToRescind c.competentRescindingAuthority c.election.event.id c.assessmentAt)
    (recourse : TimelyProvedRecourseByCanon166p2 c p) : MustRescindByCanon166p2 c p :=
  confirmation_does_not_remove_timely_rescission_duty c p confirmed valid proved competent recourse
#print axioms worker1_c166p2_confirmed_election_timely_recourse_requires_rescission

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c166p2_prior_actual_notice_defeats_later_notice
    (c : ConvocationCase) p early late earlier later
    (occurred : c.election.facts.facts.eventOccurred early earlier)
    (same : c.noticeOfResult early p c.resultEvent) (after : earlier.tick < later.tick) :
    ¬ FirstElectionNoticeByCanon166p2 c p late later :=
  fun notice => (Nat.not_lt_of_ge (notice.2.2.2.2 early earlier occurred same)) after
#print axioms worker1_c166p2_prior_actual_notice_defeats_later_notice

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c166p2_third_day_last_tick_is_timely
    (c : ConvocationCase) notice sent (calibrated : c.timeCalibrationVerified)
    (after : notice.tick ≤ sent.tick)
    (last : sent.tick + 1 = (c.firstCountedMidnight notice).tick + 3 * 24 * c.ticksPerHour) :
    RecourseWithinThreeDaysByCanon166p2 c notice sent := ⟨calibrated,after,by omega⟩
#print axioms worker1_c166p2_third_day_last_tick_is_timely

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c166p2_after_continuous_three_day_period_is_late
    (c : ConvocationCase) notice sent
    (endPeriod : sent.tick = (c.firstCountedMidnight notice).tick + 3 * 24 * c.ticksPerHour) :
    ¬ RecourseWithinThreeDaysByCanon166p2 c notice sent :=
  fun timely => (Nat.not_lt_of_ge (by rw [endPeriod]; exact Nat.le_refl _)) timely.2.2
#print axioms worker1_c166p2_after_continuous_three_day_period_is_late

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c166p2_duty_not_actual_rescission
    (c : ConvocationCase) p (duty : MustRescindByCanon166p2 c p)
    (none : ∀ act time, ¬ c.rescinds act c.competentRescindingAuthority c.election.event.id time) :
    MustRescindByCanon166p2 c p ∧ ¬ ActualRescissionByCanon166p2 c p := by
  refine ⟨duty,?_⟩
  rintro ⟨_,act,event,time,_,_,_,_,_,rescinds⟩
  exact none act time rescinds
#print axioms worker1_c166p2_duty_not_actual_rescission

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c166p2_excessive_omission_nullity_blocks_local_validity
    (c : ConvocationCase) p (nullity : CanonLaw.Stage4.ElectionBasics.InvalidByCanon166p3 c.election) :
    ¬ ValidAgainstOmissionByCanon166p2 c p := fun valid => valid.2 nullity
#print axioms worker1_c166p2_excessive_omission_nullity_blocks_local_validity

-- CIC:166:p3@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c166p3_four_of_nine_omitted_one_absent_invalidates
    (c : ElectionCase) p (total : c.electors = 9) (omittedCount : c.overlooked = 4)
    (omitted : p ∈ c.overlookedRoster) (absent : ¬ c.actuallyPresent p) : InvalidByCanon166p3 c := by
  apply more_than_third_overlooked_and_some_absent_invalidates c _ p omitted absent
  simp [MoreThanOneThirdOverlooked, total, omittedCount]
#print axioms worker1_c166p3_four_of_nine_omitted_one_absent_invalidates

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c166p3_all_actual_omitted_attend_no_local_nullity
    (c : ElectionCase) (_many : MoreThanOneThirdOverlooked c)
    (all : ∀ p, p ∈ c.overlookedRoster → c.actuallyPresent p) : ¬ InvalidByCanon166p3 c :=
  attendance_of_all_overlooked_prevents_canon166p3_invalidity c all
#print axioms worker1_c166p3_all_actual_omitted_attend_no_local_nullity

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c166p3_three_of_nine_not_more_than_one_third
    (c : ElectionCase) (total : c.electors = 9) (omitted : c.overlooked = 3) :
    ¬ InvalidByCanon166p3 c := by
  apply exactly_one_third_cannot_trigger_canon166p3 c
  simp [total,omitted]
#print axioms worker1_c166p3_three_of_nine_not_more_than_one_third

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c166p3_same_election_omission_cannot_be_unlisted
    (c : ElectionCase) p (member : c.member p c.college)
    (omitted : c.omittedFromConvocation c.event.id p) : p ∈ c.overlookedRoster :=
  (c.overlookedExactly p).mpr ⟨member,omitted⟩
#print axioms worker1_c166p3_same_election_omission_cannot_be_unlisted

-- CIC:167:p1@reconciled
open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c167p1_presence_at_legally_announced_meeting_gives_right
    (c : ConvocationCase) p (member : p ∈ c.election.electorRoster)
    (called : LegitimateConvocationForCanon167p1 c) (present : c.election.actuallyPresent p)
    (_noVotes : c.election.ballotActsBy p = []) : VoteRightByCanon167p1 c p :=
  legitimate_call_and_presence_establish_vote_right c p member called present
#print axioms worker1_c167p1_presence_at_legally_announced_meeting_gives_right

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c167p1_wrong_announced_day_or_place_blocks_default_right
    (c : ConvocationCase) p
    (none : ∀ notice, ¬ c.specifiesDayAndPlace notice (c.dayOf c.election.event.occurredAt) c.place) :
    ¬ VoteRightByCanon167p1 c p := by
  rintro ⟨_,⟨notice,time,_,_,_,_,_,specified⟩,_⟩
  exact none notice specified
#print axioms worker1_c167p1_wrong_announced_day_or_place_blocks_default_right

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c167p1_letter_statute_does_not_authorize_proxy
    (c : ConvocationCase) p version (member : p ∈ c.election.electorRoster)
    (called : LegitimateConvocationForCanon167p1 c)
    (letter : c.applicableVotingStatute version c.election.college c.election.event.id p .letter c.election.event.occurredAt)
    (noProxy : ¬ ∃ v, c.applicableVotingStatute v c.election.college c.election.event.id p .proxy c.election.event.occurredAt) :
    VoteModePermittedByCanon167p1 c p .letter ∧ ¬ VoteModePermittedByCanon167p1 c p .proxy :=
  ⟨Or.inr ⟨member,called,Or.inl rfl,version,letter⟩,proxy_without_statutory_exception_is_excluded c p noProxy⟩
#print axioms worker1_c167p1_letter_statute_does_not_authorize_proxy

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c167p1_reviewed_no_statute_establishes_proxy_exclusion
    (c : ConvocationCase) p (review : c.statutoryModeSurveyComplete p .proxy)
    (none : ¬ ∃ v, c.applicableVotingStatute v c.election.college c.election.event.id p .proxy c.election.event.occurredAt) :
    VoteModeExcludedByCanon167p1 c p .proxy := ⟨Or.inr rfl,review,none⟩
#print axioms worker1_c167p1_reviewed_no_statute_establishes_proxy_exclusion

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c167p1_written_in_house_not_remote_statutory_permission
    (c : ConvocationCase) p : ¬ VoteModePermittedByCanon167p1 c p .writtenInHouse := by
  rintro (⟨different,_⟩ | ⟨_,_,different,_⟩)
  · cases different
  · rcases different with h | h <;> cases h
#print axioms worker1_c167p1_written_in_house_not_remote_statutory_permission

-- CIC:167:p2@reconciled
open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c167p2_sick_elector_same_house_triggers_request_duty
    (c : ConvocationCase) p (member : p ∈ c.election.electorRoster)
    (house : c.inHouse p c.house c.election.event.occurredAt)
    (unable : c.illnessPreventsAttendance p c.election.event.id c.election.event.occurredAt)
    (absent : ¬ c.election.actuallyPresent p) : WrittenVoteDutyByCanon167p2 c p :=
  ⟨member,house,unable,absent⟩
#print axioms worker1_c167p2_sick_elector_same_house_triggers_request_duty

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c167p2_illness_without_inability_no_duty
    (c : ConvocationCase) p (able : ¬ c.illnessPreventsAttendance p c.election.event.id c.election.event.occurredAt) :
    ¬ WrittenVoteDutyByCanon167p2 c p := fun duty => able duty.2.2.1
#print axioms worker1_c167p2_illness_without_inability_no_duty

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c167p2_other_house_does_not_trigger_duty
    (c : ConvocationCase) p (away : ¬ c.inHouse p c.house c.election.event.occurredAt) :
    ¬ WrittenVoteDutyByCanon167p2 c p := fun duty => away duty.2.1
#print axioms worker1_c167p2_other_house_does_not_trigger_duty

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c167p2_duty_remains_despite_missing_request
    (c : ConvocationCase) p (duty : WrittenVoteDutyByCanon167p2 c p)
    (noRequest : ∀ request time, ¬ ActualWrittenVoteRequestByCanon167p2 c p request time) :
    WrittenVoteDutyByCanon167p2 c p ∧ ¬ MeetsWrittenVoteDutyByCanon167p2 c :=
  ⟨duty,fun compliant => let ⟨request,time,actual⟩ := compliant p duty; noRequest request time actual⟩
#print axioms worker1_c167p2_duty_remains_despite_missing_request

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c167p2_actual_written_vote_requires_ballot_beyond_request
    (c : ConvocationCase) p ballot request time
    (_actual : ActualWrittenVoteRequestByCanon167p2 c p request time)
    (missing : ballot ∉ c.election.ballotActsBy p) : ¬ ActualWrittenVoteByCanon167p2 c p ballot :=
  fun vote => missing vote.2.1
#print axioms worker1_c167p2_actual_written_vote_requires_ballot_beyond_request

open CanonLaw.Stage4.ElectionConvocation in
 theorem worker1_c167p2_no_designated_teller_no_actual_request
    (c : ConvocationCase) p request time (none : ∀ teller, ¬ ActualTellerByCanon167p2 c teller time) :
    ¬ ActualWrittenVoteRequestByCanon167p2 c p request time := by
  rintro ⟨teller,event,_,_,designation,_⟩
  exact none teller designation
#print axioms worker1_c167p2_no_designated_teller_no_actual_request

-- CIC:168:main@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c168_two_titles_same_scrutiny_violate_own_name_limit
    (c : ElectionCase) p first second a b (_firstTitle : c.titleConfersVote p a)
    (_secondTitle : c.titleConfersVote p b) (firstCast : first ∈ c.ballotActsBy p)
    (secondCast : second ∈ c.ballotActsBy p) (different : first ≠ second)
    (sameScrutiny : c.ballotScrutiny first = c.ballotScrutiny second) : ¬ Canon168OneVote c :=
  distinct_own_name_ballots_in_one_scrutiny_violate_canon168 c p first second firstCast secondCast different sameScrutiny
#print axioms worker1_c168_two_titles_same_scrutiny_violate_own_name_limit

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c168_actual_vote_in_same_person_name_cannot_be_omitted
    (c : ElectionCase) p ballot event time
    (election : c.ballotOfElection ballot c.event.id) (principal : c.ballotPrincipal ballot p)
    (actualEvent : c.facts.actEvent ballot = some event) (actual : c.facts.facts.eventOccurred event time) :
    ballot ∈ c.ballotActsBy p := actual_ballot_cannot_be_omitted_from_own_name_roster c p ballot event time election principal actualEvent actual
#print axioms worker1_c168_actual_vote_in_same_person_name_cannot_be_omitted

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c168_distinct_scrutinies_local_one_vote_limit
    (first second : CanonLaw.Ontology.ActId) (round : CanonLaw.Ontology.ActId → Nat)
    (r1 : round first = 1) (r2 : round second = 2) :
    ∀ a b, a ∈ [first,second] → b ∈ [first,second] → round a = round b → a = b :=
  two_votes_in_distinct_rounds_respect_local_one_vote_rule first second round r1 r2
#print axioms worker1_c168_distinct_scrutinies_local_one_vote_limit

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c168_same_ballot_cannot_belong_to_distinct_principals
    (c : ElectionCase) act p q (first : act ∈ c.ballotActsBy p) (second : act ∈ c.ballotActsBy q) : p = q :=
  c.principalUnique act p q (c.ballotsLinked p act first).2.1 (c.ballotsLinked q act second).2.1
#print axioms worker1_c168_same_ballot_cannot_belong_to_distinct_principals

-- CIC:169:main@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c169_outsider_admission_without_cast_invalidates
    (c : ElectionCase) p time (actual : ActualAdmissionByCanon169 c p time)
    (notMember : ¬ c.memberAt p c.college time) (_noVotes : c.ballotActsBy p = []) : InvalidByCanon169 c :=
  admitted_nonmember_invalidates_under_canon169 c p time actual notMember
#print axioms worker1_c169_outsider_admission_without_cast_invalidates

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c169_later_membership_does_not_repair_earlier_outsider_admission
    (c : ElectionCase) p early (_openingMember : c.member p c.college)
    (earlyAdmission : ActualAdmissionByCanon169 c p early)
    (nonMemberAtAdmission : ¬ c.memberAt p c.college early) : InvalidByCanon169 c :=
  admitted_nonmember_invalidates_under_canon169 c p early earlyAdmission nonMemberAtAdmission
#print axioms worker1_c169_later_membership_does_not_repair_earlier_outsider_admission

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c169_member_only_admission_excludes_local_nullity
    (c : ElectionCase) (allMembers : ∀ p time, ActualAdmissionByCanon169 c p time → c.memberAt p c.college time) :
    ¬ InvalidByCanon169 c := member_only_admission_excludes_canon169_invalidity c allMembers
#print axioms worker1_c169_member_only_admission_excludes_local_nullity

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c169_actual_event_must_admit_person_to_same_election
    (c : ElectionCase) p time (noAdmission : ∀ event, ¬ c.admitsPrincipal event p c.college c.event.id) :
    ¬ ActualAdmissionByCanon169 c p time := fun ⟨event,_,admitted⟩ => noAdmission event admitted
#print axioms worker1_c169_actual_event_must_admit_person_to_same_election

-- CIC:170:main@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c170_actual_impediment_alone_triggers_local_nullity
    (c : ElectionCase) (impeded : c.freedomActuallyImpeded c.event.id) : InvalidByCanon170 c :=
  actual_impediment_invalidates_election c impeded
#print axioms worker1_c170_actual_impediment_alone_triggers_local_nullity

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c170_other_election_impediment_not_this_nullity
    (c : ElectionCase) other (_different : other ≠ c.event.id)
    (_otherImpediment : c.freedomActuallyImpeded other) (free : ¬ c.freedomActuallyImpeded c.event.id) :
    ¬ InvalidByCanon170 c := no_actual_impediment_no_canon170_invalidity c free
#print axioms worker1_c170_other_election_impediment_not_this_nullity

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c170_allegation_without_actual_impediment_not_nullity
    (c : ElectionCase) (alleged : Prop) (_allegation : alleged)
    (actualNotImpeded : ¬ c.freedomActuallyImpeded c.event.id) : ¬ InvalidByCanon170 c :=
  no_actual_impediment_no_canon170_invalidity c actualNotImpeded
#print axioms worker1_c170_allegation_without_actual_impediment_not_nullity

-- CIC:171:p1@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1_incapacity_at_cast_instant_excludes_even_if_opening_capable
    (c : VoterEligibilityFacts) p time (_openingCapable : c.capableOfHumanAct p c.election.event.occurredAt)
    (incapable : ¬ c.capableOfHumanAct p time) : ExcludedByCanon171 c p time := .incapable incapable
#print axioms worker1_c171p1_incapacity_at_cast_instant_excludes_even_if_opening_capable

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1_no_listed_ground_at_cast_excludes_local_exclusion
    (c : VoterEligibilityFacts) p time (capable : c.capableOfHumanAct p time)
    (voice : c.activeVoice p c.election.college c.election.event.id time) (noSentence : ¬ c.excommunicatedBySentence p time)
    (noDecree : ¬ c.excommunicatedByDecree p time) (noDefection : ¬ c.notoriousDefection p time) :
    ¬ ExcludedByCanon171 c p time := no_listed_ground_precludes_canon171_exclusion c p time capable voice noSentence noDecree noDefection
#print axioms worker1_c171p1_no_listed_ground_at_cast_excludes_local_exclusion

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1_exclusion_at_actual_cast_scoped_to_ballot
    (c : VoterEligibilityFacts) p ballot event time (member : ballot ∈ c.election.ballotActsBy p)
    (linked : c.election.facts.actEvent ballot = some event)
    (actual : c.election.facts.facts.eventOccurred event time) (excluded : ExcludedByCanon171 c p time) :
    ExcludedAtActualCastByCanon171 c p ballot := ⟨member,event,time,linked,actual,excluded⟩
#print axioms worker1_c171p1_exclusion_at_actual_cast_scoped_to_ballot

-- CIC:171:p1i1@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1i1_actual_human_act_incapacity_is_exclusion
    (c : VoterEligibilityFacts) p time (incapacity : ¬ c.capableOfHumanAct p time) :
    ExcludedByCanon171 c p time := incapable_person_is_excluded_from_vote c p time incapacity
#print axioms worker1_c171p1i1_actual_human_act_incapacity_is_exclusion

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1i1_earlier_incapacity_not_cast_time_incapacity
    (c : VoterEligibilityFacts) p earlier actual
    (_earlier : ¬ c.capableOfHumanAct p earlier) (capable : c.capableOfHumanAct p actual)
    (voice : c.activeVoice p c.election.college c.election.event.id actual)
    (noSentence : ¬ c.excommunicatedBySentence p actual) (noDecree : ¬ c.excommunicatedByDecree p actual)
    (noDefection : ¬ c.notoriousDefection p actual) : ¬ ExcludedByCanon171 c p actual :=
  no_listed_ground_precludes_canon171_exclusion c p actual capable voice noSentence noDecree noDefection
#print axioms worker1_c171p1i1_earlier_incapacity_not_cast_time_incapacity

-- CIC:171:p1i2@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1i2_unrelated_election_voice_not_this_election_voice
    (c : VoterEligibilityFacts) p time other (_otherVoice : c.activeVoice p c.election.college other time)
    (noVoice : ¬ c.activeVoice p c.election.college c.election.event.id time) : ExcludedByCanon171 c p time :=
  person_without_active_voice_is_excluded_from_vote c p time noVoice
#print axioms worker1_c171p1i2_unrelated_election_voice_not_this_election_voice

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1i2_voice_without_actual_vote_not_exclusion
    (c : VoterEligibilityFacts) p time (_noCast : c.election.ballotActsBy p = [])
    (voice : c.activeVoice p c.election.college c.election.event.id time)
    (capable : c.capableOfHumanAct p time) (noSentence : ¬ c.excommunicatedBySentence p time)
    (noDecree : ¬ c.excommunicatedByDecree p time) (noDefection : ¬ c.notoriousDefection p time) :
    ¬ ExcludedByCanon171 c p time := no_listed_ground_precludes_canon171_exclusion c p time capable voice noSentence noDecree noDefection
#print axioms worker1_c171p1i2_voice_without_actual_vote_not_exclusion

-- CIC:171:p1i3@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1i3_actual_judicial_sentence_current_effect_exclusion
    (c : VoterEligibilityFacts) p time act event imposedAt
    (linked : c.election.facts.actEvent act = some event)
    (occurred : c.election.facts.facts.eventOccurred event imposedAt) (before : imposedAt.tick ≤ time.tick)
    (sentence : c.excommunicationInstrument act p .judicialSentence imposedAt)
    (operative : c.operativeExcommunicationThrough act p time) : ExcludedByCanon171 c p time :=
  .sentenced ⟨act,event,imposedAt,linked,occurred,before,sentence,operative⟩
#print axioms worker1_c171p1i3_actual_judicial_sentence_current_effect_exclusion

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1i3_imposing_or_declaring_decree_independent
    (c : VoterEligibilityFacts) p time :
    (ExcommunicationThroughCanon171n3 c p time .imposingDecree → ExcludedByCanon171 c p time) ∧
    (ExcommunicationThroughCanon171n3 c p time .declaringDecree → ExcludedByCanon171 c p time) :=
  ⟨fun imposing => .decreed (Or.inl imposing),fun declaring => .decreed (Or.inr declaring)⟩
#print axioms worker1_c171p1i3_imposing_or_declaring_decree_independent

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1i3_no_operative_instrument_blocks_ground
    (c : VoterEligibilityFacts) p time (none : ∀ act, ¬ c.operativeExcommunicationThrough act p time) :
    ¬ c.excommunicatedBySentence p time ∧ ¬ c.excommunicatedByDecree p time := by
  have noKind : ∀ kind, ¬ ExcommunicationThroughCanon171n3 c p time kind := by
    rintro kind ⟨act,event,imposedAt,_,_,_,_,operative⟩
    exact none act operative
  exact ⟨noKind .judicialSentence,fun h => h.elim (noKind .imposingDecree) (noKind .declaringDecree)⟩
#print axioms worker1_c171p1i3_no_operative_instrument_blocks_ground

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1i3_undelivered_penalty_document_not_instrument_route
    (c : VoterEligibilityFacts) p time kind
    (absent : ∀ act event, c.election.facts.actEvent act = some event →
      ∀ imposedAt, c.excommunicationInstrument act p kind imposedAt → ¬ c.election.facts.facts.eventOccurred event imposedAt) :
    ¬ ExcommunicationThroughCanon171n3 c p time kind :=
  fun ⟨act,event,imposedAt,linked,actual,_,instrument,_⟩ => absent act event linked imposedAt instrument actual
#print axioms worker1_c171p1i3_undelivered_penalty_document_not_instrument_route

-- CIC:171:p1i4@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1i4_actual_notorious_church_defection_exclusion
    (c : VoterEligibilityFacts) p time (defected : c.defectedFromChurchCommunion p time)
    (notorious : c.defectionFromChurchCommunionNotorious p time) : ExcludedByCanon171 c p time :=
  notorious_defection_excludes_vote c p time ⟨defected,notorious⟩
#print axioms worker1_c171p1i4_actual_notorious_church_defection_exclusion

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1i4_notoriety_without_actual_defection_not_ground
    (c : VoterEligibilityFacts) p time (_notorious : c.defectionFromChurchCommunionNotorious p time)
    (noDefection : ¬ c.defectedFromChurchCommunion p time) : ¬ c.notoriousDefection p time :=
  fun ground => noDefection ground.1
#print axioms worker1_c171p1i4_notoriety_without_actual_defection_not_ground

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p1i4_actual_defection_without_notoriety_not_ground
    (c : VoterEligibilityFacts) p time (_defected : c.defectedFromChurchCommunion p time)
    (notNotorious : ¬ c.defectionFromChurchCommunionNotorious p time) : ¬ c.notoriousDefection p time :=
  fun ground => notNotorious ground.2
#print axioms worker1_c171p1i4_actual_defection_without_notoriety_not_ground

-- CIC:171:p2@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p2_actual_admitted_excluded_vote_null
    (c : VoterEligibilityFacts) p ballot event castTime admittedAt
    (cast : ballot ∈ c.election.ballotActsBy p)
    (linked : c.election.facts.actEvent ballot = some event)
    (actual : c.election.facts.facts.eventOccurred event castTime)
    (admitted : ActualAdmissionByCanon169 c.election p admittedAt)
    (prior : admittedAt.tick ≤ castTime.tick) (excluded : ExcludedByCanon171 c p castTime) :
    NullVoteByCanon171 c p ballot := excluded_voter_vote_null c p ballot cast event castTime admittedAt linked actual admitted prior excluded
#print axioms worker1_c171p2_actual_admitted_excluded_vote_null

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p2_no_actual_admission_blocks_this_null_vote
    (c : VoterEligibilityFacts) p ballot (none : ∀ t, ¬ ActualAdmissionByCanon169 c.election p t) :
    ¬ NullVoteByCanon171 c p ballot := by
  rintro ⟨_,event,castTime,admittedAt,_,_,admission,_,_⟩
  exact none admittedAt admission
#print axioms worker1_c171p2_no_actual_admission_blocks_this_null_vote

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p2_null_ballot_in_decisive_scrutiny_cannot_be_retained
    (c : ExcludedVoteTally) p ballot (inTally : ballot ∈ c.ballots)
    (null : NullVoteByCanon171 c.eligibility p ballot) :
    ballot ∉ c.ballots.filter (fun b => b ∉ c.nullBallots) := by
  have listed := (c.nullExactly ballot).mpr ⟨inTally,p,null⟩
  intro retained
  exact (of_decide_eq_true (List.mem_filter.mp retained).2) listed
#print axioms worker1_c171p2_null_ballot_in_decisive_scrutiny_cannot_be_retained

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p2_ballot_from_another_scrutiny_not_removed_here
    (c : ExcludedVoteTally) ballot (other : c.eligibility.election.ballotScrutiny ballot ≠ c.scrutiny) :
    ballot ∉ c.nullBallots := by
  intro listed
  have inTally := ((c.nullExactly ballot).mp listed).1
  exact other ((c.ballotsExactly ballot).mp inTally).2.1
#print axioms worker1_c171p2_ballot_from_another_scrutiny_not_removed_here

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p2_exact_remaining_required_number_precludes_exception
    (c : ExcludedVoteTally) (equal : RemainingWinnerVotesByCanon171 c = c.required) :
    Canon171NoEvidentException c := enough_votes_after_subtraction_precludes_canon171_exception c (by rw [equal]; exact Nat.le_refl _)
#print axioms worker1_c171p2_exact_remaining_required_number_precludes_exception

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p2_actual_null_ballot_and_established_insufficiency_invalidity
    (c : ExcludedVoteTally) (null : c.nullBallots ≠ []) (finding : c.evidentInsufficiencyFinding) :
    InvalidByCanon171p2 c ∧ ¬ Canon171NoEvidentException c := by
  have h := sound_evident_insufficiency_triggers_canon171_exception c null finding
  exact ⟨h.1,h.2.1⟩
#print axioms worker1_c171p2_actual_null_ballot_and_established_insufficiency_invalidity

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c171p2_incomplete_finding_review_does_not_certify_survival
    (c : ExcludedVoteTally) (null : c.nullBallots ≠ [])
    (insufficient : RemainingWinnerVotesByCanon171 c < c.required) (unreviewed : ¬ c.evidenceReviewComplete) :
    ¬ Canon171NoEvidentException c := by
  rintro (none | enough | ⟨review,_⟩)
  · exact null none
  · exact (Nat.not_lt_of_ge enough) insufficient
  · exact unreviewed review
#print axioms worker1_c171p2_incomplete_finding_review_does_not_certify_survival

-- CIC:172:p1@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p1_all_form_requirements_exclude_local_invalidities
    (c : VoteCase) (free : c.free) (noCoercion : ¬ Canon172CoercedChoice c)
    (secret : c.secret) (certain : c.certain) (absolute : c.absolute) (determined : c.determined) :
    ¬ InvalidByCanon172 c := canon172_form_excludes_its_invalidity_routes c ⟨free,noCoercion,secret,certain,absolute,determined⟩
#print axioms worker1_c172p1_all_form_requirements_exclude_local_invalidities

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p1_negative_freedom_even_without_specific_coercion_invalid
    (c : VoteCase) (notFree : ¬ c.free) (_noSpecificCoercion : ¬ Canon172CoercedChoice c) :
    InvalidByCanon172 c ∧ ¬ Canon172ValidForm c := ⟨.unfree notFree,fun valid => notFree valid.1⟩
#print axioms worker1_c172p1_negative_freedom_even_without_specific_coercion_invalid

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p1_actual_ballot_principal_not_identical_actor_requirement
    (c : VoteCase) (_different : c.castingActor ≠ CanonLaw.Ontology.SubjectId.physical c.voter) :
    c.ballot ∈ c.election.ballotActsBy c.voter := c.cast
#print axioms worker1_c172p1_actual_ballot_principal_not_identical_actor_requirement

-- CIC:172:p1i1@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p1i1_actual_direct_grave_fear_specific_person_null
    (c : VoteCase) compulsion atTime castEvent castTime person
    (actualCompulsion : c.election.facts.facts.eventOccurred compulsion atTime)
    (linked : c.election.facts.actEvent c.ballot = some castEvent)
    (actualCast : c.election.facts.facts.eventOccurred castEvent castTime)
    (prior : atTime.tick ≤ castTime.tick)
    (cause : c.causedDirectedChoice compulsion c.voter c.ballot .direct .graveFear (.one person))
    (chosen : c.choiceAttributed c.ballot person) : InvalidByCanon172 c :=
  .coerced ⟨compulsion,atTime,castEvent,castTime,.direct,.graveFear,.one person,person,actualCompulsion,linked,actualCast,prior,cause,rfl,chosen⟩
#print axioms worker1_c172p1i1_actual_direct_grave_fear_specific_person_null

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p1i1_indirect_deceit_alternative_persons_null
    (c : VoteCase) compulsion atTime castEvent castTime targets person
    (actualCompulsion : c.election.facts.facts.eventOccurred compulsion atTime)
    (linked : c.election.facts.actEvent c.ballot = some castEvent)
    (actualCast : c.election.facts.facts.eventOccurred castEvent castTime)
    (prior : atTime.tick ≤ castTime.tick)
    (cause : c.causedDirectedChoice compulsion c.voter c.ballot .indirect .deceit (.alternatives targets))
    (distinct : targets.Nodup) (several : 2 ≤ targets.length) (included : person ∈ targets)
    (chosen : c.choiceAttributed c.ballot person) : InvalidByCanon172 c :=
  .coerced ⟨compulsion,atTime,castEvent,castTime,.indirect,.deceit,.alternatives targets,person,actualCompulsion,linked,actualCast,prior,cause,⟨distinct,several,included⟩,chosen⟩
#print axioms worker1_c172p1i1_indirect_deceit_alternative_persons_null

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p1i1_no_actual_same_ballot_causal_direction_no_this_route
    (c : VoteCase) (none : ∀ event method cause target, ¬ c.causedDirectedChoice event c.voter c.ballot method cause target) :
    ¬ Canon172CoercedChoice c := by
  rintro ⟨event,atTime,castEvent,castTime,method,cause,target,person,_,_,_,_,caused,_,_⟩
  exact none event method cause target caused
#print axioms worker1_c172p1i1_no_actual_same_ballot_causal_direction_no_this_route

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p1i1_one_person_not_multiple_disjunctive_targets
    (p q : CanonLaw.Ontology.PhysicalPersonId) : ¬ (DirectedChoice.alternatives [p]).includes q := by
  simp [DirectedChoice.includes]
#print axioms worker1_c172p1i1_one_person_not_multiple_disjunctive_targets

-- CIC:172:p1i2@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p1i2_all_actual_conditions_preelection_absolute
    (c : VoteCase) (before : ∀ condition, condition ∈ c.attachedConditions →
      condition.attachedAt.tick < c.election.event.occurredAt.tick) : c.absolute := by
  unfold VoteCase.absolute effectiveConditionsUnder172
  have filteredEmpty (conditions : List VoteCondition)
      (earlier : ∀ condition ∈ conditions, condition.attachedAt.tick < c.election.event.occurredAt.tick) :
      conditions.filter (fun condition => c.election.event.occurredAt.tick ≤ condition.attachedAt.tick) = [] := by
    induction conditions with
    | nil => rfl
    | cons condition rest ih =>
        have first := earlier condition (by simp)
        have restEarlier : ∀ x ∈ rest, x.attachedAt.tick < c.election.event.occurredAt.tick :=
          fun x member => earlier x (List.mem_cons_of_mem _ member)
        rw [List.filter_cons, if_neg (fun h => (Nat.not_le_of_gt first) (of_decide_eq_true h)), ih restEarlier]
  exact filteredEmpty c.attachedConditions before
#print axioms worker1_c172p1i2_all_actual_conditions_preelection_absolute

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p1i2_condition_at_opening_prevents_absolute_vote
    (c : VoteCase) (condition : VoteCondition) (actual : condition ∈ c.attachedConditions)
    (atOpening : condition.attachedAt = c.election.event.occurredAt) :
    ¬ c.absolute ∧ InvalidByCanon172 c := by
  have included : condition ∈ effectiveConditionsUnder172 c := by
    apply List.mem_filter.mpr
    exact ⟨actual,by rw [atOpening]; simp⟩
  have nonAbsolute : ¬ c.absolute := by
    intro absolute
    change effectiveConditionsUnder172 c = [] at absolute
    rw [absolute] at included
    exact List.not_mem_nil included
  exact ⟨nonAbsolute,.conditional nonAbsolute⟩
#print axioms worker1_c172p1i2_condition_at_opening_prevents_absolute_vote

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p1i2_form_requirements_are_conjunctive
    (c : VoteCase) (defect : ¬ c.secret ∨ ¬ c.certain ∨ ¬ c.absolute ∨ ¬ c.determined) :
    InvalidByCanon172 c := missing_vote_formality_invalidates c defect
#print axioms worker1_c172p1i2_form_requirements_are_conjunctive

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p1i2_actual_condition_on_other_ballot_not_in_roster
    (c : VoteCase) (condition : VoteCondition) (other : ¬ c.attachesConditionTo condition c.ballot) :
    condition ∉ c.attachedConditions := fun member => other ((c.conditionsExactly condition).mp member).1
#print axioms worker1_c172p1i2_actual_condition_on_other_ballot_not_in_roster
