import CanonLaw.Stage4.GroupPresentationRoutes
import CanonLaw.Stage4.CanonicalOfficeProvision

/-! C.158 §2 calls for the applicable election procedure when selecting the
person to present. Canonical institution after presentation remains an
independent juridic act under cc.146–147 and 163. Office effects under c.178
are conditional upon an independently established canonical office election. -/
namespace CanonLaw.Stage4.GroupPresentationAftermath

open CanonLaw.Ontology
open CanonLaw.Stage4.GroupPresentationRoutes
open CanonLaw.Stage4.CanonicalOfficeProvision

structure AftermathCase where
  group : DemonstratedGroupDesignation

inductive OfficeAcquiredFromDesignationAloneByCanon158p2
    (_c : AftermathCase) : Prop

theorem designation_alone_does_not_acquire_office (c : AftermathCase) :
    ¬ OfficeAcquiredFromDesignationAloneByCanon158p2 c := by
  intro acquired
  cases acquired

structure InstitutionAfterDesignationCase where
  group : DemonstratedGroupDesignation
  provision : ProvisionEvents
  sameOffice : provision.provision.office.identity = group.route.presentation.office
  sameCandidate : provision.provision.candidate = group.route.presentation.candidate
  sameAuthority : provision.provision.authority = group.route.presentation.installer
  institutionRoute : provision.provision.route = .presentationAndInstallation
  sameFacts : provision.facts.facts = group.route.presentation.facts
  linkedPresentation : provision.presentation group.route.presentation.presentation
    provision.provision.office.identity provision.provision.candidate

def ActualInstitutionAfterGroupDesignation (c : InstitutionAfterDesignationCase) : Prop :=
  PresentationAndElectionTime.TimelyByCanon158p1 c.group.route.presentation ∧
  ∃ time,
    c.provision.institution c.provision.provisionAct c.group.route.presentation.presentation
      c.provision.provision.office.identity c.provision.provision.candidate ∧
    c.provision.competentProvisionAt time ∧
    c.provision.priorActAt c.group.route.presentation.presentation
      c.group.route.presentation.presentedAt time ∧
    c.provision.occurredAt c.provision.provisionAct time ∧
    time.tick ≤ c.provision.assessment.tick ∧
    c.provision.canonicallyProvides c.provision.provisionAct
      c.provision.provision.office.identity c.provision.provision.candidate time

theorem actual_institution_supports_canonical_provision_gate
    (c : InstitutionAfterDesignationCase) (actual : ActualInstitutionAfterGroupDesignation c) :
    Canon146AcquisitionPrerequisites c.provision := by
  obtain ⟨_,time,instituted,competent,prior,occurred,before,canonical⟩ := actual
  exact ⟨.presentationInstitution c.group.route.presentation.presentation
    c.group.route.presentation.presentedAt time c.institutionRoute c.linkedPresentation instituted competent
    prior occurred before,⟨time,occurred,before,canonical⟩⟩

theorem institution_requires_same_actual_presentation
    (c : InstitutionAfterDesignationCase) (actual : ActualInstitutionAfterGroupDesignation c) :
    PresentationAndElectionTime.ActualPresentationByCanon158p1 c.group.route.presentation :=
  actual.1.1

/-- A legal title independently established by a canonical office election
may call for c.178. The designation is not that title by itself. -/
structure IndependentOfficeElectionCase where
  group : DemonstratedGroupDesignation
  accepted : ElectionAcceptance.AcceptedElectionCase
  samePerson : accepted.person = group.route.presentation.candidate
  sameOffice : accepted.office = group.route.presentation.office
  independentlyQualifiesAsOfficeElection : EventId → OfficeId → PhysicalPersonId → Prop

def ConditionalOfficeEffectFromIndependentElection
    (c : IndependentOfficeElectionCase) (t : Instant)
    (outcome : ElectionAcceptance.Canon178Outcome) : Prop :=
  c.independentlyQualifiesAsOfficeElection c.accepted.resultEvent
    c.accepted.office c.accepted.person ∧
  ElectionAcceptance.Canon178Effect c.accepted t outcome

theorem independent_office_election_can_have_canon178_effect
    (c : IndependentOfficeElectionCase)
    (qualifies : c.independentlyQualifiesAsOfficeElection c.accepted.resultEvent
      c.accepted.office c.accepted.person)
    (title : ElectionAcceptance.AcceptedElectionTitleByCanon178 c.accepted)
    (review : c.accepted.confirmationSurveyComplete)
    (noConfirmation : ¬ c.accepted.confirmationRequired) :
    ConditionalOfficeEffectFromIndependentElection c c.accepted.acceptanceEvent.occurredAt
      .fullOffice :=
  ⟨qualifies, ElectionAcceptance.accepted_election_without_confirmation_gives_office_immediately
    c.accepted title review noConfirmation⟩

end CanonLaw.Stage4.GroupPresentationAftermath
