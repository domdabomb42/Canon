import CanonLaw.Stage4.Offices
import CanonLaw.Sources.Identity

/-! Cc.145–147, local witness in
`data/processed/reconciled-candidate-inventory.json`. A stable office,
its constituting source, a completed route of provision and valid acquisition
are separate. This file gives c.146's necessary gate, not an automatic
judgment that provision or acquisition is legally valid. -/
namespace CanonLaw.Stage4.CanonicalOfficeProvision

open CanonLaw.Ontology
open CanonLaw.Stage4.Offices

inductive ConstitutingOrdinance where
  | divine (source : String)
  | ecclesiastical (source : VersionId)
  | ecclesiasticalDecree (source : ActId)

structure OfficeConstitutionCase where
  office : OfficeDefinition
  source : ConstitutingOrdinance
  constitutes : ConstitutingOrdinance → OfficeId → Prop
  stableConstitution : ConstitutingOrdinance → OfficeId → Prop
  spiritualPurposeOf : OfficeId → Prop
  legacyStableCoherent : ∀ source, constitutes source office.identity →
    stableConstitution source office.identity → office.stableFunction
  legacyPurposeCoherent : spiritualPurposeOf office.identity ↔ office.spiritualPurpose
  legacyOrdinanceCoherent : ∀ source, constitutes source office.identity →
    office.constitutedByOrdinance

def IsOfficeByCanon145p1 (c : OfficeConstitutionCase) : Prop :=
  (∃ source, c.constitutes source c.office.identity ∧
    c.stableConstitution source c.office.identity) ∧
    c.spiritualPurposeOf c.office.identity

theorem stable_spiritual_function_from_identified_ordinance_is_office
    (c : OfficeConstitutionCase) (source : ConstitutingOrdinance)
    (constituted : c.constitutes source c.office.identity)
    (stable : c.stableConstitution source c.office.identity)
    (spiritual : c.spiritualPurposeOf c.office.identity) :
    IsOfficeByCanon145p1 c :=
  ⟨⟨source,constituted,stable⟩,spiritual⟩

theorem canon145_office_uses_existing_office_classification
    (c : OfficeConstitutionCase)
    (office : IsOfficeByCanon145p1 c) :
    officeClassification c.office := by
  obtain ⟨⟨source,constituted,stable⟩,spiritual⟩ := office
  exact ⟨c.legacyStableCoherent source constituted stable,
    c.legacyOrdinanceCoherent source constituted,
    c.legacyPurposeCoherent.mp spiritual⟩

inductive OfficeNormSource where
  | constitutingLaw (law : VersionId)
  | constitutingAndConferringDecree (decree : ActId)

structure OfficeNormCase where
  constitution : OfficeConstitutionCase
  ecclesiasticalOffice : IsOfficeByCanon145p1 constitution
  source : OfficeNormSource
  facts : CoherentFacts
  lawConstitutes : VersionId → OfficeId → Prop
  decreeConstitutes : ActId → OfficeId → Instant → Prop
  decreeConfers : ActId → OfficeId → PhysicalPersonId → Instant → Prop
  competentDecreeIssuer : SubjectId → ActId → OfficeId → Instant → Prop
  definesRight : OfficeNormSource → OfficeId → String → Prop
  definesObligation : OfficeNormSource → OfficeId → String → Prop

def OfficeNormCase.office (c : OfficeNormCase) : OfficeDefinition :=
  c.constitution.office

def SourcePermittedByCanon145p2 (c : OfficeNormCase) (source : OfficeNormSource) : Prop :=
  match source with
  | .constitutingLaw law => c.lawConstitutes law c.office.identity
  | .constitutingAndConferringDecree decree =>
      ∃ event time issuer recipient,
        c.facts.actEvent decree = some event ∧
        c.facts.facts.eventOccurred event time ∧
        c.facts.facts.participant decree issuer .actor ∧
        c.decreeConstitutes decree c.office.identity time ∧
        c.decreeConfers decree c.office.identity recipient time ∧
        c.competentDecreeIssuer issuer decree c.office.identity time

def ProperOfficeRightByCanon145p2 (c : OfficeNormCase)
    (right : String) : Prop :=
  ∃ source, SourcePermittedByCanon145p2 c source ∧
    c.definesRight source c.office.identity right

def ProperOfficeObligationByCanon145p2 (c : OfficeNormCase)
    (obligation : String) : Prop :=
  ∃ source, SourcePermittedByCanon145p2 c source ∧
    c.definesObligation source c.office.identity obligation

theorem unconnected_source_cannot_define_proper_office_right
    (c : OfficeNormCase) (right : String)
    (notPermitted : ∀ source, c.definesRight source c.office.identity right →
      ¬ SourcePermittedByCanon145p2 c source) :
    ¬ ProperOfficeRightByCanon145p2 c right := by
  rintro ⟨source,permitted,defined⟩
  exact notPermitted source defined permitted

structure ProvisionEvents where
  provision : OfficeProvision
  facts : CoherentFacts
  provisionAct : ActId
  assessment : Instant
  canonicallyProvides : ActId → OfficeId → PhysicalPersonId → Instant → Prop
  freeConferral : ActId → OfficeId → PhysicalPersonId → Prop
  presentation : ActId → OfficeId → PhysicalPersonId → Prop
  institution : ActId → ActId → OfficeId → PhysicalPersonId → Prop
  election : ActId → OfficeId → PhysicalPersonId → Prop
  confirmation : ActId → ActId → OfficeId → PhysicalPersonId → Prop
  postulation : ActId → OfficeId → PhysicalPersonId → Prop
  admission : ActId → ActId → OfficeId → PhysicalPersonId → Prop
  acceptance : ActId → ActId → OfficeId → PhysicalPersonId → Prop
  byCompetentEcclesiasticalAuthority : ActId → SubjectId → OfficeId → Instant → Prop
  precedes : ActId → ActId → Prop
  precedenceDistinct : ∀ earlier later, precedes earlier later → earlier ≠ later
  confirmationRequired : ActId → OfficeId → Instant → Prop
  confirmationSurveyComplete : ActId → OfficeId → Instant → Prop

def ProvisionEvents.occurredAt (c : ProvisionEvents) (act : ActId) (time : Instant) : Prop :=
  ∃ event, c.facts.actEvent act = some event ∧ c.facts.facts.eventOccurred event time

def ProvisionEvents.competentProvisionAt (c : ProvisionEvents) (time : Instant) : Prop :=
  c.facts.facts.participant c.provisionAct c.provision.authority .actor ∧
  c.byCompetentEcclesiasticalAuthority c.provisionAct c.provision.authority
    c.provision.office.identity time

def ProvisionEvents.priorActAt (c : ProvisionEvents)
    (act : ActId) (earlier completion : Instant) : Prop :=
  c.occurredAt act earlier ∧ c.precedes act c.provisionAct ∧
  earlier.tick ≤ completion.tick

def ProvisionEvents.noConfirmationRequired (c : ProvisionEvents) (elect : ActId)
    (time : Instant) : Prop :=
  c.confirmationSurveyComplete elect c.provision.office.identity time ∧
  ¬ c.confirmationRequired elect c.provision.office.identity time

inductive CompletedRouteByCanon147 (c : ProvisionEvents) : Prop where
  | freeConferral (time : Instant) :
      c.provision.route = .freeConferral →
      c.freeConferral c.provisionAct c.provision.office.identity c.provision.candidate →
      c.competentProvisionAt time → c.occurredAt c.provisionAct time →
      time.tick ≤ c.assessment.tick → CompletedRouteByCanon147 c
  | presentationInstitution (present : ActId) (presentTime institutionTime : Instant) :
      c.provision.route = .presentationAndInstallation →
      c.presentation present c.provision.office.identity c.provision.candidate →
      c.institution c.provisionAct present c.provision.office.identity c.provision.candidate →
      c.competentProvisionAt institutionTime →
      c.priorActAt present presentTime institutionTime →
      c.occurredAt c.provisionAct institutionTime →
      institutionTime.tick ≤ c.assessment.tick → CompletedRouteByCanon147 c
  | electionConfirmation (elect : ActId) (electTime confirmTime : Instant) :
      c.provision.route = .electionAndConfirmation →
      c.election elect c.provision.office.identity c.provision.candidate →
      c.confirmation c.provisionAct elect c.provision.office.identity c.provision.candidate →
      c.competentProvisionAt confirmTime →
      c.priorActAt elect electTime confirmTime →
      c.occurredAt c.provisionAct confirmTime →
      confirmTime.tick ≤ c.assessment.tick → CompletedRouteByCanon147 c
  | postulationAdmission (postulate : ActId) (postulateTime admitTime : Instant) :
      c.provision.route = .postulationAndAdmission →
      c.postulation postulate c.provision.office.identity c.provision.candidate →
      c.admission c.provisionAct postulate c.provision.office.identity c.provision.candidate →
      c.competentProvisionAt admitTime →
      c.priorActAt postulate postulateTime admitTime →
      c.occurredAt c.provisionAct admitTime →
      admitTime.tick ≤ c.assessment.tick → CompletedRouteByCanon147 c
  | simpleElectionAcceptance (elect : ActId) (electTime acceptTime : Instant) :
      c.provision.route = .simpleElectionAndAcceptance →
      c.noConfirmationRequired elect electTime →
      c.election elect c.provision.office.identity c.provision.candidate →
      c.acceptance c.provisionAct elect c.provision.office.identity c.provision.candidate →
      c.facts.facts.participant c.provisionAct (.physical c.provision.candidate) .actor →
      c.priorActAt elect electTime acceptTime →
      c.occurredAt c.provisionAct acceptTime →
      acceptTime.tick ≤ c.assessment.tick → CompletedRouteByCanon147 c

theorem completed_route_identifies_actual_provision_event
    (c : ProvisionEvents) (completed : CompletedRouteByCanon147 c) :
    ∃ time, c.occurredAt c.provisionAct time ∧ time.tick ≤ c.assessment.tick := by
  cases completed with
  | freeConferral time _ _ _ occurred before => exact ⟨time,occurred,before⟩
  | presentationInstitution _ _ time _ _ _ _ _ occurred before => exact ⟨time,occurred,before⟩
  | electionConfirmation _ _ time _ _ _ _ _ occurred before => exact ⟨time,occurred,before⟩
  | postulationAdmission _ _ time _ _ _ _ _ occurred before => exact ⟨time,occurred,before⟩
  | simpleElectionAcceptance _ _ time _ _ _ _ _ _ occurred before => exact ⟨time,occurred,before⟩

/-- The canonical provision must be actual and for this office and candidate.
An earlier or later disciplinary qualification is not independently a validity bar. -/
def CanonicalProvisionByCanon146 (c : ProvisionEvents) : Prop :=
  ∃ time, c.occurredAt c.provisionAct time ∧ time.tick ≤ c.assessment.tick ∧
    c.canonicallyProvides c.provisionAct c.provision.office.identity c.provision.candidate time

/-- C.146 supplies a necessary canonical-provision gate, not sufficient proof
of actual acquisition or all validity requirements. -/
def Canon146AcquisitionPrerequisites (c : ProvisionEvents) : Prop :=
  CompletedRouteByCanon147 c ∧ CanonicalProvisionByCanon146 c

theorem no_identified_canonical_provision_blocks_canon146
    (c : ProvisionEvents) (noProvision : ¬ CanonicalProvisionByCanon146 c) :
    ¬ Canon146AcquisitionPrerequisites c :=
  fun gate => noProvision gate.2

theorem election_without_confirmation_and_acceptance_not_complete
    (c : ProvisionEvents)
    (route : c.provision.route = .simpleElectionAndAcceptance)
    (noAcceptance : ∀ elect, ¬ c.acceptance c.provisionAct elect
      c.provision.office.identity c.provision.candidate) :
    ¬ CompletedRouteByCanon147 c := by
  intro completed
  cases completed with
  | freeConferral _ other _ _ _ _ => cases (route.symm.trans other)
  | presentationInstitution _ _ _ other _ _ _ _ _ _ =>
      cases (route.symm.trans other)
  | electionConfirmation _ _ _ other _ _ _ _ _ _ =>
      cases (route.symm.trans other)
  | postulationAdmission _ _ _ other _ _ _ _ _ _ =>
      cases (route.symm.trans other)
  | simpleElectionAcceptance elect _ _ _ _ _ accepted _ _ _ _ =>
      exact noAcceptance elect accepted

theorem identified_simple_election_and_acceptance_completes_canon147_route
    (c : ProvisionEvents) (elect : ActId)
    (electTime acceptTime : Instant)
    (route : c.provision.route = .simpleElectionAndAcceptance)
    (noConfirmation : c.noConfirmationRequired elect electTime)
    (election : c.election elect c.provision.office.identity c.provision.candidate)
    (acceptance : c.acceptance c.provisionAct elect c.provision.office.identity c.provision.candidate)
    (actor : c.facts.facts.participant c.provisionAct (.physical c.provision.candidate) .actor)
    (prior : c.priorActAt elect electTime acceptTime)
    (acceptAt : c.occurredAt c.provisionAct acceptTime)
    (before : acceptTime.tick ≤ c.assessment.tick) :
    CompletedRouteByCanon147 c :=
  .simpleElectionAcceptance elect electTime acceptTime route
    noConfirmation election acceptance actor prior acceptAt before

theorem no_canonical_route_no_canon146_acquisition_prerequisite
    (c : ProvisionEvents) (noRoute : ¬ CompletedRouteByCanon147 c) :
    ¬ Canon146AcquisitionPrerequisites c := by
  intro acquisition
  exact noRoute acquisition.1

end CanonLaw.Stage4.CanonicalOfficeProvision
