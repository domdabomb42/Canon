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

structure OfficeConstitutionCase where
  office : OfficeDefinition
  source : ConstitutingOrdinance
  constitutes : ConstitutingOrdinance → OfficeId → Prop
  identifiedConstitution : constitutes source office.identity
  stableFunctionAt : OfficeId → Prop
  spiritualPurposeOf : OfficeId → Prop
  legacyStableCoherent : stableFunctionAt office.identity ↔ office.stableFunction
  legacyPurposeCoherent : spiritualPurposeOf office.identity ↔ office.spiritualPurpose
  legacyOrdinanceCoherent : constitutes source office.identity →
    office.constitutedByOrdinance

def IsOfficeByCanon145p1 (c : OfficeConstitutionCase) : Prop :=
  c.constitutes c.source c.office.identity ∧
    c.stableFunctionAt c.office.identity ∧
    c.spiritualPurposeOf c.office.identity

theorem stable_spiritual_function_from_identified_ordinance_is_office
    (c : OfficeConstitutionCase)
    (stable : c.stableFunctionAt c.office.identity)
    (spiritual : c.spiritualPurposeOf c.office.identity) :
    IsOfficeByCanon145p1 c :=
  ⟨c.identifiedConstitution, stable, spiritual⟩

theorem canon145_office_uses_existing_office_classification
    (c : OfficeConstitutionCase)
    (office : IsOfficeByCanon145p1 c) :
    officeClassification c.office := by
  exact ⟨(c.legacyStableCoherent).mp office.2.1,
    c.legacyOrdinanceCoherent office.1,
    (c.legacyPurposeCoherent).mp office.2.2⟩

inductive OfficeNormSource where
  | constitutingLaw (law : VersionId)
  | constitutingAndConferringDecree (decree : ActId)

structure OfficeNormCase where
  office : OfficeDefinition
  source : OfficeNormSource
  lawConstitutes : VersionId → OfficeId → Prop
  decreeConstitutes : ActId → OfficeId → Prop
  decreeConfers : ActId → OfficeId → Prop
  competentDecreeIssuer : ActId → Prop
  definesRight : OfficeNormSource → OfficeId → String → Prop
  definesObligation : OfficeNormSource → OfficeId → String → Prop

def SourcePermittedByCanon145p2 (c : OfficeNormCase) : Prop :=
  match c.source with
  | .constitutingLaw law => c.lawConstitutes law c.office.identity
  | .constitutingAndConferringDecree decree =>
      c.decreeConstitutes decree c.office.identity ∧
      c.decreeConfers decree c.office.identity ∧
      c.competentDecreeIssuer decree

def ProperOfficeRightByCanon145p2 (c : OfficeNormCase)
    (right : String) : Prop :=
  SourcePermittedByCanon145p2 c ∧
    c.definesRight c.source c.office.identity right

def ProperOfficeObligationByCanon145p2 (c : OfficeNormCase)
    (obligation : String) : Prop :=
  SourcePermittedByCanon145p2 c ∧
    c.definesObligation c.source c.office.identity obligation

theorem unconnected_source_cannot_define_proper_office_right
    (c : OfficeNormCase) (right : String)
    (notPermitted : ¬ SourcePermittedByCanon145p2 c) :
    ¬ ProperOfficeRightByCanon145p2 c right := by
  intro proper
  exact notPermitted proper.1

structure ProvisionEvents where
  provision : OfficeProvision
  freeConferral : ActId → OfficeId → PhysicalPersonId → Prop
  presentation : ActId → OfficeId → PhysicalPersonId → Prop
  installation : ActId → OfficeId → PhysicalPersonId → Prop
  election : ActId → OfficeId → PhysicalPersonId → Prop
  confirmation : ActId → OfficeId → PhysicalPersonId → Prop
  postulation : ActId → OfficeId → PhysicalPersonId → Prop
  admission : ActId → OfficeId → PhysicalPersonId → Prop
  acceptance : ActId → PhysicalPersonId → Prop
  byCompetentAuthority : ActId → SubjectId → Prop
  occurredAt : ActId → Instant → Prop
  noConfirmationRequired : OfficeId → Prop

inductive CompletedRouteByCanon147 (c : ProvisionEvents) : Prop where
  | freeConferral (act : ActId) :
      c.provision.route = .freeConferral →
      c.freeConferral act c.provision.office.identity c.provision.candidate →
      c.byCompetentAuthority act c.provision.authority →
      (∃ t, c.occurredAt act t) → CompletedRouteByCanon147 c
  | presentationInstallation (present install : ActId)
      (presentTime installTime : Instant) :
      c.provision.route = .presentationAndInstallation →
      c.presentation present c.provision.office.identity c.provision.candidate →
      c.installation install c.provision.office.identity c.provision.candidate →
      c.byCompetentAuthority install c.provision.authority →
      c.occurredAt present presentTime → c.occurredAt install installTime →
      presentTime.tick ≤ installTime.tick → CompletedRouteByCanon147 c
  | electionConfirmation (elect confirm : ActId)
      (electTime confirmTime : Instant) :
      c.provision.route = .electionAndConfirmation →
      c.election elect c.provision.office.identity c.provision.candidate →
      c.confirmation confirm c.provision.office.identity c.provision.candidate →
      c.byCompetentAuthority confirm c.provision.authority →
      c.occurredAt elect electTime → c.occurredAt confirm confirmTime →
      electTime.tick ≤ confirmTime.tick → CompletedRouteByCanon147 c
  | postulationAdmission (postulate admissionAct : ActId)
      (postulateTime admitTime : Instant) :
      c.provision.route = .postulationAndAdmission →
      c.postulation postulate c.provision.office.identity c.provision.candidate →
      c.admission admissionAct c.provision.office.identity c.provision.candidate →
      c.byCompetentAuthority admissionAct c.provision.authority →
      c.occurredAt postulate postulateTime →
      c.occurredAt admissionAct admitTime →
      postulateTime.tick ≤ admitTime.tick → CompletedRouteByCanon147 c
  | simpleElectionAcceptance (elect accept : ActId)
      (electTime acceptTime : Instant) :
      c.provision.route = .simpleElectionAndAcceptance →
      c.noConfirmationRequired c.provision.office.identity →
      c.election elect c.provision.office.identity c.provision.candidate →
      c.acceptance accept c.provision.candidate →
      c.occurredAt elect electTime → c.occurredAt accept acceptTime →
      electTime.tick ≤ acceptTime.tick → CompletedRouteByCanon147 c

/-- C.146's necessary gate combines the identified canonical route with
the other preexisting office-provision prerequisites. -/
def Canon146AcquisitionPrerequisites (c : ProvisionEvents) : Prop :=
  CompletedRouteByCanon147 c ∧ provisionGround c.provision

theorem election_without_confirmation_and_acceptance_not_complete
    (c : ProvisionEvents)
    (route : c.provision.route = .simpleElectionAndAcceptance)
    (noAcceptance : ∀ act, ¬ c.acceptance act c.provision.candidate) :
    ¬ CompletedRouteByCanon147 c := by
  intro completed
  cases completed with
  | freeConferral _ other _ _ _ => cases (route.symm.trans other)
  | presentationInstallation _ _ _ _ other _ _ _ _ _ _ =>
      cases (route.symm.trans other)
  | electionConfirmation _ _ _ _ other _ _ _ _ _ _ =>
      cases (route.symm.trans other)
  | postulationAdmission _ _ _ _ other _ _ _ _ _ _ =>
      cases (route.symm.trans other)
  | simpleElectionAcceptance _ accept _ _ _ _ _ accepted _ _ _ =>
      exact noAcceptance accept accepted

theorem identified_simple_election_and_acceptance_completes_canon147_route
    (c : ProvisionEvents) (elect accept : ActId)
    (electTime acceptTime : Instant)
    (route : c.provision.route = .simpleElectionAndAcceptance)
    (noConfirmation : c.noConfirmationRequired c.provision.office.identity)
    (election : c.election elect c.provision.office.identity c.provision.candidate)
    (acceptance : c.acceptance accept c.provision.candidate)
    (electAt : c.occurredAt elect electTime)
    (acceptAt : c.occurredAt accept acceptTime)
    (order : electTime.tick ≤ acceptTime.tick) :
    CompletedRouteByCanon147 c :=
  .simpleElectionAcceptance elect accept electTime acceptTime route
    noConfirmation election acceptance electAt acceptAt order

theorem no_canonical_route_no_canon146_acquisition_prerequisite
    (c : ProvisionEvents) (noRoute : ¬ CompletedRouteByCanon147 c) :
    ¬ Canon146AcquisitionPrerequisites c := by
  intro acquisition
  exact noRoute acquisition.1

end CanonLaw.Stage4.CanonicalOfficeProvision
