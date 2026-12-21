import CanonLaw.Stage4.Governance

/-! Local witness scope: CIC 1983 cc.145–196. Provision, officeholding and
competence are separate. Election procedure remains largely unresolved. -/
namespace CanonLaw.Stage4.Offices

open CanonLaw.Ontology

structure OfficeDefinition where
  identity : OfficeId
  stableFunction : Prop
  constitutedByOrdinance : Prop
  spiritualPurpose : Prop
  incompatibleWith : OfficeId → Prop

def officeClassification (o : OfficeDefinition) : Prop :=
  o.stableFunction ∧ o.constitutedByOrdinance ∧ o.spiritualPurpose

inductive ProvisionRoute where
  | freeConferral
  /-- The canonically effective institution or appointment after presentation, not mere physical installation. -/
  | presentationAndInstallation
  | electionAndConfirmation | postulationAndAdmission
  | simpleElectionAndAcceptance
  deriving Repr, DecidableEq

structure OfficeProvision where
  office : OfficeDefinition
  candidate : PhysicalPersonId
  authority : SubjectId
  route : ProvisionRoute
  authorityCompetent : Prop
  officeVacant : Prop
  candidateSuitable : Prop
  candidateInCommunion : Prop
  routeCompleted : Prop

def provisionGround (p : OfficeProvision) : Prop :=
  p.authorityCompetent ∧ p.officeVacant ∧ p.candidateSuitable ∧
    p.candidateInCommunion ∧ p.routeCompleted

theorem nonvacancy_blocks_provision (p : OfficeProvision)
    (occupied : ¬ p.officeVacant) : ¬ provisionGround p := by
  intro h
  exact occupied h.2.1

theorem election_without_required_completion_not_provision
    (p : OfficeProvision) (missing : ¬ p.routeCompleted) :
    ¬ provisionGround p := by
  intro h
  exact missing h.2.2.2.2

def simultaneouslyHoldable (a b : OfficeDefinition) : Prop :=
  ¬ a.incompatibleWith b.identity ∧ ¬ b.incompatibleWith a.identity

theorem declared_incompatibility_blocks_joint_holding
    (a b : OfficeDefinition) (h : a.incompatibleWith b.identity) :
    ¬ simultaneouslyHoldable a b := by
  intro joint
  exact joint.1 h

inductive LossCause where
  | termExpired | ageReached | resignation | transfer | removal | privation
  deriving Repr, DecidableEq

structure OfficeLoss where
  cause : LossCause
  competentWrittenNotice : Prop
  resignationDefect : Prop

def termOrAgeLossEffective (l : OfficeLoss) : Prop :=
  (l.cause = .termExpired ∨ l.cause = .ageReached) ∧
    l.competentWrittenNotice

theorem elapsed_term_without_notice_not_effective (l : OfficeLoss)
    (noNotice : ¬ l.competentWrittenNotice) :
    ¬ termOrAgeLossEffective l := by
  intro h
  exact noNotice h.2

end CanonLaw.Stage4.Offices
