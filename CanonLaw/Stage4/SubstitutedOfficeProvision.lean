import CanonLaw.Stage4.Offices

/-! C.155, local witness in
`data/processed/reconciled-candidate-inventory.json`. Substitution for a
negligent or impeded provider gives no derivative power over the appointee;
the appointee's juridic condition is transported from the ordinary provision
model, without asserting that every proposed provision is complete. -/
namespace CanonLaw.Stage4.SubstitutedOfficeProvision

open CanonLaw.Ontology
open CanonLaw.Stage4.Offices

structure SubstitutedProvisionCase (StatusClaim : Type) where
  provision : OfficeProvision
  facts : CoherentFacts
  conferralAct : ActId
  conferralTime : Instant
  ordinaryProvider : SubjectId
  substituteProvider : SubjectId
  distinctProviders : substituteProvider ≠ ordinaryProvider
  substituteIsActor : provision.authority = substituteProvider
  ordinaryNegligentOrImpeded : OfficeId → SubjectId → Instant → Prop
  lawfulSubstitutionFor : ActId → SubjectId → SubjectId → OfficeId → Instant → Prop
  confersOffice : ActId → SubjectId → PhysicalPersonId → OfficeId → Instant → Prop
  ordinaryStatus : PhysicalPersonId → OfficeId → Instant → StatusClaim → Prop

def QualifiedSubstitution {S : Type}
    (c : SubstitutedProvisionCase S) : Prop :=
  c.ordinaryNegligentOrImpeded c.provision.office.identity c.ordinaryProvider c.conferralTime ∧
  c.lawfulSubstitutionFor c.conferralAct c.substituteProvider c.ordinaryProvider
    c.provision.office.identity c.conferralTime

def ActualSubstitutedConferral {S : Type} (c : SubstitutedProvisionCase S) : Prop :=
  QualifiedSubstitution c ∧
  (∃ event, c.facts.actEvent c.conferralAct = some event ∧
    c.facts.facts.eventOccurred event c.conferralTime) ∧
  c.facts.facts.participant c.conferralAct c.substituteProvider .actor ∧
  c.confersOffice c.conferralAct c.substituteProvider c.provision.candidate
    c.provision.office.identity c.conferralTime

inductive StatusAfterSubstitutedProvision {S : Type}
    (c : SubstitutedProvisionCase S) (claim : S) : Prop where
  | ordinaryEquivalent :
      ActualSubstitutedConferral c →
      c.ordinaryStatus c.provision.candidate c.provision.office.identity c.conferralTime claim →
      StatusAfterSubstitutedProvision c claim

/-- This is the absence of power derived from this actual conferral over its
appointee; it does not exclude independent titles of governance power. -/
inductive NoDerivativePowerByCanon155 {S : Type}
    (c : SubstitutedProvisionCase S) : Prop where
  | substitutionAlone :
      ActualSubstitutedConferral c →
      NoDerivativePowerByCanon155 c

theorem substitute_does_not_gain_power_from_this_conferral
    {S : Type} (c : SubstitutedProvisionCase S)
    (substituted : ActualSubstitutedConferral c) :
    NoDerivativePowerByCanon155 c :=
  .substitutionAlone substituted

theorem substituted_appointee_receives_ordinary_status
    {S : Type} (c : SubstitutedProvisionCase S) (claim : S)
    (substituted : ActualSubstitutedConferral c)
    (ordinary : c.ordinaryStatus c.provision.candidate
      c.provision.office.identity c.conferralTime claim) :
    StatusAfterSubstitutedProvision c claim :=
  .ordinaryEquivalent substituted ordinary

theorem substituted_status_requires_completed_provision
    {S : Type} (c : SubstitutedProvisionCase S) (claim : S)
    (status : StatusAfterSubstitutedProvision c claim) :
    ActualSubstitutedConferral c := by
  cases status with
  | ordinaryEquivalent completed _ => exact completed

theorem substituted_status_matches_ordinary_status
    {S : Type} (c : SubstitutedProvisionCase S) (claim : S)
    (actual : ActualSubstitutedConferral c) :
    StatusAfterSubstitutedProvision c claim ↔
      c.ordinaryStatus c.provision.candidate c.provision.office.identity c.conferralTime claim := by
  constructor
  · intro status
    cases status with
    | ordinaryEquivalent _ ordinary => exact ordinary
  · exact .ordinaryEquivalent actual

theorem no_completed_provision_no_canon155_status
    {S : Type} (c : SubstitutedProvisionCase S) (claim : S)
    (incomplete : ¬ ActualSubstitutedConferral c) :
    ¬ StatusAfterSubstitutedProvision c claim := by
  intro status
  exact incomplete (substituted_status_requires_completed_provision c claim status)

end CanonLaw.Stage4.SubstitutedOfficeProvision
