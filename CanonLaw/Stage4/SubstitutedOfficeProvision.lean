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
  ordinaryProvider : SubjectId
  substituteProvider : SubjectId
  substituteIsActor : provision.authority = substituteProvider
  ordinaryNegligentOrImpeded : OfficeId → SubjectId → Prop
  actsInPlaceOf : SubjectId → SubjectId → OfficeId → Prop
  ordinaryStatus : PhysicalPersonId → OfficeId → StatusClaim → Prop

def QualifiedSubstitution {S : Type}
    (c : SubstitutedProvisionCase S) : Prop :=
  c.ordinaryNegligentOrImpeded c.provision.office.identity
    c.ordinaryProvider ∧
  c.actsInPlaceOf c.substituteProvider c.ordinaryProvider
    c.provision.office.identity

inductive StatusAfterSubstitutedProvision {S : Type}
    (c : SubstitutedProvisionCase S) (claim : S) : Prop where
  | ordinaryEquivalent :
      QualifiedSubstitution c → provisionGround c.provision →
      c.ordinaryStatus c.provision.candidate c.provision.office.identity claim →
      StatusAfterSubstitutedProvision c claim

inductive NoDerivativePowerByCanon155 {S : Type}
    (c : SubstitutedProvisionCase S) : Prop where
  | substitutionAlone :
      QualifiedSubstitution c →
      NoDerivativePowerByCanon155 c

theorem substitute_does_not_gain_power_from_this_conferral
    {S : Type} (c : SubstitutedProvisionCase S)
    (substituted : QualifiedSubstitution c) :
    NoDerivativePowerByCanon155 c :=
  .substitutionAlone substituted

theorem substituted_appointee_receives_ordinary_status
    {S : Type} (c : SubstitutedProvisionCase S) (claim : S)
    (substituted : QualifiedSubstitution c)
    (completed : provisionGround c.provision)
    (ordinary : c.ordinaryStatus c.provision.candidate
      c.provision.office.identity claim) :
    StatusAfterSubstitutedProvision c claim :=
  .ordinaryEquivalent substituted completed ordinary

theorem substituted_status_requires_completed_provision
    {S : Type} (c : SubstitutedProvisionCase S) (claim : S)
    (status : StatusAfterSubstitutedProvision c claim) :
    provisionGround c.provision := by
  cases status with
  | ordinaryEquivalent _ completed _ => exact completed

theorem no_completed_provision_no_canon155_status
    {S : Type} (c : SubstitutedProvisionCase S) (claim : S)
    (incomplete : ¬ provisionGround c.provision) :
    ¬ StatusAfterSubstitutedProvision c claim := by
  intro status
  exact incomplete (substituted_status_requires_completed_provision c claim status)

end CanonLaw.Stage4.SubstitutedOfficeProvision
