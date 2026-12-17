import CanonLaw.Stage4.PrivilegeCessation

/-! Cc.47 and 79, local witness in
`data/processed/reconciled-candidate-inventory.json`. Competence, target,
and legitimate notice are separate facts about identified acts. -/
namespace CanonLaw.Stage4.AdministrativeRevocation

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

structure RevocationCase where
  original : SingularAct
  revocation : SingularAct
  targets : ActId → ActId → Prop
  competentToRevoke : SubjectId → ActId → Prop
  legitimatelyMadeKnown : ActId → SubjectId → Instant → Prop

def QualifiedRevocation (c : RevocationCase) : Prop :=
  c.targets c.revocation.identity c.original.identity ∧
    c.competentToRevoke c.revocation.issuer c.original.identity

/-- Effect begins with legitimate notice to the original beneficiary.
Later times retain that effect under this rule; no law-in-force conclusion
about a later legislative version follows. -/
def RevocationEffectiveByCanon47 (c : RevocationCase) (t : Instant) : Prop :=
  QualifiedRevocation c ∧
    ∃ noticeTime, c.legitimatelyMadeKnown c.revocation.identity
      c.original.beneficiary noticeTime ∧ noticeTime.tick ≤ t.tick

theorem competent_revocation_effective_from_notice
    (c : RevocationCase) (t : Instant)
    (target : c.targets c.revocation.identity c.original.identity)
    (competent : c.competentToRevoke c.revocation.issuer c.original.identity)
    (notice : c.legitimatelyMadeKnown c.revocation.identity
      c.original.beneficiary t) :
    RevocationEffectiveByCanon47 c t :=
  ⟨⟨target, competent⟩, t, notice, Nat.le_refl _⟩

theorem no_legitimate_notice_no_canon47_effect
    (c : RevocationCase)
    (noNotice : ∀ t, ¬ c.legitimatelyMadeKnown c.revocation.identity
      c.original.beneficiary t) :
    ∀ t, ¬ RevocationEffectiveByCanon47 c t := by
  intro t effect
  rcases effect.2 with ⟨noticeTime, madeKnown, _⟩
  exact noNotice noticeTime madeKnown

theorem notice_to_wrong_person_does_not_suffice
    (c : RevocationCase) (t : Instant)
    (noBeneficiaryNotice : ∀ noticeTime,
      ¬ c.legitimatelyMadeKnown c.revocation.identity
        c.original.beneficiary noticeTime) :
    ¬ RevocationEffectiveByCanon47 c t :=
  no_legitimate_notice_no_canon47_effect c noBeneficiaryNotice t

theorem unrelated_revocation_does_not_take_effect
    (c : RevocationCase) (t : Instant)
    (unrelated : ¬ c.targets c.revocation.identity c.original.identity) :
    ¬ RevocationEffectiveByCanon47 c t := by
  intro effect
  exact unrelated effect.1.1

structure PrivilegeRevocationCase where
  privilege : CanonLaw.Stage4.PrivilegeCessation.PrivilegeCase
  revocation : RevocationCase
  sameGrant : revocation.original.identity = privilege.act.identity

def CeasedByRevocationUnderCanon79 (c : PrivilegeRevocationCase)
    (t : Instant) : Prop :=
  RevocationEffectiveByCanon47 c.revocation t

theorem canon79_privilege_cessation_requires_canon47_notice
    (c : PrivilegeRevocationCase) (t : Instant)
    (ceased : CeasedByRevocationUnderCanon79 c t) :
    ∃ noticeTime, c.revocation.legitimatelyMadeKnown
      c.revocation.revocation.identity c.revocation.original.beneficiary
      noticeTime ∧ noticeTime.tick ≤ t.tick :=
  ceased.2

theorem unnotified_revocation_does_not_end_privilege_by_canon79
    (c : PrivilegeRevocationCase)
    (noNotice : ∀ t, ¬ c.revocation.legitimatelyMadeKnown
      c.revocation.revocation.identity c.revocation.original.beneficiary t) :
    ∀ t, ¬ CeasedByRevocationUnderCanon79 c t :=
  no_legitimate_notice_no_canon47_effect c.revocation noNotice

end CanonLaw.Stage4.AdministrativeRevocation
