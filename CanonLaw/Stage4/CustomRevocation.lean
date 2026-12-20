import CanonLaw.Stage4.CodeTransition

/-! C.28, local witness in
`data/processed/reconciled-candidate-inventory.json`. A later contrary
custom and a later contrary law have separate revocation routes. The c.5
transition effects remain independently applicable; this model concerns an
identified later act and does not infer historical force from reports. -/
namespace CanonLaw.Stage4.CustomRevocation

open CanonLaw.Ontology
open CanonLaw.Stage4.CodeTransition

structure CustomRevocationCase where
  target : CustomId
  targetRelation : CustomRelation
  targetReach : CustomReach
  operativeAt : Instant
  targetInForce : CustomId → Instant → Prop
  establishedPriorForce : targetInForce target operativeAt
  laterCustom : CustomId
  laterLaw : VersionId
  laterCustomInForce : CustomId → Instant → Prop
  laterLawInForce : VersionId → Instant → Prop
  contraryCustom : CustomId → CustomId → Prop
  contraryLaw : VersionId → CustomId → Prop
  lawUniversal : VersionId → Prop
  centenary : CustomId → Prop
  immemorial : CustomId → Prop
  expresslyMentions : VersionId → CustomId → Prop

def LawExceptionByCanon28 (c : CustomRevocationCase) : Prop :=
  (c.centenary c.target ∨ c.immemorial c.target ∨
    (c.lawUniversal c.laterLaw ∧ c.targetReach = .particular)) ∧
  ¬ c.expresslyMentions c.laterLaw c.target

inductive RevokedByCanon28 (c : CustomRevocationCase) : Prop where
  | contraryCustom : c.contraryCustom c.laterCustom c.target →
      c.laterCustomInForce c.laterCustom c.operativeAt →
      RevokedByCanon28 c
  | contraryLaw : c.contraryLaw c.laterLaw c.target →
      c.laterLawInForce c.laterLaw c.operativeAt →
      ¬ LawExceptionByCanon28 c → RevokedByCanon28 c

theorem contrary_later_custom_revokes_prior_custom
    (c : CustomRevocationCase)
    (contrary : c.contraryCustom c.laterCustom c.target)
    (force : c.laterCustomInForce c.laterCustom c.operativeAt) :
    RevokedByCanon28 c := .contraryCustom contrary force

theorem custom_or_law_without_force_cannot_revoke
    (c : CustomRevocationCase)
    (noCustomForce : ¬ c.laterCustomInForce c.laterCustom c.operativeAt)
    (noLawForce : ¬ c.laterLawInForce c.laterLaw c.operativeAt) :
    ¬ RevokedByCanon28 c := by
  intro revoked
  cases revoked with
  | contraryCustom _ force => exact noCustomForce force
  | contraryLaw _ force _ => exact noLawForce force

theorem unmentioned_centenary_custom_blocks_law_route
    (c : CustomRevocationCase)
    (centenary : c.centenary c.target)
    (unmentioned : ¬ c.expresslyMentions c.laterLaw c.target) :
    LawExceptionByCanon28 c :=
  ⟨Or.inl centenary, unmentioned⟩

theorem universal_law_without_mention_does_not_revoke_particular_custom
    (c : CustomRevocationCase)
    (universal : c.lawUniversal c.laterLaw)
    (particular : c.targetReach = .particular)
    (unmentioned : ¬ c.expresslyMentions c.laterLaw c.target) :
    LawExceptionByCanon28 c :=
  ⟨Or.inr (Or.inr ⟨universal, particular⟩), unmentioned⟩

theorem express_mention_removes_only_canon28_law_exception
    (c : CustomRevocationCase)
    (mentioned : c.expresslyMentions c.laterLaw c.target) :
    ¬ LawExceptionByCanon28 c :=
  fun exception => exception.2 mentioned

end CanonLaw.Stage4.CustomRevocation
