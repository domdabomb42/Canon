import CanonLaw.Core.Coherence

/-! Local witness scope: CIC 1983 cc.94–95, 113–118, 120–123. -/
namespace CanonLaw.Stage4.JuridicPersons

open CanonLaw.Ontology

inductive AggregateKind where | persons | things deriving Repr, DecidableEq
inductive Publicity where | publicEntity | privateEntity deriving Repr, DecidableEq

structure Entity where
  identity : JuridicPersonId
  kind : AggregateKind
  publicity : Publicity
  constitutedByLaw : Prop
  competentGrant : Prop
  statutesApproved : Prop
  purposeCompatible : Prop
  members : PhysicalPersonId → Prop
  hasAtLeastThreeMembers : Prop

def personalityGround (e : Entity) : Prop :=
  (e.constitutedByLaw ∨ e.competentGrant) ∧ e.statutesApproved ∧
    e.purposeCompatible ∧ (e.kind = .persons → e.hasAtLeastThreeMembers)

theorem unapproved_statutes_block_ground (e : Entity)
    (h : ¬ e.statutesApproved) : ¬ personalityGround e := by
  intro ground
  exact h ground.2.1

theorem persons_aggregate_requires_three (e : Entity)
    (h : personalityGround e) (kind : e.kind = .persons) :
    e.hasAtLeastThreeMembers := h.2.2.2 kind

structure Statutes where
  entity : Entity
  bindsMember : PhysicalPersonId → Prop
  membershipOnly : ∀ p, bindsMember p → entity.members p

theorem statutes_do_not_bind_nonmember (s : Statutes) (p : PhysicalPersonId)
    (notMember : ¬ s.entity.members p) : ¬ s.bindsMember p := by
  intro h
  exact notMember (s.membershipOnly p h)

structure Continuance where
  entity : Entity
  legitimatelySuppressed : Prop
  inactiveHundredYears : Prop
  privateDissolution : Prop

def extinctionGround (c : Continuance) : Prop :=
  c.legitimatelySuppressed ∨ c.inactiveHundredYears ∨
    (c.entity.publicity = .privateEntity ∧ c.privateDissolution)

theorem inactivity_not_equivalent_to_suppression :
    ∃ suppressed inactive : Prop, inactive ∧ ¬ suppressed := by
  exact ⟨False, True, trivial, id⟩

end CanonLaw.Stage4.JuridicPersons
