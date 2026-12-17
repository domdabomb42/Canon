import CanonLaw.Stage4.JuridicPersons

/-! C.115 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. Membership count,
collegial decision participation, goods, and direction of a foundation are
separate features of the existing entity identity. -/
namespace CanonLaw.Stage4.JuridicAggregates

open CanonLaw.Ontology
open CanonLaw.Stage4.JuridicPersons

theorem juridic_entity_is_persons_or_things (e : Entity) :
    e.kind = .persons ∨ e.kind = .things := by
  cases e.kind with
  | persons => exact Or.inl rfl
  | things => exact Or.inr rfl

structure PersonsAggregateCase where
  entity : Entity
  personsKind : entity.kind = .persons
  memberList : List PhysicalPersonId
  distinctMembers : memberList.Nodup
  membershipCoherent : ∀ p, entity.members p ↔ p ∈ memberList
  countCoherent : entity.hasAtLeastThreeMembers ↔ 3 ≤ memberList.length
  decisionParticipation : PhysicalPersonId → ActId → Prop
  decisionWeight : PhysicalPersonId → Nat
  determinesAggregateAction : ActId → Prop
  memberParticipationDetermines : ActId → Prop
  accordingToLawAndStatutes : ActId → Prop
  collegialAssessmentComplete : Prop

def ConstitutablePersonsAggregateByCanon115p2
    (c : PersonsAggregateCase) : Prop :=
  3 ≤ c.memberList.length

def CollegialByCanon115p2 (c : PersonsAggregateCase)
    (decision : ActId) : Prop :=
  c.memberParticipationDetermines decision ∧
    c.determinesAggregateAction decision ∧
    c.accordingToLawAndStatutes decision ∧
    ∃ p, c.entity.members p ∧ c.decisionParticipation p decision

def NoncollegialByCanon115p2 (c : PersonsAggregateCase) : Prop :=
  c.collegialAssessmentComplete ∧
    ∀ decision, ¬ CollegialByCanon115p2 c decision

theorem persons_aggregate_with_two_members_cannot_be_constituted
    (c : PersonsAggregateCase)
    (two : c.memberList.length ≤ 2) :
    ¬ ConstitutablePersonsAggregateByCanon115p2 c := by
  intro enough
  change 3 ≤ c.memberList.length at enough
  exact (Nat.not_le_of_gt (Nat.lt_succ_of_le two)) enough

theorem three_distinct_members_meet_canon115_minimum
    (c : PersonsAggregateCase)
    (three : 3 ≤ c.memberList.length) :
    ConstitutablePersonsAggregateByCanon115p2 c := three

theorem collegial_decision_has_actual_member_participation
    (c : PersonsAggregateCase) (decision : ActId)
    (collegial : CollegialByCanon115p2 c decision) :
    ∃ p, p ∈ c.memberList ∧ c.decisionParticipation p decision := by
  rcases collegial.2.2.2 with ⟨p, member, participates⟩
  exact ⟨p, (c.membershipCoherent p).mp member, participates⟩

theorem unequal_decision_weights_do_not_alter_collegial_classification
    (c : PersonsAggregateCase) (decision : ActId)
    (weights : PhysicalPersonId → Nat)
    (collegial : CollegialByCanon115p2 c decision) :
    CollegialByCanon115p2 { c with decisionWeight := weights } decision := by
  exact collegial

inductive AssetKind where | spiritual | material deriving DecidableEq

structure ThingsAggregateCase where
  entity : Entity
  thingsKind : entity.kind = .things
  assets : List (String × AssetKind)
  nonemptyAssets : assets ≠ []
  physicalDirectors : List PhysicalPersonId
  directingCollege : Option JuridicPersonId
  directAccordingToLawAndStatutes : SubjectId → JuridicPersonId → Prop
  collegeDirectsAccordingToLawAndStatutes : JuridicPersonId → JuridicPersonId → Prop

inductive DirectedFoundationByCanon115p3
    (c : ThingsAggregateCase) : Prop where
  | persons (director : PhysicalPersonId) :
      director ∈ c.physicalDirectors →
      c.directAccordingToLawAndStatutes (.physical director)
        c.entity.identity →
      DirectedFoundationByCanon115p3 c
  | college (college : JuridicPersonId) :
      c.directingCollege = some college →
      c.collegeDirectsAccordingToLawAndStatutes college c.entity.identity →
      DirectedFoundationByCanon115p3 c

theorem identified_person_can_direct_things_aggregate
    (c : ThingsAggregateCase) (director : PhysicalPersonId)
    (listed : director ∈ c.physicalDirectors)
    (lawful : c.directAccordingToLawAndStatutes (.physical director)
      c.entity.identity) :
    DirectedFoundationByCanon115p3 c :=
  .persons director listed lawful

theorem no_director_or_college_blocks_canon115_direction
    (c : ThingsAggregateCase)
    (nonePersons : c.physicalDirectors = [])
    (noCollege : c.directingCollege = none) :
    ¬ DirectedFoundationByCanon115p3 c := by
  intro directed
  cases directed with
  | persons _ listed _ => rw [nonePersons] at listed; cases listed
  | college _ selected _ => rw [noCollege] at selected; cases selected

end CanonLaw.Stage4.JuridicAggregates
