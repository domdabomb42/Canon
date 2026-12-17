import CanonLaw.Stage4.AscriptionPrescription

/-! C.111 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. The inventory has no
English text for §3; its Latin witness repeats the fourteen-year free-choice
rule. No conclusion about current amendment applicability follows. -/
namespace CanonLaw.Stage4.BaptismalAscription

open CanonLaw.Ontology
open CanonLaw.Stage4.AscriptionPrescription

structure BaptismalAscriptionCase where
  base : BaptismAscription
  father : PhysicalPersonId
  mother : PhysicalPersonId
  parentsDistinct : father ≠ mother
  parentOf : PhysicalPersonId → PhysicalPersonId → Prop
  fatherActual : parentOf father base.person
  motherActual : parentOf mother base.person
  baptismOf : EventId → PhysicalPersonId → Prop
  actualBaptism : baptismOf base.event.id base.person
  childUnderFourteen : ∃ age,
    base.ageAtBaptism = some age ∧ age.completedYears < 14
  latinChurch : ChurchId
  parentalAgreementFor : PhysicalPersonId → PhysicalPersonId →
    PhysicalPersonId → ChurchId → Prop
  agreementRecorded : base.parentalAgreement ↔
    parentalAgreementFor father mother base.person latinChurch
  choiceAct : Option ActId
  choiceByPerson : ActId → PhysicalPersonId → ChurchId → Prop
  choiceActor : ∀ act church,
    choiceAct = some act → base.chosenChurch = some church →
      base.model.facts.participant act (.physical base.person) .actor

inductive AscribedByCanon111p1 (c : BaptismalAscriptionCase) :
    ChurchId → Prop where
  | bothLatin : c.base.fatherChurch = c.latinChurch →
      c.base.motherChurch = c.latinChurch →
      AscribedByCanon111p1 c c.latinChurch
  | mixedWithAgreement :
      (c.base.fatherChurch ≠ c.latinChurch ∨
        c.base.motherChurch ≠ c.latinChurch) →
      c.parentalAgreementFor c.father c.mother
        c.base.person c.latinChurch →
      AscribedByCanon111p1 c c.latinChurch
  | noAgreementFathersChurch :
      ¬ c.parentalAgreementFor c.father c.mother
        c.base.person c.latinChurch →
      AscribedByCanon111p1 c c.base.fatherChurch

theorem both_latin_parents_ascribe_baptized_child_to_latin_church
    (c : BaptismalAscriptionCase)
    (father : c.base.fatherChurch = c.latinChurch)
    (mother : c.base.motherChurch = c.latinChurch) :
    AscribedByCanon111p1 c c.latinChurch :=
  .bothLatin father mother

theorem absent_parental_agreement_selects_fathers_church
    (c : BaptismalAscriptionCase)
    (noAgreement : ¬ c.parentalAgreementFor c.father c.mother
      c.base.person c.latinChurch) :
    AscribedByCanon111p1 c c.base.fatherChurch :=
  .noAgreementFathersChurch noAgreement

theorem mother's_different_church_alone_does_not_override_father_default
    (c : BaptismalAscriptionCase)
    (_motherDifferent : c.base.motherChurch ≠ c.base.fatherChurch)
    (noAgreement : ¬ c.parentalAgreementFor c.father c.mother
      c.base.person c.latinChurch) :
    AscribedByCanon111p1 c c.base.fatherChurch :=
  .noAgreementFathersChurch noAgreement

structure AdolescentBaptismChoiceCase where
  base : BaptismAscription
  chosen : ChurchId
  latinChurch : ChurchId
  isOtherSuiIurisChurch : ChurchId → Prop
  chosenChurchAllowed : chosen = latinChurch ∨
    isOtherSuiIurisChurch chosen
  chosenRecorded : base.chosenChurch = some chosen
  choiceAct : ActId
  choiceActor : base.model.facts.participant choiceAct
    (.physical base.person) .actor
  choosesForBaptism : ActId → EventId → ChurchId → Prop
  actualChoice : choosesForBaptism choiceAct base.event.id chosen
  age : Age
  ageRecorded : base.ageAtBaptism = some age

def AscribedByCanon111p2 (c : AdolescentBaptismChoiceCase) : Prop :=
  14 ≤ c.age.completedYears

/-- The inventory's Latin §3 witness has the same stated choice consequence
as its English §2 entry. This equivalence concerns only those local texts. -/
def AscribedByCanon111p3Latin (c : AdolescentBaptismChoiceCase) : Prop :=
  14 ≤ c.age.completedYears

theorem fourteenth_birthday_allows_identified_choice
    (c : AdolescentBaptismChoiceCase)
    (fourteen : 14 ≤ c.age.completedYears) :
    AscribedByCanon111p2 c ∧
      AscribedByCanon111p3Latin c :=
  ⟨fourteen, fourteen⟩

theorem thirteen_completed_years_do_not_meet_choice_route
    (c : AdolescentBaptismChoiceCase)
    (under : c.age.completedYears < 14) :
    ¬ AscribedByCanon111p2 c := by
  intro choice
  exact (Nat.not_lt_of_ge choice) under

theorem local_english_p2_and_latin_p3_choice_conditions_agree
    (c : AdolescentBaptismChoiceCase) :
    AscribedByCanon111p2 c ↔ AscribedByCanon111p3Latin c := by
  rfl

end CanonLaw.Stage4.BaptismalAscription
