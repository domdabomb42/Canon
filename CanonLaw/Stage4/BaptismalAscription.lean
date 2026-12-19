import CanonLaw.Stage4.AscriptionPrescription

/-! C.111 §§1–3, local Latin witness in
`data/processed/reconciled-candidate-inventory.json`. Its English §2 reflects
earlier wording: the Latin §2 concerns a sole Catholic parent, while the
fourteen-year free-choice rule is Latin §3. No conclusion about amendment
applicability follows. -/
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

/-- 2016 c.111 §1: Latin baptism follows either the parents' common Latin
ascription, their concordant Latin choice where the family is mixed, or the
father's Church when that concord is absent. -/
theorem canon111p1_de_concordia_2016_parental_conditions_determine_ascription
    (c : BaptismalAscriptionCase)
    (conditions :
      (c.base.fatherChurch = c.latinChurch /\ c.base.motherChurch = c.latinChurch) \/
      ((c.base.fatherChurch ≠ c.latinChurch \/ c.base.motherChurch ≠ c.latinChurch) /\
        c.parentalAgreementFor c.father c.mother c.base.person c.latinChurch) \/
      ¬ c.parentalAgreementFor c.father c.mother c.base.person c.latinChurch) :
    AscribedByCanon111p1 c c.latinChurch \/
      AscribedByCanon111p1 c c.base.fatherChurch := by
  rcases conditions with latin | ⟨oneDifferent, agreement⟩ | noAgreement
  · exact Or.inl (.bothLatin latin.1 latin.2)
  · exact Or.inl (.mixedWithAgreement oneDifferent agreement)
  · exact Or.inr (.noAgreementFathersChurch noAgreement)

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

structure SoleCatholicParentCase where
  baptism : BaptismalAscriptionCase
  isCatholic : PhysicalPersonId → Prop

inductive AscribedByCanon111p2 (c : SoleCatholicParentCase) :
    ChurchId → Prop where
  | father : c.isCatholic c.baptism.father →
      ¬ c.isCatholic c.baptism.mother →
      AscribedByCanon111p2 c c.baptism.base.fatherChurch
  | mother : c.isCatholic c.baptism.mother →
      ¬ c.isCatholic c.baptism.father →
      AscribedByCanon111p2 c c.baptism.base.motherChurch

theorem sole_catholic_father_ascribes_child_to_fathers_church
    (c : SoleCatholicParentCase)
    (father : c.isCatholic c.baptism.father)
    (motherNot : ¬ c.isCatholic c.baptism.mother) :
    AscribedByCanon111p2 c c.baptism.base.fatherChurch :=
  .father father motherNot

theorem sole_catholic_mother_ascribes_child_to_mothers_church
    (c : SoleCatholicParentCase)
    (mother : c.isCatholic c.baptism.mother)
    (fatherNot : ¬ c.isCatholic c.baptism.father) :
    AscribedByCanon111p2 c c.baptism.base.motherChurch :=
  .mother mother fatherNot

theorem neither_catholic_parent_has_no_canon111p2_route
    (c : SoleCatholicParentCase)
    (fatherNot : ¬ c.isCatholic c.baptism.father)
    (motherNot : ¬ c.isCatholic c.baptism.mother)
    (church : ChurchId) : ¬ AscribedByCanon111p2 c church := by
  intro ascribed
  cases ascribed with
  | father father _ => exact fatherNot father
  | mother mother _ => exact motherNot mother

def AscribedByCanon111p3Latin (c : AdolescentBaptismChoiceCase) : Prop :=
  14 ≤ c.age.completedYears

theorem fourteenth_birthday_allows_identified_choice
    (c : AdolescentBaptismChoiceCase)
    (fourteen : 14 ≤ c.age.completedYears) :
    AscribedByCanon111p3Latin c :=
  fourteen

theorem thirteen_completed_years_do_not_meet_choice_route
    (c : AdolescentBaptismChoiceCase)
    (under : c.age.completedYears < 14) :
    ¬ AscribedByCanon111p3Latin c := by
  intro choice
  exact (Nat.not_lt_of_ge choice) under

end CanonLaw.Stage4.BaptismalAscription
