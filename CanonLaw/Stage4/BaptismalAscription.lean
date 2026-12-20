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
  isCatholic : PhysicalPersonId → Prop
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
  | bothLatin : c.isCatholic c.father → c.isCatholic c.mother →
      c.base.fatherChurch = c.latinChurch →
      c.base.motherChurch = c.latinChurch →
      AscribedByCanon111p1 c c.latinChurch
  | mixedWithAgreement :
      c.isCatholic c.father → c.isCatholic c.mother →
      (c.base.fatherChurch ≠ c.latinChurch ∨
        c.base.motherChurch ≠ c.latinChurch) →
      c.parentalAgreementFor c.father c.mother
        c.base.person c.latinChurch →
      AscribedByCanon111p1 c c.latinChurch
  | noAgreementFathersChurch :
      c.isCatholic c.father → c.isCatholic c.mother →
      ¬ c.parentalAgreementFor c.father c.mother
        c.base.person c.latinChurch →
      AscribedByCanon111p1 c c.base.fatherChurch

theorem both_latin_parents_ascribe_baptized_child_to_latin_church
    (c : BaptismalAscriptionCase)
    (fatherCatholic : c.isCatholic c.father)
    (motherCatholic : c.isCatholic c.mother)
    (father : c.base.fatherChurch = c.latinChurch)
    (mother : c.base.motherChurch = c.latinChurch) :
    AscribedByCanon111p1 c c.latinChurch :=
  .bothLatin fatherCatholic motherCatholic father mother

theorem absent_parental_agreement_selects_fathers_church
    (c : BaptismalAscriptionCase)
    (fatherCatholic : c.isCatholic c.father)
    (motherCatholic : c.isCatholic c.mother)
    (noAgreement : ¬ c.parentalAgreementFor c.father c.mother
      c.base.person c.latinChurch) :
    AscribedByCanon111p1 c c.base.fatherChurch :=
  .noAgreementFathersChurch fatherCatholic motherCatholic noAgreement

theorem mother's_different_church_alone_does_not_override_father_default
    (c : BaptismalAscriptionCase)
    (fatherCatholic : c.isCatholic c.father)
    (motherCatholic : c.isCatholic c.mother)
    (_motherDifferent : c.base.motherChurch ≠ c.base.fatherChurch)
    (noAgreement : ¬ c.parentalAgreementFor c.father c.mother
      c.base.person c.latinChurch) :
    AscribedByCanon111p1 c c.base.fatherChurch :=
  .noAgreementFathersChurch fatherCatholic motherCatholic noAgreement

/-- 2016 c.111 §1: Latin baptism follows either the parents' common Latin
ascription, their concordant Latin choice where the family is mixed, or the
father's Church when that concord is absent. -/
theorem canon111p1_de_concordia_2016_parental_conditions_determine_ascription
    (c : BaptismalAscriptionCase)
    (fatherCatholic : c.isCatholic c.father)
    (motherCatholic : c.isCatholic c.mother)
    (conditions :
      (c.base.fatherChurch = c.latinChurch /\ c.base.motherChurch = c.latinChurch) \/
      ((c.base.fatherChurch ≠ c.latinChurch \/ c.base.motherChurch ≠ c.latinChurch) /\
        c.parentalAgreementFor c.father c.mother c.base.person c.latinChurch) \/
      ¬ c.parentalAgreementFor c.father c.mother c.base.person c.latinChurch) :
    AscribedByCanon111p1 c c.latinChurch \/
      AscribedByCanon111p1 c c.base.fatherChurch := by
  rcases conditions with latin | ⟨oneDifferent, agreement⟩ | noAgreement
  · exact Or.inl (.bothLatin fatherCatholic motherCatholic latin.1 latin.2)
  · exact Or.inl (.mixedWithAgreement fatherCatholic motherCatholic oneDifferent agreement)
  · exact Or.inr (.noAgreementFathersChurch fatherCatholic motherCatholic noAgreement)

theorem canon111p1_requires_both_catholic_parents
    (c : BaptismalAscriptionCase) (church : ChurchId)
    (ascribed : AscribedByCanon111p1 c church) :
    c.isCatholic c.father ∧ c.isCatholic c.mother := by
  cases ascribed with
  | bothLatin father mother _ _ => exact ⟨father, mother⟩
  | mixedWithAgreement father mother _ _ => exact ⟨father, mother⟩
  | noAgreementFathersChurch father mother _ => exact ⟨father, mother⟩

/-- Eligibility to choose a church for baptism is available before an
actual choice or reception of baptism. -/
def BaptismChoicePermittedByCanon111p3 (baptismCandidate : Prop)
    (age : Age) (chosen latinChurch : ChurchId)
    (isOtherSuiIurisChurch : ChurchId → Prop) : Prop :=
  baptismCandidate ∧ 14 ≤ age.completedYears ∧
    (chosen = latinChurch ∨ isOtherSuiIurisChurch chosen)

theorem canon111p3_candidate_can_choose_latin_before_baptism
    (baptismCandidate : Prop) (age : Age) (latinChurch : ChurchId)
    (isOtherSuiIurisChurch : ChurchId → Prop)
    (candidate : baptismCandidate) (fourteen : 14 ≤ age.completedYears) :
    BaptismChoicePermittedByCanon111p3 baptismCandidate age
      latinChurch latinChurch isOtherSuiIurisChurch :=
  ⟨candidate, fourteen, Or.inl rfl⟩

structure AdolescentBaptismChoiceCase where
  base : BaptismAscription
  baptismCandidate : PhysicalPersonId → Prop
  candidate : baptismCandidate base.person
  baptismOf : EventId → PhysicalPersonId → Prop
  actualBaptism : baptismOf base.event.id base.person
  chosen : ChurchId
  latinChurch : ChurchId
  isOtherSuiIurisChurch : ChurchId → Prop
  chosenChurchAllowed : chosen = latinChurch ∨
    isOtherSuiIurisChurch chosen
  chosenRecorded : base.chosenChurch = some chosen
  choiceAct : ActId
  choiceActor : base.model.facts.participant choiceAct
    (.physical base.person) .actor
  freelyChoosesForBaptism : ActId → EventId → PhysicalPersonId → ChurchId → Prop
  actualChoice : freelyChoosesForBaptism choiceAct base.event.id base.person chosen
  age : Age
  ageRecorded : base.ageAtBaptism = some age

structure SoleCatholicParentCase where
  baptism : BaptismalAscriptionCase

inductive AscribedByCanon111p2 (c : SoleCatholicParentCase) :
    ChurchId → Prop where
  | father : c.baptism.isCatholic c.baptism.father →
      ¬ c.baptism.isCatholic c.baptism.mother →
      AscribedByCanon111p2 c c.baptism.base.fatherChurch
  | mother : c.baptism.isCatholic c.baptism.mother →
      ¬ c.baptism.isCatholic c.baptism.father →
      AscribedByCanon111p2 c c.baptism.base.motherChurch

theorem sole_catholic_father_ascribes_child_to_fathers_church
    (c : SoleCatholicParentCase)
    (father : c.baptism.isCatholic c.baptism.father)
    (motherNot : ¬ c.baptism.isCatholic c.baptism.mother) :
    AscribedByCanon111p2 c c.baptism.base.fatherChurch :=
  .father father motherNot

theorem sole_catholic_mother_ascribes_child_to_mothers_church
    (c : SoleCatholicParentCase)
    (mother : c.baptism.isCatholic c.baptism.mother)
    (fatherNot : ¬ c.baptism.isCatholic c.baptism.father) :
    AscribedByCanon111p2 c c.baptism.base.motherChurch :=
  .mother mother fatherNot

theorem canon111p2_sole_parent_excludes_canon111p1
    (c : SoleCatholicParentCase) (church otherChurch : ChurchId)
    (ascribed : AscribedByCanon111p2 c church) :
    ¬ AscribedByCanon111p1 c.baptism otherChurch := by
  intro p1
  have parents := canon111p1_requires_both_catholic_parents c.baptism otherChurch p1
  cases ascribed with
  | father _ motherNot => exact motherNot parents.2
  | mother _ fatherNot => exact fatherNot parents.1

theorem neither_catholic_parent_has_no_canon111p2_route
    (c : SoleCatholicParentCase)
    (fatherNot : ¬ c.baptism.isCatholic c.baptism.father)
    (motherNot : ¬ c.baptism.isCatholic c.baptism.mother)
    (church : ChurchId) : ¬ AscribedByCanon111p2 c church := by
  intro ascribed
  cases ascribed with
  | father father _ => exact fatherNot father
  | mother mother _ => exact motherNot mother

def AscribedByCanon111p3Latin (c : AdolescentBaptismChoiceCase) : Prop :=
  BaptismChoicePermittedByCanon111p3 (c.baptismCandidate c.base.person)
    c.age c.chosen c.latinChurch c.isOtherSuiIurisChurch

theorem fourteenth_birthday_allows_identified_choice
    (c : AdolescentBaptismChoiceCase)
    (fourteen : 14 ≤ c.age.completedYears) :
    AscribedByCanon111p3Latin c :=
  ⟨c.candidate, fourteen, c.chosenChurchAllowed⟩

theorem canon111p3_ascription_requires_received_baptism_and_free_choice
    (c : AdolescentBaptismChoiceCase)
    (_ascribed : AscribedByCanon111p3Latin c) :
    c.baptismOf c.base.event.id c.base.person ∧
    c.freelyChoosesForBaptism c.choiceAct c.base.event.id c.base.person c.chosen :=
  ⟨c.actualBaptism, c.actualChoice⟩

theorem thirteen_completed_years_do_not_meet_choice_route
    (c : AdolescentBaptismChoiceCase)
    (under : c.age.completedYears < 14) :
    ¬ AscribedByCanon111p3Latin c := by
  intro choice
  exact (Nat.not_lt_of_ge choice.2.1) under

end CanonLaw.Stage4.BaptismalAscription
