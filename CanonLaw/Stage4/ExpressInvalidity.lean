import CanonLaw.Sources.Identity
import CanonLaw.Core.Subjects
import CanonLaw.Core.Acts

/-! C.10, local witness in
`data/processed/reconciled-candidate-inventory.json`. Express textual
statements are necessary for these two legal classifications. Whether a
particular version contains such words is a separate source premise. -/
namespace CanonLaw.Stage4.ExpressInvalidity

open CanonLaw.Ontology

structure InvalidityClassification where
  law : VersionId
  targetAct : ActId
  targetPerson : PhysicalPersonId
  expresslyMakesActNull : VersionId → ActId → Prop
  expresslyDisqualifiesPerson : VersionId → PhysicalPersonId → Prop

inductive ClassifiableByCanon10 (c : InvalidityClassification) : Prop where
  | invalidating : c.expresslyMakesActNull c.law c.targetAct →
      ClassifiableByCanon10 c
  | disqualifying : c.expresslyDisqualifiesPerson c.law c.targetPerson →
      ClassifiableByCanon10 c

theorem nonexpress_law_has_neither_canon10_classification
    (c : InvalidityClassification)
    (noNullity : ¬ c.expresslyMakesActNull c.law c.targetAct)
    (noDisqualification :
      ¬ c.expresslyDisqualifiesPerson c.law c.targetPerson) :
    ¬ ClassifiableByCanon10 c := by
  intro classification
  cases classification with
  | invalidating h => exact noNullity h
  | disqualifying h => exact noDisqualification h

theorem express_nullity_is_a_canon10_invalidating_route
    (c : InvalidityClassification)
    (express : c.expresslyMakesActNull c.law c.targetAct) :
    ClassifiableByCanon10 c := .invalidating express

theorem express_personal_disqualification_is_a_canon10_route
    (c : InvalidityClassification)
    (express : c.expresslyDisqualifiesPerson c.law c.targetPerson) :
    ClassifiableByCanon10 c := .disqualifying express

theorem canon10_classification_requires_one_express_statement
    (c : InvalidityClassification)
    (classified : ClassifiableByCanon10 c) :
    c.expresslyMakesActNull c.law c.targetAct ∨
      c.expresslyDisqualifiesPerson c.law c.targetPerson := by
  cases classified with
  | invalidating express => exact Or.inl express
  | disqualifying express => exact Or.inr express

end CanonLaw.Stage4.ExpressInvalidity
