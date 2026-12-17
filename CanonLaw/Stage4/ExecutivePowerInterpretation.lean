import CanonLaw.Stage4.ExecutiveSubdelegation

/-! C.138, local witness in
`data/processed/reconciled-candidate-inventory.json`. Broad and strict
readings are supplied semantic interpretations of an identified grant.
Necessary ancillary acts have a separate, reviewable premise. -/
namespace CanonLaw.Stage4.ExecutivePowerInterpretation

open CanonLaw.Ontology
open CanonLaw.Stage4.ExecutiveSubdelegation

inductive ReadingWidth where | broad | strict deriving DecidableEq

structure ExecutiveInterpretationCase where
  grant : ExecutiveGrantCase
  ordinaryExecutive : Prop
  delegatedForAllCases : Prop
  ordinaryMatchesGrant : ordinaryExecutive ↔
    grant.grantOrigin = .ordinary
  allCasesMatchesGrant : delegatedForAllCases ↔
    grant.originalScope = .allCases ∧
      grant.grantOrigin ≠ .ordinary
  strictReading : ActId → Prop
  broadReading : ActId → Prop
  strictWithinBroad : ∀ act, strictReading act → broadReading act
  necessaryForExercise : ActId → ActId → Prop

inductive WidthByCanon138 (c : ExecutiveInterpretationCase) :
    ReadingWidth → Prop where
  | broad : (c.ordinaryExecutive ∨ c.delegatedForAllCases) →
      WidthByCanon138 c .broad
  | strict : ¬ c.ordinaryExecutive → ¬ c.delegatedForAllCases →
      WidthByCanon138 c .strict

inductive InterpretedPowerByCanon138 (c : ExecutiveInterpretationCase)
    (act : ActId) : Prop where
  | broad : WidthByCanon138 c .broad → c.broadReading act →
      InterpretedPowerByCanon138 c act
  | strict : WidthByCanon138 c .strict → c.strictReading act →
      InterpretedPowerByCanon138 c act

def AncillaryPowerByCanon138 (c : ExecutiveInterpretationCase)
    (principal ancillary : ActId) : Prop :=
  InterpretedPowerByCanon138 c principal ∧
    c.necessaryForExercise principal ancillary

inductive GrantedPowerByCanon138 (c : ExecutiveInterpretationCase)
    (act : ActId) : Prop where
  | directly : InterpretedPowerByCanon138 c act →
      GrantedPowerByCanon138 c act
  | ancillary (principal : ActId) :
      InterpretedPowerByCanon138 c principal →
      c.necessaryForExercise principal act →
      GrantedPowerByCanon138 c act

theorem ordinary_executive_power_uses_broad_reading
    (c : ExecutiveInterpretationCase)
    (ordinary : c.ordinaryExecutive) :
    WidthByCanon138 c .broad :=
  .broad (Or.inl ordinary)

theorem delegated_single_act_uses_strict_reading
    (c : ExecutiveInterpretationCase)
    (notOrdinary : ¬ c.ordinaryExecutive)
    (notAll : ¬ c.delegatedForAllCases) :
    WidthByCanon138 c .strict :=
  .strict notOrdinary notAll

theorem strict_interpretation_never_adds_an_act_outside_broad_reading
    (c : ExecutiveInterpretationCase) (act : ActId)
    (strict : c.strictReading act) : c.broadReading act :=
  c.strictWithinBroad act strict

theorem necessary_ancillary_act_follows_from_authorized_principal
    (c : ExecutiveInterpretationCase)
    (principal ancillary : ActId)
    (authorized : InterpretedPowerByCanon138 c principal)
    (necessary : c.necessaryForExercise principal ancillary) :
    GrantedPowerByCanon138 c ancillary :=
  .ancillary principal authorized necessary

theorem unrelated_act_does_not_follow_as_ancillary
    (c : ExecutiveInterpretationCase)
    (principal ancillary : ActId)
    (notNecessary : ¬ c.necessaryForExercise principal ancillary) :
    ¬ AncillaryPowerByCanon138 c principal ancillary := by
  intro included
  exact notNecessary included.2

end CanonLaw.Stage4.ExecutivePowerInterpretation
