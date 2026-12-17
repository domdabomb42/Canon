import CanonLaw.Stage4.ExecutiveTerritorialScope
import CanonLaw.Stage4.ExecutivePowerInterpretation
import CanonLaw.Stage4.DelegatedPowerCessation
import CanonLaw.Stage4.SuppliedExecutivePower

/-! C.135 §4, local witness in
`data/processed/reconciled-candidate-inventory.json`. This clause refers
executive exercise to the nine following canons. Relevance to a particular
act is supplied by a context, without a Stage 5 applicability engine.
Three reviewable bridges show that observance cannot silently bypass the
existing territorial, interpretation or supplied-power conditions. -/
namespace CanonLaw.Stage4.ExecutivePrescriptObservance

open CanonLaw.Ontology

inductive FollowingCanon where
  | c136 | c137 | c138 | c139 | c140 | c141 | c142 | c143 | c144
  deriving DecidableEq

def FollowingCanon.number : FollowingCanon → Nat
  | .c136 => 136 | .c137 => 137 | .c138 => 138
  | .c139 => 139 | .c140 => 140 | .c141 => 141
  | .c142 => 142 | .c143 => 143 | .c144 => 144

theorem following_executive_canons_are_exactly_136_through_144
    (canon : FollowingCanon) :
    136 ≤ canon.number ∧ canon.number ≤ 144 := by
  cases canon <;> decide

structure ExecutiveObservanceCase where
  act : ActId
  applicable : FollowingCanon → Prop
  observed : FollowingCanon → Prop
  territorial : Option CanonLaw.Stage4.ExecutiveTerritorialScope.ExecutiveTerritoryCase
  territoryMatches : ∀ c, territorial = some c → c.act = act
  territoryObservedSound : ∀ c, territorial = some c →
    observed .c136 →
    CanonLaw.Stage4.ExecutiveTerritorialScope.MayExerciseExecutivePowerByCanon136 c
  interpretation : Option
    CanonLaw.Stage4.ExecutivePowerInterpretation.ExecutiveInterpretationCase
  interpretationObservedSound : ∀ c, interpretation = some c →
    observed .c138 →
    CanonLaw.Stage4.ExecutivePowerInterpretation.GrantedPowerByCanon138 c act
  supply : Option CanonLaw.Stage4.SuppliedExecutivePower.SupplyCase
  supplyMatches : ∀ c, supply = some c → c.action = act
  supplyObservedSound : ∀ c, supply = some c →
    observed .c144 →
    CanonLaw.Stage4.SuppliedExecutivePower.ExecutivePowerSuppliedByCanon144p1
      c .external ∨
    CanonLaw.Stage4.SuppliedExecutivePower.ExecutivePowerSuppliedByCanon144p1
      c .internal

def ObservanceDutyByCanon135p4 (c : ExecutiveObservanceCase) : Prop :=
  ∀ prescript, c.applicable prescript → c.observed prescript

theorem unobserved_applicable_following_canon_violates_canon135p4
    (c : ExecutiveObservanceCase) (prescript : FollowingCanon)
    (relevant : c.applicable prescript)
    (notObserved : ¬ c.observed prescript) :
    ¬ ObservanceDutyByCanon135p4 c :=
  fun duty => notObserved (duty prescript relevant)

theorem territorial_observance_requires_canon136_power_route
    (c : ExecutiveObservanceCase)
    (territory : CanonLaw.Stage4.ExecutiveTerritorialScope.ExecutiveTerritoryCase)
    (selected : c.territorial = some territory)
    (relevant : c.applicable .c136)
    (duty : ObservanceDutyByCanon135p4 c) :
    CanonLaw.Stage4.ExecutiveTerritorialScope.MayExerciseExecutivePowerByCanon136
      territory :=
  c.territoryObservedSound territory selected (duty .c136 relevant)

theorem interpretation_observance_requires_granted_power
    (c : ExecutiveObservanceCase)
    (interpretation :
      CanonLaw.Stage4.ExecutivePowerInterpretation.ExecutiveInterpretationCase)
    (selected : c.interpretation = some interpretation)
    (relevant : c.applicable .c138)
    (duty : ObservanceDutyByCanon135p4 c) :
    CanonLaw.Stage4.ExecutivePowerInterpretation.GrantedPowerByCanon138
      interpretation c.act :=
  c.interpretationObservedSound interpretation selected (duty .c138 relevant)

end CanonLaw.Stage4.ExecutivePrescriptObservance
