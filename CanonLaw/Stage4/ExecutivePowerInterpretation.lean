import CanonLaw.Stage4.ExecutiveSubdelegation

/-! C.138, local witness in
`data/processed/reconciled-candidate-inventory.json`. Broad and strict
readings are supplied semantic interpretations of an identified grant.
Necessary ancillary acts have a separate, reviewable premise. -/
namespace CanonLaw.Stage4.ExecutivePowerInterpretation

open CanonLaw.Ontology
open CanonLaw.Stage4.ExecutiveSubdelegation
open CanonLaw.Stage4.Governance

inductive ReadingWidth where | broad | strict deriving DecidableEq

inductive ExecutiveInterpretationTitle where
  | ordinary (holder : PhysicalPersonId) (power : OrdinaryOfficePower)
  | delegated (grant : ExecutiveGrantCase)

structure ExecutiveInterpretationCase where
  facts : CoherentFacts
  actor : SubjectId
  jurisdiction : JurisdictionId
  time : Instant
  title : ExecutiveInterpretationTitle
  actualTitle : match title with
    | .ordinary holder power => actor = .physical holder ∧ power.jurisdiction = jurisdiction ∧
        power.powerKind = .executive ∧ ordinaryGround facts holder power time
    | .delegated grant => actor = grant.original.delegate ∧
        grant.original.jurisdiction = jurisdiction ∧ grant.original.start.tick ≤ time.tick ∧
        time.tick ≤ grant.original.finish.tick ∧ ¬ grant.original.revokedAt time
  strictReading : ActId → Prop
  broadReading : ActId → Prop
  strictWithinBroad : ∀ act, strictReading act → broadReading act
  withinJurisdiction : JurisdictionId → ActId → Prop
  necessaryForExercise : SubjectId → JurisdictionId → ActId → ActId → Instant → Prop

def ExecutiveInterpretationCase.ordinaryExecutive (c : ExecutiveInterpretationCase) : Prop :=
  match c.title with
  | .ordinary _ _ => True
  | .delegated _ => False

def ExecutiveInterpretationCase.delegatedExecutive (c : ExecutiveInterpretationCase) : Prop :=
  match c.title with
  | .ordinary _ _ => False
  | .delegated _ => True

def ExecutiveInterpretationCase.delegatedForAllCases (c : ExecutiveInterpretationCase) : Prop :=
  match c.title with
  | .ordinary _ _ => False
  | .delegated grant => grant.originalScope = .allCases

inductive WidthByCanon138 (c : ExecutiveInterpretationCase) :
    ReadingWidth → Prop where
  | broad : (c.ordinaryExecutive ∨ c.delegatedForAllCases) →
      WidthByCanon138 c .broad
  | strict : ¬ c.ordinaryExecutive → ¬ c.delegatedForAllCases →
      WidthByCanon138 c .strict

inductive InterpretedPowerByCanon138 (c : ExecutiveInterpretationCase)
    (act : ActId) : Prop where
  | broad : WidthByCanon138 c .broad → c.broadReading act → c.withinJurisdiction c.jurisdiction act →
      InterpretedPowerByCanon138 c act
  | strict : WidthByCanon138 c .strict → c.strictReading act → c.withinJurisdiction c.jurisdiction act →
      InterpretedPowerByCanon138 c act

def AncillaryPowerByCanon138 (c : ExecutiveInterpretationCase)
    (principal ancillary : ActId) : Prop :=
  c.delegatedExecutive ∧ InterpretedPowerByCanon138 c principal ∧
    c.withinJurisdiction c.jurisdiction ancillary ∧
    c.necessaryForExercise c.actor c.jurisdiction principal ancillary c.time

inductive GrantedPowerByCanon138 (c : ExecutiveInterpretationCase)
    (act : ActId) : Prop where
  | directly : InterpretedPowerByCanon138 c act →
      GrantedPowerByCanon138 c act
  | ancillary (principal : ActId) :
      AncillaryPowerByCanon138 c principal act →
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
    (delegated : c.delegatedExecutive)
    (authorized : InterpretedPowerByCanon138 c principal)
    (within : c.withinJurisdiction c.jurisdiction ancillary)
    (necessary : c.necessaryForExercise c.actor c.jurisdiction principal ancillary c.time) :
    GrantedPowerByCanon138 c ancillary :=
  .ancillary principal ⟨delegated,authorized,within,necessary⟩

theorem unrelated_act_does_not_follow_as_ancillary
    (c : ExecutiveInterpretationCase)
    (principal ancillary : ActId)
    (notNecessary : ¬ c.necessaryForExercise c.actor c.jurisdiction principal ancillary c.time) :
    ¬ AncillaryPowerByCanon138 c principal ancillary := by
  intro included
  exact notNecessary included.2.2.2

end CanonLaw.Stage4.ExecutivePowerInterpretation
