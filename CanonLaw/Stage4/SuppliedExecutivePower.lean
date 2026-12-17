import CanonLaw.Stage4.GovernancePowerKinds

/-! C.144 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. The common-error and
positive-probable-doubt predicates are supplied contextual findings about
an identified act. The rule supplies executive power in either forum; it
does not infer that error or doubt from an unsupported report. -/
namespace CanonLaw.Stage4.SuppliedExecutivePower

open CanonLaw.Ontology

inductive Forum where | external | internal deriving DecidableEq
inductive ErrorKind where | fact | law deriving DecidableEq
inductive Faculty where
  | canon882 | canon883 | canon966 | canon1111p1
  deriving DecidableEq

structure SupplyCase where
  facts : FactualModel
  actor : SubjectId
  action : ActId
  actionTime : Instant
  acts : facts.participant action actor .actor
  commonError : ActId → ErrorKind → Prop
  positiveDoubt : ActId → ErrorKind → Prop
  probableDoubt : ActId → ErrorKind → Prop

inductive SupplyGroundByCanon144 (c : SupplyCase) : Prop where
  | commonError (kind : ErrorKind) : c.commonError c.action kind →
      SupplyGroundByCanon144 c
  | probablePositiveDoubt (kind : ErrorKind) :
      c.positiveDoubt c.action kind → c.probableDoubt c.action kind →
      SupplyGroundByCanon144 c

def ExecutivePowerSuppliedByCanon144p1
    (c : SupplyCase) (_forum : Forum) : Prop :=
  SupplyGroundByCanon144 c

def FacultySuppliedByCanon144p2
    (c : SupplyCase) (_forum : Forum) (_faculty : Faculty) : Prop :=
  SupplyGroundByCanon144 c

theorem factual_common_error_supplies_both_forums
    (c : SupplyCase) (error : c.commonError c.action .fact) :
    ExecutivePowerSuppliedByCanon144p1 c .external ∧
      ExecutivePowerSuppliedByCanon144p1 c .internal :=
  ⟨.commonError .fact error, .commonError .fact error⟩

theorem improbable_doubt_alone_cannot_supply_power
    (c : SupplyCase)
    (noError : ∀ kind, ¬ c.commonError c.action kind)
    (noProbable : ∀ kind, ¬ c.probableDoubt c.action kind)
    (forum : Forum) : ¬ ExecutivePowerSuppliedByCanon144p1 c forum := by
  intro supplied
  cases supplied with
  | commonError kind error => exact noError kind error
  | probablePositiveDoubt kind _ probable => exact noProbable kind probable

theorem canon966_faculty_uses_same_supply_ground
    (c : SupplyCase) (forum : Forum)
    (ground : SupplyGroundByCanon144 c) :
    FacultySuppliedByCanon144p2 c forum .canon966 := ground

end CanonLaw.Stage4.SuppliedExecutivePower
