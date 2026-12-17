import CanonLaw.Stage4.CustomFormation
import CanonLaw.Stage4.LawInterpretiveMethods

/-! C.27, local witness in
`data/processed/reconciled-candidate-inventory.json`. “Best interpreter”
admits at least a preferential and a weighty-evidence reading. Both use a
qualified custom related to the same law; the module leaves selection of
the legal reading to interpretation review. -/
namespace CanonLaw.Stage4.CustomAsInterpreter

open CanonLaw.Ontology
open CanonLaw.Stage4.CustomFormation
open CanonLaw.Stage4.LawInterpretiveMethods

inductive BestInterpreterReading where | preferential | evidentiary
  deriving DecidableEq

structure CustomInterpretationCase where
  custom : FormationCase
  law : VersionId
  sameLaw : custom.law = law
  proposedReading : ReadingId
  interprets : CustomId → VersionId → ReadingId → Prop
  relevant : interprets custom.custom law proposedReading
  selection : BestInterpreterReading

inductive InterpretiveRoleByCanon27
    (c : CustomInterpretationCase) : Prop where
  | preferential : c.selection = .preferential →
      QualifiedCustomByCanons23to26 c.custom →
      InterpretiveRoleByCanon27 c
  | evidentiary : c.selection = .evidentiary →
      QualifiedCustomByCanons23to26 c.custom →
      InterpretiveRoleByCanon27 c

def MustConsiderCustomByCanon27 (c : CustomInterpretationCase) : Prop :=
  InterpretiveRoleByCanon27 c

def PreferCustomReadingByCanon27 (c : CustomInterpretationCase) : Prop :=
  c.selection = .preferential ∧ InterpretiveRoleByCanon27 c

theorem preferential_reading_requires_qualified_custom
    (c : CustomInterpretationCase)
    (preferred : PreferCustomReadingByCanon27 c) :
    QualifiedCustomByCanons23to26 c.custom := by
  cases preferred.2 with
  | preferential _ qualified => exact qualified
  | evidentiary selected _ =>
    rw [preferred.1] at selected
    cases selected

theorem evidentiary_reading_requires_consideration_without_preference
    (c : CustomInterpretationCase)
    (evidentiary : c.selection = .evidentiary)
    (qualified : QualifiedCustomByCanons23to26 c.custom) :
    MustConsiderCustomByCanon27 c ∧
      ¬ PreferCustomReadingByCanon27 c := by
  constructor
  · exact .evidentiary evidentiary qualified
  · intro preferred
    unfold PreferCustomReadingByCanon27 at preferred
    rw [evidentiary] at preferred
    cases preferred.1

end CanonLaw.Stage4.CustomAsInterpreter
