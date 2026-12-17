import CanonLaw.Stage4.AdministrativeActs

/-! C.37, local witness in `data/processed/reconciled-candidate-inventory.json`.
Writtenness and execution are supplied facts about identified acts. Two
readings of the execution sentence's scope remain explicit. -/
namespace CanonLaw.Stage4.AdministrativeWriting

open CanonLaw.Ontology

inductive ExecutionWritingScope where
  | everyCommissariatAct
  | externalForumCommissariatAct

structure WritingCase where
  act : AdministrativeActs.SingularAct
  externalForum : Prop
  commissariatForm : Prop
  executionOf : ActId → ActId → Prop
  executionWritten : ActId → Prop

def ExecutionWritingApplies (reading : ExecutionWritingScope)
    (c : WritingCase) : Prop :=
  c.commissariatForm ∧
    match reading with
    | .everyCommissariatAct => True
    | .externalForumCommissariatAct => c.externalForum

/-- This is the content of both writing duties, rather than a conclusion
that the act is valid or effective. -/
def MeetsCanon37WritingDuties (reading : ExecutionWritingScope)
    (c : WritingCase) : Prop :=
  (c.externalForum → c.act.written) ∧
    (ExecutionWritingApplies reading c →
      ∀ execution, c.executionOf execution c.act.identity →
        c.executionWritten execution)

theorem external_forum_act_requires_writing
    (reading : ExecutionWritingScope) (c : WritingCase)
    (duties : MeetsCanon37WritingDuties reading c)
    (external : c.externalForum) : c.act.written :=
  duties.1 external

theorem identified_commissariat_execution_requires_writing
    (reading : ExecutionWritingScope) (c : WritingCase)
    (duties : MeetsCanon37WritingDuties reading c)
    (scope : ExecutionWritingApplies reading c)
    (execution : ActId)
    (relation : c.executionOf execution c.act.identity) :
    c.executionWritten execution :=
  duties.2 scope execution relation

theorem unwritten_external_act_violates_canon37
    (reading : ExecutionWritingScope) (c : WritingCase)
    (external : c.externalForum) (unwritten : ¬ c.act.written) :
    ¬ MeetsCanon37WritingDuties reading c := by
  intro duties
  exact unwritten (external_forum_act_requires_writing reading c duties external)

theorem unwritten_identified_execution_violates_canon37
    (reading : ExecutionWritingScope) (c : WritingCase)
    (scope : ExecutionWritingApplies reading c)
    (execution : ActId)
    (relation : c.executionOf execution c.act.identity)
    (unwritten : ¬ c.executionWritten execution) :
    ¬ MeetsCanon37WritingDuties reading c := by
  intro duties
  exact unwritten (identified_commissariat_execution_requires_writing
    reading c duties scope execution relation)

theorem unrelated_execution_does_not_create_writing_duty
    (reading : ExecutionWritingScope) (c : WritingCase)
    (execution : ActId)
    (unrelated : ¬ c.executionOf execution c.act.identity)
    (otherWritten : ∀ e, c.executionOf e c.act.identity → c.executionWritten e)
    (actWritten : c.act.written) :
    MeetsCanon37WritingDuties reading c ∧
      ¬ c.executionOf execution c.act.identity := by
  exact ⟨⟨fun _ => actWritten, fun _ => otherWritten⟩, unrelated⟩

theorem broad_execution_reading_entails_narrow_reading
    (c : WritingCase)
    (duties : MeetsCanon37WritingDuties .everyCommissariatAct c) :
    MeetsCanon37WritingDuties .externalForumCommissariatAct c := by
  refine ⟨duties.1, ?_⟩
  intro scope execution related
  exact duties.2 ⟨scope.1, trivial⟩ execution related

end CanonLaw.Stage4.AdministrativeWriting
