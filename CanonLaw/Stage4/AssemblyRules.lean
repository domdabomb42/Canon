import CanonLaw.Core.Coherence

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
c.95 §§1–2. A rule's content is explicitly supplied; attendance and
occurrence are objective case facts, not inferred from the rule. -/
namespace CanonLaw.Stage4.AssemblyRules

open CanonLaw.Ontology

inductive AssemblyKind where
  | ecclesiasticalMeeting | faithfulMeeting | otherCelebration
  deriving Repr, DecidableEq

inductive OrderTopic where
  | constitution | direction | procedure
  deriving Repr, DecidableEq

structure Assembly where
  event : EventId
  kind : AssemblyKind
  convener : SubjectId

/-- One ordinance of order, scoped to an assembly and a subject matter.
The required conduct is text-specific and may differ among participants. -/
structure OrderRule where
  assembly : EventId
  topic : OrderTopic
  requiredConduct : SubjectId → Prop

structure AssemblyCase where
  facts : CoherentFacts
  assembly : Assembly
  instant : Instant
  occurred : facts.facts.eventOccurred assembly.event instant
  participates : SubjectId → EventId → Prop
  adoptedRule : OrderRule → Prop

def Canon95Binds (c : AssemblyCase) (rule : OrderRule)
    (person : SubjectId) : Prop :=
  c.adoptedRule rule ∧ rule.assembly = c.assembly.event ∧
    c.participates person c.assembly.event

def Canon95Observed (c : AssemblyCase) (rule : OrderRule)
    (person : SubjectId) : Prop :=
  Canon95Binds c rule person → rule.requiredConduct person

theorem canon95_participant_bound (c : AssemblyCase) (rule : OrderRule)
    (person : SubjectId) (adopted : c.adoptedRule rule)
    (same : rule.assembly = c.assembly.event)
    (attends : c.participates person c.assembly.event) :
    Canon95Binds c rule person := ⟨adopted, same, attends⟩

theorem canon95_wrong_assembly_does_not_bind (c : AssemblyCase)
    (rule : OrderRule) (person : SubjectId)
    (other : rule.assembly ≠ c.assembly.event) :
    ¬ Canon95Binds c rule person := by
  intro binds
  exact other binds.2.1

theorem canon95_nonparticipant_not_bound (c : AssemblyCase)
    (rule : OrderRule) (person : SubjectId)
    (absent : ¬ c.participates person c.assembly.event) :
    ¬ Canon95Binds c rule person := by
  intro binds
  exact absent binds.2.2

theorem canon95_violation_requires_bound_participant (c : AssemblyCase)
    (rule : OrderRule) (person : SubjectId)
    (binds : Canon95Binds c rule person)
    (contraryConduct : ¬ rule.requiredConduct person) :
    ¬ Canon95Observed c rule person := by
  intro observed
  unfold Canon95Observed at observed
  exact contraryConduct (observed binds)

theorem canon95_observance_for_bound_person (c : AssemblyCase)
    (rule : OrderRule) (person : SubjectId)
    (conduct : rule.requiredConduct person) :
    Canon95Observed c rule person := by
  unfold Canon95Observed
  intro _
  exact conduct

end CanonLaw.Stage4.AssemblyRules
