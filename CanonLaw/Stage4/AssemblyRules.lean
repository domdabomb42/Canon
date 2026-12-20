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

structure AssemblyRuleContext where
  assembly : Assembly
  ecclesiasticalAuthorityConvoked : EventId → SubjectId → Prop
  faithfulFreelyConvoked : EventId → SubjectId → Prop
  isCelebration : EventId → Prop
  kindEstablished :
    match assembly.kind with
    | .ecclesiasticalMeeting => ecclesiasticalAuthorityConvoked assembly.event assembly.convener
    | .faithfulMeeting => faithfulFreelyConvoked assembly.event assembly.convener
    | .otherCelebration => isCelebration assembly.event
  adoptedRule : OrderRule → Prop
  definesTopic : OrderRule → OrderTopic → Prop

def IsRuleOfOrderByCanon95p1 (c : AssemblyRuleContext) (rule : OrderRule) : Prop :=
  c.adoptedRule rule ∧ rule.assembly = c.assembly.event ∧
  c.definesTopic rule rule.topic

structure AssemblyCase extends AssemblyRuleContext where
  facts : CoherentFacts
  instant : Instant
  occurred : facts.facts.eventOccurred assembly.event instant
  participates : SubjectId → EventId → Prop

def Canon95Binds (c : AssemblyCase) (rule : OrderRule)
    (person : SubjectId) : Prop :=
  IsRuleOfOrderByCanon95p1 c.toAssemblyRuleContext rule ∧
    c.participates person c.assembly.event

def Canon95Observed (c : AssemblyCase) (rule : OrderRule)
    (person : SubjectId) : Prop :=
  Canon95Binds c rule person ∧ rule.requiredConduct person

def Canon95Violation (c : AssemblyCase) (rule : OrderRule)
    (person : SubjectId) : Prop :=
  Canon95Binds c rule person ∧ ¬ rule.requiredConduct person

theorem canon95_participant_bound (c : AssemblyCase) (rule : OrderRule)
    (person : SubjectId) (adopted : c.adoptedRule rule)
    (same : rule.assembly = c.assembly.event)
    (content : c.definesTopic rule rule.topic)
    (attends : c.participates person c.assembly.event) :
    Canon95Binds c rule person := ⟨⟨adopted, same, content⟩, attends⟩

theorem canon95_wrong_assembly_does_not_bind (c : AssemblyCase)
    (rule : OrderRule) (person : SubjectId)
    (other : rule.assembly ≠ c.assembly.event) :
    ¬ Canon95Binds c rule person := by
  intro binds
  exact other binds.1.2.1

theorem canon95_nonparticipant_not_bound (c : AssemblyCase)
    (rule : OrderRule) (person : SubjectId)
    (absent : ¬ c.participates person c.assembly.event) :
    ¬ Canon95Binds c rule person := by
  intro binds
  exact absent binds.2

theorem canon95_violation_requires_bound_participant
    (c : AssemblyCase) (rule : OrderRule) (person : SubjectId)
    (violation : Canon95Violation c rule person) :
    Canon95Binds c rule person :=
  violation.1

theorem canon95_observance_for_bound_person (c : AssemblyCase)
    (rule : OrderRule) (person : SubjectId)
    (bound : Canon95Binds c rule person)
    (conduct : rule.requiredConduct person) :
    Canon95Observed c rule person :=
  ⟨bound, conduct⟩

end CanonLaw.Stage4.AssemblyRules
