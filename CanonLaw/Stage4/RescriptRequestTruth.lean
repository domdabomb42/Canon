import CanonLaw.Stage4.AdministrativeActs

/-! C.63 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. Required disclosures,
proposed motivating reasons, objective truth at the relevant time, and the
motu-proprio exception remain distinct. No absence of evidence is converted
to established falsity. -/
namespace CanonLaw.Stage4.RescriptRequestTruth

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

inductive DisclosureGround where
  | law (source : WitnessId)
  | style
  | canonicalPractice

structure RescriptTruthCase where
  timing : RescriptTimingCase
  request : ActId
  requestedRescript : ActId → ActId → Prop
  identifiedRequest : requestedRescript request timing.rescript.identity
  requiredBy : String → DisclosureGround → Prop
  expressedInRequest : ActId → String → Prop
  favorGrantedMotuProprio : ActId → Prop
  proposedReasons : List String
  reasonProposedInRequest : ActId → String → Prop
  proposalCoherent : ∀ reason,
    reason ∈ proposedReasons ↔ reasonProposedInRequest request reason
  motivatingReasonTrueAt : String → Instant → Prop

def RequiredDisclosure (c : RescriptTruthCase) (item : String) : Prop :=
  ∃ ground, c.requiredBy item ground

inductive InvalidForSubreptionByCanon63p1
    (c : RescriptTruthCase) : Prop where
  | omittedRequired (item : String) :
      RequiredDisclosure c item →
      ¬ c.expressedInRequest c.request item →
      ¬ c.favorGrantedMotuProprio c.timing.rescript.identity →
      InvalidForSubreptionByCanon63p1 c

theorem required_omission_invalidates_non_motu_proprio_rescript
    (c : RescriptTruthCase) (item : String)
    (required : RequiredDisclosure c item)
    (omitted : ¬ c.expressedInRequest c.request item)
    (notMotuProprio : ¬ c.favorGrantedMotuProprio
      c.timing.rescript.identity) :
    InvalidForSubreptionByCanon63p1 c :=
  .omittedRequired item required omitted notMotuProprio

theorem motu_proprio_favor_blocks_this_subreption_route
    (c : RescriptTruthCase)
    (motu : c.favorGrantedMotuProprio c.timing.rescript.identity) :
    ¬ InvalidForSubreptionByCanon63p1 c := by
  intro invalid
  cases invalid with
  | omittedRequired _ _ _ notMotu => exact notMotu motu

/-- P.3 selects the time at which the p.2 motivating reasons are tested. -/
inductive MotivatingReasonTimeByCanon63p3
    (c : RescriptTruthCase) : Instant → Prop where
  | noExecutor :
      c.timing.executor = none →
      MotivatingReasonTimeByCanon63p3 c c.timing.letterGivenAt
  | executor (person : SubjectId) (t : Instant) :
      c.timing.executor = some person →
      c.timing.rescript.executedAt = some t →
      c.timing.executionOfRescriptBy c.timing.rescript.identity person t →
      MotivatingReasonTimeByCanon63p3 c t

def SomeMotivatingReasonTrue (c : RescriptTruthCase) (t : Instant) : Prop :=
  ∃ reason, reason ∈ c.proposedReasons ∧
    c.motivatingReasonTrueAt reason t

inductive InvalidForObreptionByCanon63p2
    (c : RescriptTruthCase) : Prop where
  | noTrueReason (t : Instant) :
      c.proposedReasons ≠ [] →
      MotivatingReasonTimeByCanon63p3 c t →
      ¬ SomeMotivatingReasonTrue c t →
      InvalidForObreptionByCanon63p2 c

theorem every_proposed_reason_false_at_relevant_time_invalidates
    (c : RescriptTruthCase) (t : Instant)
    (proposed : c.proposedReasons ≠ [])
    (relevant : MotivatingReasonTimeByCanon63p3 c t)
    (allFalse : ∀ reason, reason ∈ c.proposedReasons →
      ¬ c.motivatingReasonTrueAt reason t) :
    InvalidForObreptionByCanon63p2 c := by
  apply InvalidForObreptionByCanon63p2.noTrueReason t proposed relevant
  intro someTrue
  rcases someTrue with ⟨reason, listed, true⟩
  exact allFalse reason listed true

theorem motivating_reason_time_unique (c : RescriptTruthCase)
    (a b : Instant)
    (first : MotivatingReasonTimeByCanon63p3 c a)
    (second : MotivatingReasonTimeByCanon63p3 c b) : a = b := by
  cases first with
  | noExecutor none =>
      cases second with
      | noExecutor _ => rfl
      | executor _ _ some _ _ => rw [none] at some; cases some
  | executor _ _ some executed _ =>
      cases second with
      | noExecutor none => rw [none] at some; cases some
      | executor _ _ _ executed2 _ =>
          exact Option.some.inj (executed.symm.trans executed2)

theorem one_true_motivating_reason_blocks_obreption_route
    (c : RescriptTruthCase) (t : Instant)
    (reason : String) (listed : reason ∈ c.proposedReasons)
    (trueAt : c.motivatingReasonTrueAt reason t)
    (selected : MotivatingReasonTimeByCanon63p3 c t) :
    ¬ InvalidForObreptionByCanon63p2 c := by
  intro invalid
  cases invalid with
  | noTrueReason other _ relevant noTrue =>
      have same := motivating_reason_time_unique c other t relevant selected
      subst other
      exact noTrue ⟨reason, listed, trueAt⟩

theorem no_executor_tests_reasons_at_delivery
    (c : RescriptTruthCase)
    (none : c.timing.executor = none) :
    MotivatingReasonTimeByCanon63p3 c c.timing.letterGivenAt :=
  .noExecutor none

theorem executor_tests_reasons_at_execution
    (c : RescriptTruthCase) (person : SubjectId) (t : Instant)
    (executor : c.timing.executor = some person)
    (executed : c.timing.rescript.executedAt = some t)
    (byExecutor : c.timing.executionOfRescriptBy c.timing.rescript.identity person t) :
    MotivatingReasonTimeByCanon63p3 c t :=
  .executor person t executor executed byExecutor

end CanonLaw.Stage4.RescriptRequestTruth
