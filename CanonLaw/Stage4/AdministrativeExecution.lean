import CanonLaw.Stage4.AdministrativeActs

/-! Cc.40, 42–43, local witness in
`data/processed/reconciled-candidate-inventory.json`. These rules concern an
identified executor and execution, not automatic validity of the underlying
administrative act. -/
namespace CanonLaw.Stage4.AdministrativeExecution

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

structure ExecutionCase where
  administrativeAct : SingularAct
  executor : SubjectId
  execution : ActId
  executedAt : Instant
  authorizedExecutor : ActId → SubjectId → Prop
  executorAuthorized : authorizedExecutor administrativeAct.identity executor
  executionOf : ActId → ActId → Prop
  matchingExecution : executionOf execution administrativeAct.identity

structure LetterCase where
  executionCase : ExecutionCase
  letter : String
  letterOf : String → ActId → Prop
  identifiedLetter : letterOf letter executionCase.administrativeAct.identity
  receivedAt : SubjectId → String → Instant → Prop
  authenticityVerifiedAt : SubjectId → String → Instant → Prop
  integrityVerifiedAt : SubjectId → String → Instant → Prop
  issuerAuthorizedPriorNoticeAt : SubjectId → SubjectId → String → Instant → Prop

def ReceivedAndVerifiedBeforeExecution (c : LetterCase) : Prop :=
  ∃ receipt authenticity integrity,
    c.receivedAt c.executionCase.executor c.letter receipt ∧
    c.authenticityVerifiedAt c.executionCase.executor c.letter authenticity ∧
    c.integrityVerifiedAt c.executionCase.executor c.letter integrity ∧
    receipt.tick < c.executionCase.executedAt.tick ∧
    receipt.tick ≤ authenticity.tick ∧
    receipt.tick ≤ integrity.tick ∧
    authenticity.tick < c.executionCase.executedAt.tick ∧
    integrity.tick < c.executionCase.executedAt.tick

def PriorIssuerNoticeBeforeExecution (c : LetterCase) : Prop :=
  ∃ notice, c.issuerAuthorizedPriorNoticeAt
    c.executionCase.administrativeAct.issuer c.executionCase.executor
    c.letter notice ∧ notice.tick < c.executionCase.executedAt.tick

def Canon40ExecutionPreconditions (c : LetterCase) : Prop :=
  ReceivedAndVerifiedBeforeExecution c ∨ PriorIssuerNoticeBeforeExecution c

/-- C.40 gives an invalidating failure, not a converse validity rule. -/
def InvalidExecutionByCanon40 (c : LetterCase) : Prop :=
  ¬ Canon40ExecutionPreconditions c

theorem unverified_letter_without_prior_notice_invalidates_execution
    (c : LetterCase)
    (noAuthenticity : ∀ t,
      ¬ c.authenticityVerifiedAt c.executionCase.executor c.letter t)
    (noPriorNotice : ¬ PriorIssuerNoticeBeforeExecution c) :
    InvalidExecutionByCanon40 c := by
  intro preconditions
  rcases preconditions with normal | notice
  · rcases normal with ⟨_, authenticity, _, _, verified, _, _, _, _, _, _⟩
    exact noAuthenticity authenticity verified
  · exact noPriorNotice notice

/-- Verification at the same instant as execution does not establish
    the strict prior ordering required by c.40. -/
theorem no_prior_authenticity_or_notice_invalidates_execution
    (c : LetterCase)
    (allAuthLate : ∀ t, c.authenticityVerifiedAt c.executionCase.executor c.letter t →
      c.executionCase.executedAt.tick ≤ t.tick)
    (noNotice : ¬ PriorIssuerNoticeBeforeExecution c) :
    InvalidExecutionByCanon40 c := by
  intro preconditions
  rcases preconditions with normal | notice
  · rcases normal with ⟨_, auth, _, _, verified, _, _, _, _, before, _⟩
    exact (Nat.not_lt_of_ge (allAuthLate auth verified)) before
  · exact noNotice notice

theorem authorized_prior_notice_satisfies_canon40_exception
    (c : LetterCase) (noticeTime : Instant)
    (notice : c.issuerAuthorizedPriorNoticeAt
      c.executionCase.administrativeAct.issuer c.executionCase.executor
      c.letter noticeTime)
    (before : noticeTime.tick < c.executionCase.executedAt.tick) :
    Canon40ExecutionPreconditions c :=
  Or.inr ⟨noticeTime, notice, before⟩

theorem notice_after_execution_cannot_satisfy_prior_exception
    (c : LetterCase)
    (allNoticesLate : ∀ t, c.issuerAuthorizedPriorNoticeAt
      c.executionCase.administrativeAct.issuer c.executionCase.executor
      c.letter t → c.executionCase.executedAt.tick ≤ t.tick) :
    ¬ PriorIssuerNoticeBeforeExecution c := by
  intro prior
  rcases prior with ⟨time, notice, before⟩
  exact (Nat.not_lt_of_ge (allNoticesLate time notice)) before

/-- C.41's exceptions concern an executor entrusted only with execution.
Manifest appearance and inopportuneness are contextual assessments, not
objective nullity findings created by this rule. -/
structure MereExecutorCase where
  executionCase : ExecutionCase
  mereTaskOfExecution : Prop
  manifestlyNull : ActId → Prop
  manifestGraveCauseAgainstSustaining : ActId → Prop
  /-- Manifest appearance that the conditions attached to this act were
      not fulfilled; distinct from hidden objective nonfulfillment. -/
  manifestlyAppearsConditionsUnfulfilled : ActId → Prop
  inopportuneForPerson : ActId → SubjectId → Prop
  inopportuneForPlace : ActId → TerritoryId → Prop
  relevantPerson : SubjectId
  relevantPlace : TerritoryId
  assessedAt : Instant
  earliestFeasibleIssuerNotice : Instant
  noticeNotBeforeAssessment : assessedAt.tick ≤ earliestFeasibleIssuerNotice.tick
  issuerInformedAt : SubjectId → ActId → Instant → Prop

def MayRefuseByCanon41 (c : MereExecutorCase) : Prop :=
  c.mereTaskOfExecution ∧
    (c.manifestlyNull c.executionCase.administrativeAct.identity ∨
      c.manifestGraveCauseAgainstSustaining
        c.executionCase.administrativeAct.identity ∨
      c.manifestlyAppearsConditionsUnfulfilled
        c.executionCase.administrativeAct.identity)

def MustSuspendByCanon41 (c : MereExecutorCase) : Prop :=
  c.mereTaskOfExecution ∧
    (c.inopportuneForPerson c.executionCase.administrativeAct.identity
      c.relevantPerson ∨
    c.inopportuneForPlace c.executionCase.administrativeAct.identity
      c.relevantPlace)

/-- A refusal is an independently proposed decision; the permission to
    refuse does not establish that the executor actually refused. -/
def RefusalCompliesByCanon41 (c : MereExecutorCase) (refused : Prop) : Prop :=
  c.mereTaskOfExecution → refused → MayRefuseByCanon41 c

def SuspensionCompliesByCanon41 (c : MereExecutorCase) (suspended : Prop) : Prop :=
  MustSuspendByCanon41 c → suspended

def Canon41ImmediateIssuerNoticeDuty (c : MereExecutorCase) : Prop :=
  MayRefuseByCanon41 c ∨ MustSuspendByCanon41 c

def MeetsCanon41ImmediateNotice (c : MereExecutorCase) : Prop :=
  Canon41ImmediateIssuerNoticeDuty c →
    c.issuerInformedAt c.executionCase.administrativeAct.issuer
      c.executionCase.execution c.earliestFeasibleIssuerNotice

theorem no_manifest_exception_prevents_refusal
    (c : MereExecutorCase)
    (notNull : ¬ c.manifestlyNull c.executionCase.administrativeAct.identity)
    (noGraveCause : ¬ c.manifestGraveCauseAgainstSustaining
      c.executionCase.administrativeAct.identity)
    (conditionsMet : ¬ c.manifestlyAppearsConditionsUnfulfilled
      c.executionCase.administrativeAct.identity) :
    ¬ MayRefuseByCanon41 c := by
  intro refusal
  rcases refusal.2 with h | h | h
  · exact notNull h
  · exact noGraveCause h
  · exact conditionsMet h

theorem person_based_inopportuneness_requires_suspension
    (c : MereExecutorCase)
    (mere : c.mereTaskOfExecution)
    (inopportune : c.inopportuneForPerson
      c.executionCase.administrativeAct.identity c.relevantPerson) :
    MustSuspendByCanon41 c := ⟨mere, Or.inl inopportune⟩

theorem suspension_triggers_prompt_issuer_notice
    (c : MereExecutorCase)
    (suspend : MustSuspendByCanon41 c)
    (compliant : MeetsCanon41ImmediateNotice c) :
    c.issuerInformedAt c.executionCase.administrativeAct.issuer
      c.executionCase.execution c.earliestFeasibleIssuerNotice :=
  compliant (Or.inr suspend)

theorem refusal_triggers_prompt_issuer_notice
    (c : MereExecutorCase)
    (refuse : MayRefuseByCanon41 c)
    (compliant : MeetsCanon41ImmediateNotice c) :
    c.issuerInformedAt c.executionCase.administrativeAct.issuer
      c.executionCase.execution c.earliestFeasibleIssuerNotice :=
  compliant (Or.inl refuse)

inductive Canon42InvalidityReading where | bothFailures | eitherFailure

structure MandatedExecutionCase where
  executionCase : ExecutionCase
  proceedsAccordingToMandate : ActId → ActId → Prop
  essentialLetterConditionsFulfilled : ActId → ActId → Prop
  substantialProceduralFormObserved : ActId → ActId → Prop

def Canon42MandateDutySatisfied (c : MandatedExecutionCase) : Prop :=
  c.proceedsAccordingToMandate c.executionCase.execution
    c.executionCase.administrativeAct.identity

theorem execution_outside_mandate_violates_canon42_duty
    (c : MandatedExecutionCase)
    (outside : ¬ c.proceedsAccordingToMandate c.executionCase.execution
      c.executionCase.administrativeAct.identity) :
    ¬ Canon42MandateDutySatisfied c := outside

def InvalidExecutionByCanon42 (reading : Canon42InvalidityReading)
    (c : MandatedExecutionCase) : Prop :=
  match reading with
  | .bothFailures =>
      ¬ c.essentialLetterConditionsFulfilled c.executionCase.execution
        c.executionCase.administrativeAct.identity ∧
      ¬ c.substantialProceduralFormObserved c.executionCase.execution
        c.executionCase.administrativeAct.identity
  | .eitherFailure =>
      ¬ c.essentialLetterConditionsFulfilled c.executionCase.execution
        c.executionCase.administrativeAct.identity ∨
      ¬ c.substantialProceduralFormObserved c.executionCase.execution
        c.executionCase.administrativeAct.identity

theorem both_essential_and_form_failures_invalidate_under_either_reading
    (c : MandatedExecutionCase)
    (essential : ¬ c.essentialLetterConditionsFulfilled
      c.executionCase.execution c.executionCase.administrativeAct.identity)
    (form : ¬ c.substantialProceduralFormObserved
      c.executionCase.execution c.executionCase.administrativeAct.identity) :
    ∀ reading, InvalidExecutionByCanon42 reading c := by
  intro reading
  cases reading with
  | bothFailures => exact ⟨essential, form⟩
  | eitherFailure => exact Or.inl essential

theorem both_failures_reading_is_narrower
    (c : MandatedExecutionCase)
    (invalid : InvalidExecutionByCanon42 .bothFailures c) :
    InvalidExecutionByCanon42 .eitherFailure c := Or.inl invalid.1

structure SubstitutionCase where
  executionCase : ExecutionCase
  substitute : SubjectId
  prudentJudgment : SubjectId → SubjectId → ActId → Prop
  substitutionProhibited : ActId → Prop
  chosenForPersonalQualifications : ActId → SubjectId → Prop
  substitutePredetermined : ActId → Prop
  assignsPreparatoryActs : SubjectId → SubjectId → ActId → Prop

def MaySubstituteExecutorByCanon43 (c : SubstitutionCase) : Prop :=
  c.prudentJudgment c.executionCase.executor c.substitute
    c.executionCase.administrativeAct.identity ∧
  ¬ c.substitutionProhibited c.executionCase.administrativeAct.identity ∧
  ¬ c.chosenForPersonalQualifications
    c.executionCase.administrativeAct.identity c.executionCase.executor ∧
  ¬ c.substitutePredetermined c.executionCase.administrativeAct.identity ∧
  c.substitute ≠ c.executionCase.executor

/-- Actual entrustment is separate from the permission to entrust. -/
def PreparatoryAssignmentOccurred (c : SubstitutionCase) : Prop :=
  c.assignsPreparatoryActs c.executionCase.executor c.substitute
    c.executionCase.administrativeAct.identity

def SubstitutionBarByCanon43 (c : SubstitutionCase) : Prop :=
  c.substitutionProhibited c.executionCase.administrativeAct.identity ∨
    c.chosenForPersonalQualifications
      c.executionCase.administrativeAct.identity c.executionCase.executor ∨
    c.substitutePredetermined c.executionCase.administrativeAct.identity

/-- The special permission to entrust preparatory acts when substitution
    is barred. This route does not decide permission under other norms. -/
def MayAssignPreparatoryActsByCanon43 (c : SubstitutionCase) : Prop :=
  c.executionCase.authorizedExecutor
    c.executionCase.administrativeAct.identity c.executionCase.executor ∧
  c.substitute ≠ c.executionCase.executor ∧ SubstitutionBarByCanon43 c

theorem personal_selection_blocks_substitution
    (c : SubstitutionCase)
    (personal : c.chosenForPersonalQualifications
      c.executionCase.administrativeAct.identity c.executionCase.executor) :
    ¬ MaySubstituteExecutorByCanon43 c := by
  intro substitute
  exact substitute.2.2.1 personal

theorem preparatory_assignment_survives_substitution_bar
    (c : SubstitutionCase)
    (assignment : c.assignsPreparatoryActs c.executionCase.executor
      c.substitute c.executionCase.administrativeAct.identity)
    (bar : c.substitutionProhibited c.executionCase.administrativeAct.identity)
    (other : c.substitute ≠ c.executionCase.executor) :
    PreparatoryAssignmentOccurred c ∧
      MayAssignPreparatoryActsByCanon43 c ∧
      ¬ MaySubstituteExecutorByCanon43 c := by
  constructor
  · exact assignment
  constructor
  · exact ⟨c.executionCase.executorAuthorized, other, Or.inl bar⟩
  · intro substitution
    exact substitution.2.1 bar

end CanonLaw.Stage4.AdministrativeExecution
