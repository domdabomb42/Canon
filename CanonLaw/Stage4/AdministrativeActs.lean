import CanonLaw.Stage4.Governance
import CanonLaw.Core.Evidence
import CanonLaw.Sources.Identity

/-! Local witness scope: CIC 1983 cc.35–93. The records distinguish acts,
notice, effects, privileges and dispensations without selecting versions. -/
namespace CanonLaw.Stage4.AdministrativeActs

open CanonLaw.Ontology

inductive Kind where | decree | precept | rescript deriving Repr, DecidableEq

structure SingularAct where
  identity : ActId
  kind : Kind
  issuer : SubjectId
  beneficiary : SubjectId
  issuedAt : Instant
  communicatedAt : Option Instant
  executedAt : Option Instant
  executorRequired : Bool
  written : Prop
  issuerCompetent : Prop
  injuresAcquiredRight : Prop
  contraryLawOrCustom : Prop
  expressDerogation : Prop

/-- A singular precept is a species of decree under c.49 even though
    Kind tracks the specific form separately. -/
def IsSingularDecreeKind (a : SingularAct) : Prop :=
  a.kind = .decree ∨ a.kind = .precept

def effectUnblocked (a : SingularAct) : Prop :=
  a.issuerCompetent ∧
    (¬ a.injuresAcquiredRight ∧ ¬ a.contraryLawOrCustom ∨ a.expressDerogation)

def effectTriggered (a : SingularAct) (t : Instant) : Prop :=
  if a.executorRequired then a.executedAt = some t
  else a.communicatedAt = some t

theorem executor_required_needs_execution (a : SingularAct) (t : Instant)
    (required : a.executorRequired = true) (h : effectTriggered a t) :
    a.executedAt = some t := by simpa [effectTriggered, required] using h

theorem no_effect_from_undisclosed_unexecuted_act (a : SingularAct)
    (noNotice : a.communicatedAt = none)
    (noExecution : a.executedAt = none) (t : Instant) :
    ¬ effectTriggered a t := by
  unfold effectTriggered
  cases a.executorRequired <;> simp [noNotice, noExecution]

theorem acquired_right_blocks_without_derogation (a : SingularAct)
    (injury : a.injuresAcquiredRight) (noClause : ¬ a.expressDerogation) :
    ¬ effectUnblocked a := by
  intro h
  cases h.2 with
  | inl h => exact h.1 injury
  | inr h => exact noClause h

/-- C.44's successor is identified by an office succession fact, not by
mere similarity of names or by assumption that every holder is an executor. -/
structure ExecutorSuccessionCase where
  act : SingularAct
  facts : CoherentFacts
  executorOffice : OfficeId
  originalExecutor : PhysicalPersonId
  successor : PhysicalPersonId
  instant : Instant
  originallyAssigned : ActId → PhysicalPersonId → Prop
  succeedsInOffice : PhysicalPersonId → PhysicalPersonId → OfficeId → Prop
  selectedForPersonalQualifications : Prop

def MaySuccessorExecuteByCanon44 (c : ExecutorSuccessionCase) : Prop :=
  c.act.executorRequired = true ∧
  c.originallyAssigned c.act.identity c.originalExecutor ∧
  c.succeedsInOffice c.successor c.originalExecutor c.executorOffice ∧
  c.facts.facts.officeHeld c.successor c.executorOffice c.instant ∧
  ¬ c.selectedForPersonalQualifications

theorem office_successor_may_execute_without_personal_selection
    (c : ExecutorSuccessionCase)
    (requiresExecutor : c.act.executorRequired = true)
    (assigned : c.originallyAssigned c.act.identity c.originalExecutor)
    (successor : c.succeedsInOffice c.successor c.originalExecutor
      c.executorOffice)
    (holds : c.facts.facts.officeHeld c.successor c.executorOffice c.instant)
    (notPersonal : ¬ c.selectedForPersonalQualifications) :
    MaySuccessorExecuteByCanon44 c :=
  ⟨requiresExecutor, assigned, successor, holds, notPersonal⟩

theorem personal_selection_blocks_successor_route (c : ExecutorSuccessionCase)
    (personal : c.selectedForPersonalQualifications) :
    ¬ MaySuccessorExecuteByCanon44 c := by
  intro route
  exact route.2.2.2.2 personal

/-- C.45 permits a retry of the same administrative act after an erroneous
execution. The prior event is coherent; the proposed retry need not yet have
occurred. -/
structure ExecutionRetryCase where
  act : SingularAct
  facts : CoherentFacts
  executor : SubjectId
  firstExecution : Event
  firstOccurred : eventCoherent facts firstExecution
  firstRelated : facts.relatedEvent act.identity firstExecution.id
  executorOf : EventId → ActId → SubjectId → Prop
  executorParticipated : executorOf firstExecution.id act.identity executor
  erroneousExecution : EventId → SubjectId → Prop
  proposedRetry : EventId
  proposedAt : Instant
  retryLater : firstExecution.occurredAt.tick < proposedAt.tick
  retriesSameAct : EventId → ActId → Prop
  stillExecutorAt : ActId → SubjectId → Instant → Prop

def MayRetryByCanon45 (c : ExecutionRetryCase) : Prop :=
  c.erroneousExecution c.firstExecution.id c.executor ∧
    c.retriesSameAct c.proposedRetry c.act.identity ∧
    c.stillExecutorAt c.act.identity c.executor c.proposedAt ∧
    c.proposedRetry ≠ c.firstExecution.id

theorem erroneous_execution_allows_same_act_retry (c : ExecutionRetryCase)
    (error : c.erroneousExecution c.firstExecution.id c.executor)
    (same : c.retriesSameAct c.proposedRetry c.act.identity)
    (stillExecutor : c.stillExecutorAt c.act.identity c.executor c.proposedAt)
    (newEvent : c.proposedRetry ≠ c.firstExecution.id) :
    MayRetryByCanon45 c := ⟨error, same, stillExecutor, newEvent⟩

theorem unrelated_retry_not_authorized_by_canon45 (c : ExecutionRetryCase)
    (different : ¬ c.retriesSameAct c.proposedRetry c.act.identity) :
    ¬ MayRetryByCanon45 c := by
  intro retry
  exact different retry.2.1

structure DispensationCase where
  act : SingularAct
  merelyEcclesiasticalLaw : Prop
  constitutiveNorm : Prop
  authorityToDispense : Prop
  justReasonableCause : Option Bool
  legislatorOrSuperior : Prop

def dispensableSubject (d : DispensationCase) : Prop :=
  d.merelyEcclesiasticalLaw ∧ ¬ d.constitutiveNorm

def authorityGround (d : DispensationCase) : Prop :=
  d.act.issuerCompetent ∧ d.authorityToDispense

def causeEstablished (d : DispensationCase) : Prop :=
  d.justReasonableCause = some true

theorem constitutive_norm_not_dispensable (d : DispensationCase)
    (h : d.constitutiveNorm) : ¬ dispensableSubject d := by
  intro ground
  exact ground.2 h

theorem unknown_cause_not_established (d : DispensationCase)
    (h : d.justReasonableCause = none) : ¬ causeEstablished d := by
  simp [causeEstablished, h]

theorem authority_does_not_create_cause :
    ∃ authority cause : Prop, authority ∧ ¬ cause := by
  exact ⟨True, False, trivial, id⟩

/-- C.46 says expiry of the issuing authority alone does not terminate an
administrative act. Other termination causes remain outside this rule. -/
structure IssuerExpiryCase where
  act : SingularAct
  authorityExpiredAt : Instant
  authorityExpiryOf : SubjectId → Instant → Prop
  actualIssuerExpiry : authorityExpiryOf act.issuer authorityExpiredAt
  assessmentTime : Instant
  afterExpiry : authorityExpiredAt.tick ≤ assessmentTime.tick
  expressContrarySource : Option WitnessId
  /-- An applicable legal witness expressly providing cessation of this act. -/
  expresslyEndsOnExpiry : WitnessId → ActId → Prop

def ExpressExpiryException (c : IssuerExpiryCase) : Prop :=
  ∃ witness, c.expresslyEndsOnExpiry witness c.act.identity

def IssuerExpiryDoesNotTerminateByCanon46 (c : IssuerExpiryCase) : Prop :=
  ¬ ExpressExpiryException c

theorem issuer_expiry_alone_does_not_terminate (c : IssuerExpiryCase)
    (noException : ∀ witness, ¬ c.expresslyEndsOnExpiry witness c.act.identity) :
    IssuerExpiryDoesNotTerminateByCanon46 c := by
  intro exception
  rcases exception with ⟨witness, ends⟩
  exact noException witness ends

theorem express_law_can_end_act_on_issuer_expiry (c : IssuerExpiryCase)
    (witness : WitnessId) (_named : c.expressContrarySource = some witness)
    (ends : c.expresslyEndsOnExpiry witness c.act.identity) :
    ¬ IssuerExpiryDoesNotTerminateByCanon46 c := by
  intro persists
  exact persists ⟨witness, ends⟩

/-- C.51 requires writing for a decree and reasons, at least summarily,
when that decree is a decision. It states a duty, not automatic invalidity. -/
structure DecreeWritingCase where
  act : SingularAct
  isDecision : ActId → Prop
  reasonsSummarilyExpressed : ActId → Prop

def Canon51DutySatisfied (c : DecreeWritingCase) : Prop :=
  IsSingularDecreeKind c.act →
    c.act.written ∧
      (c.isDecision c.act.identity → c.reasonsSummarilyExpressed c.act.identity)

theorem written_decision_with_reasons_satisfies_canon51
    (c : DecreeWritingCase) (written : c.act.written)
    (reasons : c.reasonsSummarilyExpressed c.act.identity) :
    Canon51DutySatisfied c := by
  intro _
  exact ⟨written, fun _ => reasons⟩

theorem unwritten_decree_violates_canon51 (c : DecreeWritingCase)
    (decree : c.act.kind = .decree) (unwritten : ¬ c.act.written) :
    ¬ Canon51DutySatisfied c := by
  intro duty
  exact unwritten (duty (Or.inl decree)).1

theorem decision_without_reasons_violates_canon51 (c : DecreeWritingCase)
    (decree : c.act.kind = .decree)
    (decision : c.isDecision c.act.identity)
    (noReasons : ¬ c.reasonsSummarilyExpressed c.act.identity) :
    ¬ Canon51DutySatisfied c := by
  intro duty
  exact noReasons ((duty (Or.inl decree)).2 decision)

theorem unwritten_precept_violates_canon51 (c : DecreeWritingCase)
    (precept : c.act.kind = .precept) (unwritten : ¬ c.act.written) :
    ¬ Canon51DutySatisfied c := by
  intro duty
  exact unwritten (duty (Or.inr precept)).1

theorem nondecision_needs_no_reasons_under_canon51
    (c : DecreeWritingCase) (written : c.act.written)
    (notDecision : ¬ c.isDecision c.act.identity) :
    Canon51DutySatisfied c := by
  intro _
  exact ⟨written, fun decision => False.elim (notDecision decision)⟩

/-- C.58 §1 has two independent routes: legitimate revocation by competent
authority and cessation of the underlying law the decree executed. -/
structure DecreeRevocation where
  act : ActId
  event : EventId
  issuer : SubjectId
  target : ActId

structure DecreeCessationCase where
  decree : SingularAct
  isDecree : IsSingularDecreeKind decree
  facts : CoherentFacts
  underlyingLaw : VersionId
  issuedToExecute : ActId → VersionId → Prop
  revocationRecorded : DecreeRevocation → Prop
  revocationLegitimate : DecreeRevocation → Prop
  competentRevoker : SubjectId → ActId → Instant → Prop
  lawCeasedAt : VersionId → Instant → Prop

def CompetentDecreeRevocation (c : DecreeCessationCase) : Prop :=
  ∃ revocation time,
    c.revocationRecorded revocation ∧
    c.revocationLegitimate revocation ∧
    c.competentRevoker revocation.issuer c.decree.identity time ∧
    revocation.target = c.decree.identity ∧
    c.facts.actEvent revocation.act = some revocation.event ∧
    c.facts.facts.participant revocation.act revocation.issuer .actor ∧
    c.facts.facts.eventOccurred revocation.event time ∧
    c.decree.issuedAt.tick ≤ time.tick

def ExecutedLawCeased (c : DecreeCessationCase) : Prop :=
  c.issuedToExecute c.decree.identity c.underlyingLaw ∧
  ∃ time, c.lawCeasedAt c.underlyingLaw time ∧
    c.decree.issuedAt.tick ≤ time.tick

inductive CeasedByCanon58p1 (c : DecreeCessationCase) : Prop where
  | revoked : CompetentDecreeRevocation c → CeasedByCanon58p1 c
  | underlyingLaw : ExecutedLawCeased c → CeasedByCanon58p1 c

theorem competent_revocation_ends_decree_under_canon58
    (c : DecreeCessationCase) (revoked : CompetentDecreeRevocation c) :
    CeasedByCanon58p1 c := CeasedByCanon58p1.revoked revoked

theorem underlying_law_cessation_ends_executory_decree
    (c : DecreeCessationCase) (law : ExecutedLawCeased c) :
    CeasedByCanon58p1 c := CeasedByCanon58p1.underlyingLaw law

theorem neither_canon58_route_no_canon58_cessation
    (c : DecreeCessationCase)
    (noRevocation : ¬ CompetentDecreeRevocation c)
    (lawContinues : ¬ ExecutedLawCeased c) :
    ¬ CeasedByCanon58p1 c := by
  intro ended
  cases ended with
  | revoked h => exact noRevocation h
  | underlyingLaw h => exact lawContinues h

/-- C.58 §2 applies only to a precept lacking a legitimate document and
to the expiry of the issuing authority's power. -/
structure PreceptCessationCase where
  precept : SingularAct
  isPrecept : precept.kind = .precept
  facts : CoherentFacts
  legitimateDocument : ActId → Prop
  authorityExpiryEvent : EventId
  expiryTime : Instant
  authorityEnded : SubjectId → ActId → EventId → Prop
  expiryOccurred : facts.facts.eventOccurred authorityExpiryEvent expiryTime

inductive CeasedByCanon58p2 (c : PreceptCessationCase) : Prop where
  | undocumentedExpiry :
      ¬ c.legitimateDocument c.precept.identity →
      c.authorityEnded c.precept.issuer c.precept.identity c.authorityExpiryEvent →
      c.precept.issuedAt.tick ≤ c.expiryTime.tick →
      CeasedByCanon58p2 c

theorem undocumented_precept_ends_with_issuer_authority
    (c : PreceptCessationCase)
    (undocumented : ¬ c.legitimateDocument c.precept.identity)
    (ended : c.authorityEnded c.precept.issuer c.precept.identity c.authorityExpiryEvent)
    (order : c.precept.issuedAt.tick ≤ c.expiryTime.tick) :
    CeasedByCanon58p2 c :=
  CeasedByCanon58p2.undocumentedExpiry undocumented ended order

theorem documented_precept_not_ended_by_this_route
    (c : PreceptCessationCase)
    (documented : c.legitimateDocument c.precept.identity) :
    ¬ CeasedByCanon58p2 c := by
  intro ended
  cases ended with
  | undocumentedExpiry undocumented _ _ => exact undocumented documented

/-- C.60's express prohibition is tied to an identified source and
requester. Absence of such a prohibition permits a request for any rescript;
it does not guarantee a grant. -/
structure RescriptRequestCase where
  requestedRescript : ActId
  requester : SubjectId
  prohibitionWitness : WitnessId → Prop
  expresslyProhibits : WitnessId → SubjectId → ActId → Prop

def ExpresslyProhibitedFromRequesting (c : RescriptRequestCase) : Prop :=
  ∃ witness, c.prohibitionWitness witness ∧
    c.expresslyProhibits witness c.requester c.requestedRescript

def MayRequestByCanon60 (c : RescriptRequestCase) : Prop :=
  ¬ ExpresslyProhibitedFromRequesting c

theorem no_express_prohibition_allows_request (c : RescriptRequestCase)
    (none : ∀ witness, ¬ c.prohibitionWitness witness) :
    MayRequestByCanon60 c := by
  intro prohibited
  rcases prohibited with ⟨witness, identified, _⟩
  exact none witness identified

theorem express_prohibition_blocks_request (c : RescriptRequestCase)
    (witness : WitnessId) (identified : c.prohibitionWitness witness)
    (prohibits : c.expresslyProhibits witness c.requester c.requestedRescript) :
    ¬ MayRequestByCanon60 c := by
  intro permitted
  exact permitted ⟨witness, identified, prohibits⟩

/-- C.62's two effect times use a typed optional executor. The old
`executorRequired` and communication fields are connected by explicit
coherence equations. -/
structure RescriptTimingCase where
  rescript : SingularAct
  kind : rescript.kind = .rescript
  executor : Option SubjectId
  letterGivenAt : Instant
  delivered : rescript.communicatedAt = some letterGivenAt
  executorFlag : rescript.executorRequired = executor.isSome
  issuedBeforeDelivery : rescript.issuedAt.tick ≤ letterGivenAt.tick
  executionOfRescriptBy : ActId → SubjectId → Instant → Prop
  executionAfterDelivery : ∀ t, rescript.executedAt = some t →
    letterGivenAt.tick ≤ t.tick

def Canon62EffectAt (c : RescriptTimingCase) (t : Instant) : Prop :=
  match c.executor with
  | none => t = c.letterGivenAt
  | some executor => c.rescript.executedAt = some t ∧
      c.executionOfRescriptBy c.rescript.identity executor t

theorem rescript_without_executor_effective_on_delivery
    (c : RescriptTimingCase) (none : c.executor = none) :
    Canon62EffectAt c c.letterGivenAt := by
  simp [Canon62EffectAt, none]

theorem rescript_with_executor_effective_on_execution
    (c : RescriptTimingCase) (executor : SubjectId)
    (hasExecutor : c.executor = some executor) (t : Instant)
    (executed : c.rescript.executedAt = some t)
    (byExecutor : c.executionOfRescriptBy c.rescript.identity executor t) :
    Canon62EffectAt c t := by
  simpa [Canon62EffectAt, hasExecutor] using And.intro executed byExecutor

theorem executor_rescript_without_execution_has_no_canon62_effect
    (c : RescriptTimingCase) (executor : SubjectId)
    (hasExecutor : c.executor = some executor)
    (notExecuted : c.rescript.executedAt = none) (t : Instant) :
    ¬ Canon62EffectAt c t := by
  simp [Canon62EffectAt, hasExecutor, notExecuted]

theorem canon62_timing_agrees_with_existing_trigger
    (c : RescriptTimingCase) (t : Instant) :
    Canon62EffectAt c t → effectTriggered c.rescript t := by
  cases executor : c.executor with
  | none =>
    have flag : c.rescript.executorRequired = false := by
      simpa [executor] using c.executorFlag
    simp [Canon62EffectAt, effectTriggered, executor, flag, c.delivered, eq_comm]
  | some person =>
    have flag : c.rescript.executorRequired = true := by
      simpa [executor] using c.executorFlag
    intro effect
    have observed : c.rescript.executedAt = some t ∧
        c.executionOfRescriptBy c.rescript.identity person t := by
      simpa [Canon62EffectAt, executor] using effect
    simpa [effectTriggered, flag] using observed.1

/-- C.61 speaks about another identified beneficiary. Lack of assent does
not itself prevent requesting; lack of acceptance does not itself prevent
the c.62 effect. Accepted contrary wording remains a separate exception. -/
structure RescriptForOtherCase where
  requestedRescript : ActId
  requester : SubjectId
  beneficiary : SubjectId
  otherPerson : requester ≠ beneficiary
  request : ActId
  requestsFor : ActId → ActId → SubjectId → Prop
  requesterActor : ActId → SubjectId → Prop
  assentAt : SubjectId → Instant → Prop
  acceptanceAt : SubjectId → Instant → Prop
  exceptionEvident : ActId → Prop
  contraryClause : ActId → Prop

def MayRequestForOtherByCanon61 (c : RescriptForOtherCase) : Prop :=
  ¬ c.exceptionEvident c.requestedRescript

def MayTakeEffectForOtherByCanon61 (c : RescriptForOtherCase)
    (timing : RescriptTimingCase) (t : Instant) : Prop :=
  timing.rescript.identity = c.requestedRescript ∧
  timing.rescript.beneficiary = c.beneficiary ∧
  c.requestsFor c.request c.requestedRescript c.beneficiary ∧
  c.requesterActor c.request c.requester ∧
  Canon62EffectAt timing t ∧
  ¬ c.exceptionEvident c.requestedRescript ∧
  ¬ c.contraryClause c.requestedRescript

theorem assent_not_needed_for_request (c : RescriptForOtherCase)
    (t : Instant)
    (noException : ¬ c.exceptionEvident c.requestedRescript)
    (_withoutAssent : ¬ c.assentAt c.beneficiary t) :
    MayRequestForOtherByCanon61 c := noException

theorem acceptance_not_needed_for_effect (c : RescriptForOtherCase)
    (timing : RescriptTimingCase) (t : Instant)
    (sameAct : timing.rescript.identity = c.requestedRescript)
    (samePerson : timing.rescript.beneficiary = c.beneficiary)
    (requested : c.requestsFor c.request c.requestedRescript c.beneficiary)
    (actor : c.requesterActor c.request c.requester)
    (effect : Canon62EffectAt timing t)
    (noException : ¬ c.exceptionEvident c.requestedRescript)
    (noClause : ¬ c.contraryClause c.requestedRescript)
    (_unaccepted : ¬ c.acceptanceAt c.beneficiary t) :
    MayTakeEffectForOtherByCanon61 c timing t :=
  ⟨sameAct, samePerson, requested, actor, effect, noException, noClause⟩

theorem contrary_clause_blocks_canon61_effect_route
    (c : RescriptForOtherCase) (timing : RescriptTimingCase) (t : Instant)
    (clause : c.contraryClause c.requestedRescript) :
    ¬ MayTakeEffectForOtherByCanon61 c timing t := by
  intro h
  exact h.2.2.2.2.2.2 clause

/-- C.71's sole-beneficiary rescript creates no duty to use it on its own;
an obligation from another identified canonical source remains possible. -/
structure BeneficiaryRescriptCase where
  rescript : SingularAct
  onlyForBeneficiary : Prop
  otherCanonicalSource : WitnessId → Prop
  sourceObligesUse : WitnessId → SubjectId → ActId → Prop

def OtherCanonicalDutyToUse (c : BeneficiaryRescriptCase) : Prop :=
  ∃ witness, c.otherCanonicalSource witness ∧
    c.sourceObligesUse witness c.rescript.beneficiary c.rescript.identity

def Canon71NoUseDutyAbsentOtherSource (c : BeneficiaryRescriptCase) : Prop :=
  c.rescript.kind = .rescript ∧ c.onlyForBeneficiary ∧
    ¬ OtherCanonicalDutyToUse c

theorem sole_benefit_without_other_source_has_no_use_duty
    (c : BeneficiaryRescriptCase)
    (rescript : c.rescript.kind = .rescript)
    (soleBenefit : c.onlyForBeneficiary)
    (none : ∀ witness, ¬ c.otherCanonicalSource witness) :
    Canon71NoUseDutyAbsentOtherSource c := by
  refine ⟨rescript, soleBenefit, ?_⟩
  intro duty
  rcases duty with ⟨witness, source, _⟩
  exact none witness source

theorem independent_canonical_duty_is_not_erased_by_canon71
    (c : BeneficiaryRescriptCase) (witness : WitnessId)
    (source : c.otherCanonicalSource witness)
    (obliges : c.sourceObligesUse witness c.rescript.beneficiary
      c.rescript.identity) :
    OtherCanonicalDutyToUse c := ⟨witness, source, obliges⟩

/-- C.73 prevents a merely contrary later law from revoking a rescript.
Only an express revocation in that identified law supplies this route. -/
structure ContraryLawRescriptCase where
  rescript : SingularAct
  isRescript : rescript.kind = .rescript
  contraryLaw : WitnessId
  lawContraryToRescript : WitnessId → ActId → Prop
  lawExpresslyRevokes : WitnessId → ActId → Prop

def RevokedByContraryLawUnderCanon73 (c : ContraryLawRescriptCase) : Prop :=
  c.lawContraryToRescript c.contraryLaw c.rescript.identity ∧
    c.lawExpresslyRevokes c.contraryLaw c.rescript.identity

theorem contrary_law_without_express_clause_does_not_revoke_rescript
    (c : ContraryLawRescriptCase)
    (_contrary : c.lawContraryToRescript c.contraryLaw c.rescript.identity)
    (notExpress : ¬ c.lawExpresslyRevokes c.contraryLaw c.rescript.identity) :
    ¬ RevokedByContraryLawUnderCanon73 c := by
  intro revoked
  exact notExpress revoked.2

theorem express_contrary_law_can_revoke_rescript
    (c : ContraryLawRescriptCase)
    (contrary : c.lawContraryToRescript c.contraryLaw c.rescript.identity)
    (express : c.lawExpresslyRevokes c.contraryLaw c.rescript.identity) :
    RevokedByContraryLawUnderCanon73 c := ⟨contrary, express⟩

/-- C.78 §1 concerns a presumption, not objective perpetuity. A report of
finite duration and an accepted contrary proof are separate. -/
structure ContraryDurationClaim where
  privilege : ActId
  claimedEnd : Instant

structure PrivilegeDurationReport where
  item : EvidenceItem
  content : ContraryDurationClaim

structure PrivilegeDurationFinding where
  content : ContraryDurationClaim
  finder : SubjectId
  foundAt : Instant

structure PrivilegeDurationEvidence where
  reported : PrivilegeDurationReport → Prop
  accepted : PrivilegeDurationFinding → Prop

def ContraryDurationProved (e : PrivilegeDurationEvidence)
    (privilege : ActId) : Prop :=
  ∃ finding, e.accepted finding ∧ finding.content.privilege = privilege

def PresumedPerpetualByCanon78p1 (e : PrivilegeDurationEvidence)
    (privilege : ActId) : Prop :=
  ¬ ContraryDurationProved e privilege

theorem no_accepted_contrary_finding_presumes_perpetuity
    (e : PrivilegeDurationEvidence) (privilege : ActId)
    (none : ∀ finding, ¬ e.accepted finding) :
    PresumedPerpetualByCanon78p1 e privilege := by
  intro contrary
  rcases contrary with ⟨finding, accepted, _⟩
  exact none finding accepted

theorem accepted_contrary_finding_defeats_presumption
    (e : PrivilegeDurationEvidence) (privilege : ActId)
    (finding : PrivilegeDurationFinding) (accepted : e.accepted finding)
    (same : finding.content.privilege = privilege) :
    ¬ PresumedPerpetualByCanon78p1 e privilege := by
  intro presumed
  exact presumed ⟨finding, accepted, same⟩

theorem reports_without_accepted_findings_do_not_defeat_presumption
    (privilege : ActId) (reports : PrivilegeDurationReport → Prop) :
    ∃ e : PrivilegeDurationEvidence,
      e.reported = reports ∧ PresumedPerpetualByCanon78p1 e privilege := by
  let e : PrivilegeDurationEvidence := ⟨reports, fun _ => False⟩
  exact ⟨e, rfl, no_accepted_contrary_finding_presumes_perpetuity e privilege
    (fun _ accepted => accepted)⟩

/-- C.78 §2 extinguishes an identified personal privilege with the death
of the person it follows. The death event is checked in a coherent model. -/
structure PersonalPrivilegeCase where
  facts : CoherentFacts
  grant : ActId
  person : PhysicalPersonId
  grantedAt : Instant
  followsPerson : ActId → PhysicalPersonId → Prop
  deathEvent : EventId
  deathAt : Instant
  deathOf : EventId → PhysicalPersonId → Prop
  deathOccurred : facts.facts.eventOccurred deathEvent deathAt
  grantBeforeDeath : grantedAt.tick ≤ deathAt.tick

inductive ExtinguishedByCanon78p2 (c : PersonalPrivilegeCase) : Prop where
  | death : c.followsPerson c.grant c.person →
      c.deathOf c.deathEvent c.person → ExtinguishedByCanon78p2 c

theorem personal_privilege_ends_at_holder_death (c : PersonalPrivilegeCase)
    (personal : c.followsPerson c.grant c.person)
    (death : c.deathOf c.deathEvent c.person) :
    ExtinguishedByCanon78p2 c :=
  ExtinguishedByCanon78p2.death personal death

theorem nonpersonal_privilege_not_ended_by_this_route
    (c : PersonalPrivilegeCase)
    (notPersonal : ¬ c.followsPerson c.grant c.person) :
    ¬ ExtinguishedByCanon78p2 c := by
  intro ended
  cases ended with
  | death personal _ => exact notPersonal personal

theorem death_of_other_person_does_not_end_this_privilege
    (c : PersonalPrivilegeCase)
    (notHolderDeath : ¬ c.deathOf c.deathEvent c.person) :
    ¬ ExtinguishedByCanon78p2 c := by
  intro ended
  cases ended with
  | death _ holderDeath => exact notHolderDeath holderDeath

/-- C.81's exception names an express pleasure clause or an equivalent
expression. Such a clause removes the c.81 protection; it does not by itself
prove that the privilege has actually expired. -/
inductive PleasureClause where
  | adBeneplacitumNostrum
  | equivalent : WitnessId → PleasureClause

structure PrivilegeIssuerExpiryCase where
  privilege : ActId
  grantor : SubjectId
  facts : CoherentFacts
  authorityExpiryEvent : EventId
  expiredAt : Instant
  authorityEnded : SubjectId → EventId → Prop
  occurred : facts.facts.eventOccurred authorityExpiryEvent expiredAt
  ended : authorityEnded grantor authorityExpiryEvent
  pleasureClause : Option PleasureClause

def ProtectedFromIssuerExpiryByCanon81 (c : PrivilegeIssuerExpiryCase) : Prop :=
  c.pleasureClause = none

theorem ordinary_issuer_expiry_does_not_extinguish_privilege
    (c : PrivilegeIssuerExpiryCase)
    (noClause : c.pleasureClause = none) :
    ProtectedFromIssuerExpiryByCanon81 c := noClause

theorem express_pleasure_clause_removes_canon81_protection
    (c : PrivilegeIssuerExpiryCase) (clause : PleasureClause)
    (express : c.pleasureClause = some clause) :
    ¬ ProtectedFromIssuerExpiryByCanon81 c := by
  intro hProtected
  unfold ProtectedFromIssuerExpiryByCanon81 at hProtected
  rw [express] at hProtected
  cases hProtected

/-- C.69's open presentation period applies only when the rescript does not
specify one. The proposed presentation must follow the act's issue; fraud
or malice defeats this route independently of elapsed time. -/
structure RescriptPresentationCase where
  act : SingularAct
  isRescript : act.kind = .rescript
  executor : SubjectId
  designatedExecutor : ActId → SubjectId → Prop
  designated : designatedExecutor act.identity executor
  specifiedDeadline : Option Instant
  fraud : Prop
  malice : Prop

def MayPresentAtByCanon69 (c : RescriptPresentationCase)
    (t : Instant) : Prop :=
  c.specifiedDeadline = none ∧ c.act.issuedAt.tick ≤ t.tick ∧
  ¬ c.fraud ∧ ¬ c.malice

theorem open_rescript_presentation_has_no_elapsed_time_limit
    (c : RescriptPresentationCase)
    (openTime : c.specifiedDeadline = none)
    (honest : ¬ c.fraud) (withoutMalice : ¬ c.malice)
    (t : Instant) (afterIssue : c.act.issuedAt.tick ≤ t.tick) :
    MayPresentAtByCanon69 c t :=
  ⟨openTime, afterIssue, honest, withoutMalice⟩

theorem fraud_blocks_open_presentation (c : RescriptPresentationCase)
    (fraud : c.fraud) (t : Instant) :
    ¬ MayPresentAtByCanon69 c t := by
  intro permitted
  exact permitted.2.2.1 fraud

theorem later_presentation_remains_permitted (c : RescriptPresentationCase)
    (t : Instant) (elapsed : Nat) (permitted : MayPresentAtByCanon69 c t) :
    MayPresentAtByCanon69 c ⟨t.tick + elapsed⟩ := by
  refine ⟨permitted.1, ?_, permitted.2.2.1, permitted.2.2.2⟩
  exact Nat.le_trans permitted.2.1 (Nat.le_add_right _ _)

/-- C.70 entrusts the choice to an identified executor. The decision must
be reached in prudent judgment and conscience; the canon fixes neither
outcome. -/
inductive FavorDecision where | grant | deny deriving DecidableEq, Repr

structure EntrustedFavorCase where
  act : SingularAct
  isRescript : act.kind = .rescript
  executor : SubjectId
  entrusted : ActId → SubjectId → Prop
  entrustedHere : entrusted act.identity executor
  assessment : ActId
  assessmentBy : ActId → SubjectId → Prop
  assessmentOf : ActId → ActId → Prop
  prudentInConscience : ActId → Prop
  decision : FavorDecision
  decisionOf : ActId → ActId → FavorDecision → Prop
  actualDecision : decisionOf assessment act.identity decision

def AuthorizedDecisionByCanon70 (c : EntrustedFavorCase) : Prop :=
  c.assessmentBy c.assessment c.executor ∧
  c.assessmentOf c.assessment c.act.identity ∧
  c.prudentInConscience c.assessment ∧
  c.decisionOf c.assessment c.act.identity c.decision

theorem prudent_executor_can_grant_or_deny (c : EntrustedFavorCase)
    (byExecutor : c.assessmentBy c.assessment c.executor)
    (aboutRescript : c.assessmentOf c.assessment c.act.identity)
    (prudent : c.prudentInConscience c.assessment) :
    AuthorizedDecisionByCanon70 c :=
  ⟨byExecutor, aboutRescript, prudent, c.actualDecision⟩

theorem other_executors_assessment_does_not_authorize_decision
    (c : EntrustedFavorCase)
    (notExecutor : ¬ c.assessmentBy c.assessment c.executor) :
    ¬ AuthorizedDecisionByCanon70 c := by
  intro authorized
  exact notExecutor authorized.1

end CanonLaw.Stage4.AdministrativeActs
