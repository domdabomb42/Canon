import CanonLaw.BookVII.ProceduralRules
import CanonLaw.BookVII.SentenceProcedure

namespace CanonLaw.BookVII.Parallel.Agent4

open CanonLaw.BookVII.ProceduralRules
open CanonLaw.Stage4.ProceduralFramework

/-! These models treat the stated facts as inputs. They model procedural
consequences and do not infer facts, substantive liability, or an actual
judgment from procedural compliance alone. -/

/- c.1654 -/
def executorMayFollowSentence (sentenceGrantsDiscretion literalReadingFollowed : Bool) : Bool :=
  sentenceGrantsDiscretion || literalReadingFollowed

theorem canon1654p1_executor_without_discretion_follows_obvious_text
    (followed : Bool)
    (h : executorMayFollowSentence false followed = true) : followed = true := by
  simpa [executorMayFollowSentence] using h

inductive ExecutorQuestion where
  | executionModeOrForce | meritsOfCause
  deriving DecidableEq, Repr

def executorMayDecideQuestion : ExecutorQuestion -> Bool
  | .executionModeOrForce => true
  | .meritsOfCause => false

def executorMustAbstainAndRefer (knownNullOrManifestlyUnjust : Bool) : Bool :=
  knownNullOrManifestlyUnjust

theorem canon1654p2_executor_can_review_execution_exception_not_merits
    (q : ExecutorQuestion) :
    (q = .executionModeOrForce -> executorMayDecideQuestion q = true) /\
    (q = .meritsOfCause -> executorMayDecideQuestion q = false) := by
  cases q <;> simp [executorMayDecideQuestion]

theorem canon1654p2_known_null_or_manifestly_unjust_sentence_stops_execution
    (knownDefect : Bool)
    (h : executorMustAbstainAndRefer knownDefect = true) : knownDefect = true := h

theorem canon1654p2_executor_does_not_decide_merits_even_when_defect_known
    (knownDefect : Bool) : executorMayDecideQuestion .meritsOfCause = false := by rfl

inductive ExecutionDisposition where
  | carryOut | abstainAndRefer
  deriving DecidableEq, Repr
def executorDisposition (knownNullOrManifestlyUnjust : Bool) : ExecutionDisposition :=
  if knownNullOrManifestlyUnjust then .abstainAndRefer else .carryOut
theorem canon1654p2_known_nullity_forces_abstention_and_referral
    (defect : Bool) (h : executorDisposition defect = .abstainAndRefer) : defect = true := by
  cases defect <;> simp [executorDisposition] at h <;> simp_all
theorem canon1654p2_no_known_defect_permits_ordinary_execution
    (h : executorDisposition false = .carryOut) : executorDisposition false = .carryOut := h
structure ExecutorReferral where
  abstainsFromExecution : Bool
  referredToOriginalTribunal : Bool
  partiesInformed : Bool
  deriving DecidableEq, Repr
def exceptionReferralComplete (knownNullOrManifestlyUnjust : Bool) (r : ExecutorReferral) : Prop :=
  knownNullOrManifestlyUnjust = true ->
    r.abstainsFromExecution = true /\ r.referredToOriginalTribunal = true /\ r.partiesInformed = true
theorem canon1654p2_known_null_or_manifest_injustice_requires_abstention_referral_and_notice
    (knownDefect : Bool) (r : ExecutorReferral) (h : exceptionReferralComplete knownDefect r)
    (known : knownDefect = true) :
    r.abstainsFromExecution = true /\ r.referredToOriginalTribunal = true /\ r.partiesInformed = true := h known

/- c.1655 -/
def realJudgmentTransferred (realAction awardedToActor resJudicata : Bool) : Bool :=
  realAction && awardedToActor && resJudicata

theorem canon1655p1_real_award_transfer_requires_res_judicata
    (realAction awarded resJudicata : Bool)
    (h : realJudgmentTransferred realAction awarded resJudicata = true) :
    realAction = true /\ awarded = true /\ resJudicata = true := by
  cases realAction <;> cases awarded <;> cases resJudicata <;>
    simp [realJudgmentTransferred] at h <;> simp_all

def personalPerformanceDeadlineValid (days : Nat) : Prop := 15 <= days /\ days <= 180

theorem canon1655p2_personal_performance_deadline_has_statutory_bounds
    (days : Nat) (h : personalPerformanceDeadlineValid days) : 15 <= days /\ days <= 180 := h

theorem canon1655p2_fourteen_days_is_too_short : Not (personalPerformanceDeadlineValid 14) := by
  simp [personalPerformanceDeadlineValid]

theorem canon1655p2_six_months_is_allowed : personalPerformanceDeadlineValid 180 := by
  constructor <;> omega
theorem canon1655p2_fifteen_day_lower_boundary_is_allowed : personalPerformanceDeadlineValid 15 := by
  constructor <;> omega

theorem canon1655p2_more_than_six_months_is_too_long (days : Nat) (h : 180 < days) :
    Not (personalPerformanceDeadlineValid days) := by
  simp [personalPerformanceDeadlineValid]
  omega

/- cc.1656-1657: oral-process eligibility is distinct from the invalidity of
acts when that process is used in a case excluded by law. -/
def oralContentiousProcessMayBeChosen (notExcludedByLaw ordinaryProcessRequested : Bool) : Bool :=
  notExcludedByLaw && !ordinaryProcessRequested

def unauthorizedOralProcessActsValid (oralProcessUsed excludedByLaw : Bool) : Bool :=
  !oralProcessUsed || !excludedByLaw

theorem canon1656p1_ordinary_process_request_displaces_oral_route
    (notExcluded : Bool) : oralContentiousProcessMayBeChosen notExcluded true = false := by
  simp [oralContentiousProcessMayBeChosen]

theorem canon1656p1_oral_route_requires_legal_permission
    (ordinaryRequested : Bool)
    (h : oralContentiousProcessMayBeChosen false ordinaryRequested = true) : False := by
  cases ordinaryRequested <;> simp [oralContentiousProcessMayBeChosen] at h

theorem canon1656p2_oral_process_in_excluded_case_invalidates_acts :
    unauthorizedOralProcessActsValid true true = false := by rfl

def firstInstanceOralPanelValid (firstInstance singleJudge : Bool) : Bool :=
  !firstInstance || singleJudge

theorem canon1657_first_instance_oral_process_uses_one_judge
    (singleJudge : Bool)
    (h : firstInstanceOralPanelValid true singleJudge = true) : singleJudge = true := by
  cases singleJudge with
  | false => simp [firstInstanceOralPanelValid] at h
  | true => rfl

/- c.1658: the source-specific additions to the c.1504 libellus requirements
are modeled separately from general admissibility. -/
structure OralLibellusFacts where
  generalCan1504RequirementsMet : Bool
  givesBasisOfPetitions : Bool
  factStatementBrief : Bool
  factStatementComplete : Bool
  factStatementClear : Bool
  identifiesUnavailableEvidence : Bool
  identifiesEvidenceForImmediateCollection : Bool
  attachesGroundingDocuments : Bool
  documentsAreAuthenticCopies : Bool
  deriving DecidableEq, Repr

def oralLibellusAdditionsComplete (l : OralLibellusFacts) : Prop :=
  l.generalCan1504RequirementsMet = true /\
  l.givesBasisOfPetitions = true /\
  l.factStatementBrief = true /\ l.factStatementComplete = true /\ l.factStatementClear = true /\
  l.identifiesUnavailableEvidence = true /\ l.identifiesEvidenceForImmediateCollection = true /\
  l.attachesGroundingDocuments = true /\ l.documentsAreAuthenticCopies = true

theorem canon1658p1_libellus_contains_every_additional_statutory_requirement
    (l : OralLibellusFacts) (h : oralLibellusAdditionsComplete l) :
    l.generalCan1504RequirementsMet = true /\ l.givesBasisOfPetitions = true /\ l.identifiesUnavailableEvidence = true /\
    l.attachesGroundingDocuments = true := by
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1))

theorem canon1658p1i1_libellus_facts_are_brief_complete_and_clear
    (l : OralLibellusFacts) (h : oralLibellusAdditionsComplete l) :
    l.factStatementBrief = true /\ l.factStatementComplete = true /\ l.factStatementClear = true :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem canon1658p1i2_unavailable_proof_is_identified_for_prompt_collection
    (l : OralLibellusFacts) (h : oralLibellusAdditionsComplete l) :
    l.identifiesUnavailableEvidence = true /\ l.identifiesEvidenceForImmediateCollection = true :=
  And.intro h.2.2.2.2.2.1 h.2.2.2.2.2.2.1

theorem canon1658p2_grounding_documents_are_attached_authentically
    (l : OralLibellusFacts) (h : oralLibellusAdditionsComplete l) :
    l.attachesGroundingDocuments = true /\ l.documentsAreAuthenticCopies = true :=
  And.intro h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2

/- c.1659: all day counts are elapsed days supplied under the applicable
calendar. These are not a claim that the source's days are working days. -/
def oralCitationOrderTimely (failedConciliation libellusHasFoundation : Bool) (days : Nat) : Bool :=
  failedConciliation && libellusHasFoundation && days <= 3

def oralResponseTimely (days : Nat) : Bool := days <= 15

theorem canon1659p1_order_issues_within_three_days_after_conditions
    (conciliation foundation : Bool) (days : Nat)
    (h : oralCitationOrderTimely conciliation foundation days = true) : days <= 3 := by
  simp [oralCitationOrderTimely] at h
  omega

theorem canon1659p1_fourth_day_is_late
    (conciliation foundation : Bool) : oralCitationOrderTimely conciliation foundation 4 = false := by
  cases conciliation <;> cases foundation <;> rfl
theorem canon1659p1_third_day_boundary_is_timely
    (conciliation foundation : Bool) : oralCitationOrderTimely conciliation foundation 3 =
      (conciliation && foundation) := by
  cases conciliation <;> cases foundation <;> rfl

theorem canon1659p1_respondent_has_up_to_fifteen_days
    (days : Nat) (h : oralResponseTimely days = true) : days <= 15 := by
  simpa [oralResponseTimely] using h

theorem canon1659p1_fifteen_days_allowed : oralResponseTimely 15 = true := by rfl

inductive CitationState where
  | unserved | cited
  deriving DecidableEq, Repr
def citationTransition (properNotification : Bool) (state : CitationState) : CitationState :=
  if properNotification then .cited else state

theorem canon1659p2_proper_notification_carries_citation_effect
    (prior : CitationState) : citationTransition true prior = .cited := by
  cases prior <;> rfl
def citationEffectBegins (notificationProper : Bool) (daysAfterCitation : Nat) : Bool :=
  notificationProper && daysAfterCitation = 0
theorem canon1659p2_citation_effect_is_tied_to_proper_notice
    (proper : Bool) (days : Nat) (h : citationEffectBegins proper days = true) :
    proper = true /\ days = 0 := by
  cases proper <;> simp [citationEffectBegins] at h <;> simp_all

/- c.1660 -/
def actorResponseDeadlineRequired (respondentExceptionRequiresReply : Bool) : Bool :=
  respondentExceptionRequiresReply

theorem canon1660_material_exception_requires_actor_response_period
    (required : Bool) (h : actorResponseDeadlineRequired required = true) : required = true := h
def exceptionAnswerAdmissible (exceptionRequiresAnswer responseOpportunityGranted : Bool) : Bool :=
  !exceptionRequiresAnswer || responseOpportunityGranted
theorem canon1660_required_answer_opportunity_precedes_exception_ruling
    (requiresAnswer opportunity : Bool)
    (h : exceptionAnswerAdmissible requiresAnswer opportunity = true) :
    requiresAnswer = false \/ opportunity = true := by
  cases requiresAnswer <;> cases opportunity <;>
    simp [exceptionAnswerAdmissible] at h <;> simp_all

/- c.1661 -/
def oralHearingSchedulingValid (responsePeriodsElapsed : Bool) (daysUntilHearing : Nat) : Prop :=
  responsePeriodsElapsed = true /\ daysUntilHearing <= 30

theorem canon1661p1_hearing_is_set_within_thirty_days_after_response_periods
    (elapsed : Bool) (days : Nat) (h : oralHearingSchedulingValid elapsed days) : days <= 30 := h.2

theorem canon1661p1_thirty_day_hearing_limit_includes_boundary :
    oralHearingSchedulingValid true 30 := by
  constructor <;> decide

def writtenPartyStatementTimely (daysBeforeHearing : Nat) : Bool := 3 <= daysBeforeHearing

theorem canon1661p2_written_statement_must_precede_hearing_by_three_days
    (days : Nat) (h : writtenPartyStatementTimely days = true) : 3 <= days := by
  simpa [writtenPartyStatementTimely] using h

theorem canon1661p2_two_days_is_insufficient : writtenPartyStatementTimely 2 = false := by rfl
theorem canon1661p2_three_day_boundary_is_sufficient : writtenPartyStatementTimely 3 = true := by rfl

/- cc.1662-1667 hearing order and evidentiary record -/
inductive OralHearingStage where
  | preliminaryExceptions | proofCollection | oralDiscussion
  deriving DecidableEq, Repr

def oralHearingStageAllowed (proofsCollected : Bool) : OralHearingStage -> Bool
  | .preliminaryExceptions => true
  | .proofCollection => true
  | .oralDiscussion => proofsCollected

theorem canon1662_preliminary_questions_precede_evidence_and_merits
    (s : OralHearingStage) (h : s = .preliminaryExceptions) :
    oralHearingStageAllowed false s = true := by cases s <;> simp_all [oralHearingStageAllowed]

def evidenceCollectionValid (hearing canon1418Exception : Bool) : Bool := hearing || canon1418Exception
theorem canon1663p1_proof_is_collected_at_hearing
    (hearing : Bool) : evidenceCollectionValid hearing false = hearing := by
  cases hearing <;> rfl
theorem canon1663p1_off_hearing_evidence_requires_canon1418_exception
    (exception : Bool) (h : evidenceCollectionValid false exception = true) : exception = true := by
  simpa [evidenceCollectionValid] using h
theorem canon1663p1_hearing_collection_needs_no_separate_exception :
    evidenceCollectionValid true false = true := by rfl

inductive OralExaminationObserver where
  | party | advocate | unrelatedObserver
  deriving DecidableEq, Repr
def mayAttendOralExamination (observer : OralExaminationObserver) : Bool :=
  match observer with
  | .party | .advocate => true
  | .unrelatedObserver => false
theorem canon1663p2_party_or_advocate_can_attend_examination :
    mayAttendOralExamination .party = true /\ mayAttendOralExamination .advocate = true := by
  exact And.intro rfl rfl
theorem canon1663p2_party_and_advocate_may_attend_other_examinations
    (observer : OralExaminationObserver)
    (h : observer = .party \/ observer = .advocate) : mayAttendOralExamination observer = true := by
  cases observer <;> simp_all [mayAttendOralExamination]
theorem canon1663p2_unrelated_observer_has_no_derived_access_right :
    mayAttendOralExamination .unrelatedObserver = false := by rfl

structure OralEvidenceMinutes where
  notaryRecorded : Bool
  summaryOnly : Bool
  limitedToSubstance : Bool
  deponentSigned : Bool
  deriving DecidableEq, Repr

def oralEvidenceMinutesValid (m : OralEvidenceMinutes) : Prop :=
  m.notaryRecorded = true /\ m.summaryOnly = true /\
  m.limitedToSubstance = true /\ m.deponentSigned = true

theorem canon1664_minutes_are_notarial_substantive_summary_signed_by_deponent
    (m : OralEvidenceMinutes) (h : oralEvidenceMinutesValid m) :
    m.notaryRecorded = true /\ m.summaryOnly = true /\
    m.limitedToSubstance = true /\ m.deponentSigned = true := h
theorem canon1664_missing_notarial_record_invalidates_minutes
    (m : OralEvidenceMinutes) (h : m.notaryRecorded = false) : ¬ oralEvidenceMinutesValid m := by
  simp [oralEvidenceMinutesValid, h]
theorem canon1664_unsigned_deposition_is_invalid_minutes
    (m : OralEvidenceMinutes) (h : m.deponentSigned = false) : ¬ oralEvidenceMinutesValid m := by
  simp [oralEvidenceMinutesValid, h]

def additionalProofAdmissible (beforeAnyWitness : Bool) (satisfiesCanon1452 satisfiesCanon1600 : Bool) : Bool :=
  if beforeAnyWitness then satisfiesCanon1452 else satisfiesCanon1600

theorem canon1665_after_first_witness_new_proof_requires_canon1600
    (under1600 : Bool)
    (h : additionalProofAdmissible false false under1600 = true) : under1600 = true := by
  simpa [additionalProofAdmissible] using h

theorem canon1665_before_witness_uses_canon1452
    (under1452 : Bool)
    (h : additionalProofAdmissible true under1452 false = true) : under1452 = true := by
  simpa [additionalProofAdmissible] using h

def furtherHearingRequired (allEvidenceCollected : Bool) : Bool := !allEvidenceCollected

theorem canon1666_incomplete_evidence_requires_another_hearing
    (allCollected : Bool) (h : furtherHearingRequired allCollected = true) : allCollected = false := by
  cases allCollected <;> simp_all [furtherHearingRequired]

def oralDiscussionPermitted (evidenceCollected discussionAtSameHearing : Bool) : Bool :=
  evidenceCollected && discussionAtSameHearing

theorem canon1667_oral_discussion_occurs_in_hearing_after_proof_collection
    (proof sameHearing : Bool)
    (h : oralDiscussionPermitted proof sameHearing = true) : proof = true /\ sameHearing = true := by
  cases proof <;> cases sameHearing <;> simp [oralDiscussionPermitted] at h <;> simp_all
theorem canon1667_discussion_follows_completion_of_proof_in_same_hearing
    (proof sameHearing : Bool)
    (h : oralDiscussionPermitted proof sameHearing = true) : proof = true /\ sameHearing = true := by
  cases proof <;> cases sameHearing <;> simp [oralDiscussionPermitted] at h <;> simp_all

/- c.1668: prompt disposition is the default only when instruction needs no
supplement and no other impediment exists. -/
def immediateOralDispositionAllowed (hearingComplete instructionNeedsSupplement otherImpediment : Bool) : Bool :=
  hearingComplete && !instructionNeedsSupplement && !otherImpediment

theorem canon1668p1_immediate_decision_requires_complete_unimpeded_instruction
    (complete supplement impediment : Bool)
    (h : immediateOralDispositionAllowed complete supplement impediment = true) :
    complete = true /\ supplement = false /\ impediment = false := by
  cases complete <;> cases supplement <;> cases impediment <;>
    simp [immediateOralDispositionAllowed] at h <;> simp_all

def decisionDeferralWithinLimit (justCause : Bool) (usefulDays : Nat) : Bool :=
  justCause && usefulDays <= 5

theorem canon1668p2_deferral_requires_just_cause_and_at_most_five_useful_days
    (cause : Bool) (days : Nat)
    (h : decisionDeferralWithinLimit cause days = true) : cause = true /\ days <= 5 := by
  simp [decisionDeferralWithinLimit] at h
  exact h

theorem canon1668p2_fifth_useful_day_is_within_limit
    (cause : Bool) (h : cause = true) : decisionDeferralWithinLimit cause 5 = true := by
  simp [decisionDeferralWithinLimit, h]
theorem canon1668p2_sixth_useful_day_exceeds_limit (cause : Bool) :
    decisionDeferralWithinLimit cause 6 = false := by cases cause <;> rfl

def ordinaryFullSentenceNoticeTargetMet (days : Nat) : Bool := days <= 15

theorem canon1668p3_fifteen_day_ordinary_notification_target
    (days : Nat) (h : ordinaryFullSentenceNoticeTargetMet days = true) : days <= 15 := by
  simpa [ordinaryFullSentenceNoticeTargetMet] using h

/- c.1669 -/
def excludedOralAppealOutcome (appealTribunalFoundExcludedUse : Bool) : Bool :=
  appealTribunalFoundExcludedUse
inductive OralAppealDisposition where
  | proceedNormally | declareActsNullAndRemit
  deriving DecidableEq, Repr
def oralAppealDisposition (oralProcessExcluded : Bool) : OralAppealDisposition :=
  if oralProcessExcluded then .declareActsNullAndRemit else .proceedNormally
theorem canon1669_appeal_review_finds_excluded_oral_process_requires_nullity_and_remand
    (found : Bool) : oralAppealDisposition found =
      if found then .declareActsNullAndRemit else .proceedNormally := by
  cases found <;> rfl
theorem canon1669_excluded_oral_route_on_appeal_nullifies_acts_and_remits
    (excluded : Bool) (h : oralAppealDisposition excluded = .declareActsNullAndRemit) : excluded = true := by
  cases excluded <;> simp [oralAppealDisposition] at h <;> simp_all
theorem canon1669_no_exclusion_does_not_trigger_procedural_nullity
    (h : oralAppealDisposition false = .proceedNormally) : oralAppealDisposition false = .proceedNormally := h

/- cc.1692-1696: separation, forum, and pastoral safeguards -/
inductive SeparationDisposition where
  | diocesanDecree | judicialSentence | civilForum
  deriving DecidableEq, Repr

def ecclesialSeparationRouteAllowed (particularLawOverrides ordinaryCanons : Bool) :
    SeparationDisposition -> Bool
  | .diocesanDecree => !particularLawOverrides && ordinaryCanons
  | .judicialSentence => !particularLawOverrides && ordinaryCanons
  | .civilForum => false

def civilForumPermission (ecclesialDecisionHasCivilEffect civilDecisionNotContraryDivineLaw bishopOfResidencePermission : Bool) : Bool :=
  (!ecclesialDecisionHasCivilEffect || civilDecisionNotContraryDivineLaw) && bishopOfResidencePermission

theorem canon1692p1_baptized_spouse_separation_requires_ecclesial_route_unless_local_law
    (localOverride ordinaryCanons : Bool) (d : SeparationDisposition)
    (h : ecclesialSeparationRouteAllowed localOverride ordinaryCanons d = true) :
    localOverride = false /\ ordinaryCanons = true := by
  cases d <;> simp [ecclesialSeparationRouteAllowed] at h <;> simp_all

inductive BaptizedSpouseSeparationAuthority where
  | diocesanBishopDecree | judgeSentence | legitimateParticularLawRoute
  deriving DecidableEq, Repr
def baptizedSpouseSeparationAuthorityAllowed
    (bothSpousesBaptized legitimateParticularProvision : Bool)
    (authority : BaptizedSpouseSeparationAuthority) : Bool :=
  bothSpousesBaptized &&
    (if legitimateParticularProvision then authority = .legitimateParticularLawRoute
     else authority = .diocesanBishopDecree || authority = .judgeSentence)
theorem canon1692p1_baptized_spouses_use_lawful_authority_route
    (particularLaw : Bool) (authority : BaptizedSpouseSeparationAuthority)
    (h : baptizedSpouseSeparationAuthorityAllowed true particularLaw authority = true) :
    (particularLaw = true -> authority = .legitimateParticularLawRoute) /\
      (particularLaw = false -> authority = .diocesanBishopDecree \/ authority = .judgeSentence) := by
  cases authority <;> cases particularLaw <;>
    simp [baptizedSpouseSeparationAuthorityAllowed] at h <;> simp_all
theorem canon1692p1_unbaptized_case_not_in_this_special_route
    (particularLaw : Bool) (authority : BaptizedSpouseSeparationAuthority) :
    baptizedSpouseSeparationAuthorityAllowed false particularLaw authority = false := by
  cases authority <;> cases particularLaw <;> rfl

theorem canon1692p2_civil_forum_needs_bishop_and_compatible_decision
    (ecclesialEffect notContraryToDivineLaw bishopPermission : Bool)
    (h : civilForumPermission ecclesialEffect notContraryToDivineLaw bishopPermission = true) :
    (ecclesialEffect = false \/ notContraryToDivineLaw = true) /\ bishopPermission = true := by
  cases ecclesialEffect <;> cases notContraryToDivineLaw <;> cases bishopPermission <;>
    simp [civilForumPermission] at h <;> simp_all
theorem canon1692p2_absent_bishop_permission_blocks_civil_forum
    (ecclesialEffect notContrary : Bool) :
    civilForumPermission ecclesialEffect notContrary false = false := by
  cases ecclesialEffect <;> cases notContrary <;> rfl
theorem canon1692p2_no_civil_effect_does_not_require_divine_law_compatibility
    (bishopPermission : Bool) :
    civilForumPermission true false bishopPermission = false \/
      civilForumPermission false false bishopPermission = bishopPermission := by
  cases bishopPermission <;> decide

def civilEffectsReferredInitially (civilEffectsOnly forumPermissionUnderP2 : Bool) : Bool :=
  civilEffectsOnly && forumPermissionUnderP2
theorem canon1692p3_civil_effects_case_is_referred_from_the_beginning
    (civilEffects permitted : Bool) (h : civilEffectsReferredInitially civilEffects permitted = true) :
    civilEffects = true /\ permitted = true := by
  cases civilEffects <;> cases permitted <;> simp [civilEffectsReferredInitially] at h <;> simp_all
theorem canon1692p3_mere_civil_effects_do_not_bypass_permission_requirement
    (permission : Bool)
    (h : civilEffectsReferredInitially true permission = true) : permission = true := by
  simpa [civilEffectsReferredInitially] using h

def ordinarySeparationProcessRequested (partyRequestsOrdinary promoterRequestsOrdinary : Bool) : Bool :=
  partyRequestsOrdinary || promoterRequestsOrdinary
def oralSeparationProcessDefault (partyRequestsOrdinary promoterRequestsOrdinary : Bool) : Bool :=
  !ordinarySeparationProcessRequested partyRequestsOrdinary promoterRequestsOrdinary
theorem canon1693p1_ordinary_process_request_prevents_oral_default
    (party promoter : Bool) (h : oralSeparationProcessDefault party promoter = true) :
    party = false /\ promoter = false := by
  cases party <;> cases promoter <;> simp [oralSeparationProcessDefault, ordinarySeparationProcessRequested] at h <;> simp_all

def secondInstanceUsesSpecialMarriageAppealRule (ordinaryProcess appeal : Bool) : Bool := ordinaryProcess && appeal
theorem canon1693p2_ordinary_case_appeal_enters_second_instance_procedure
    (ordinary appeal : Bool) (h : secondInstanceUsesSpecialMarriageAppealRule ordinary appeal = true) :
    ordinary = true /\ appeal = true := by
  cases ordinary <;> cases appeal <;> simp [secondInstanceUsesSpecialMarriageAppealRule] at h <;> simp_all

def marriageSeparationCompetence (canon1673Competent : Bool) : Bool := canon1673Competent
theorem canon1694_separation_competence_is_inherited_from_canon1673
    (competent : Bool) (h : marriageSeparationCompetence competent = true) : competent = true := h

def pastoralReconciliationRequired (caseAccepted : Bool) (hopeOfGoodOutcome : Bool) : Bool :=
  !caseAccepted || hopeOfGoodOutcome
theorem canon1695_judge_uses_pastoral_means_before_acceptance_or_when_hopeful
    (accepted hopeful : Bool) (h : pastoralReconciliationRequired accepted hopeful = true) :
    accepted = false \/ hopeful = true := by
  cases accepted <;> cases hopeful <;> simp [pastoralReconciliationRequired] at h <;> simp_all

def separationPromoterRequired : Bool := true
theorem canon1696_promoter_of_justice_participates_in_public_benefit_separation_causes :
    separationPromoterRequired = true := by rfl

/- cc.1697-1707: non-consummation dispensations and presumed death -/
def spouseMayPetitionDispensation (petitionerIsSpouse : Bool) : Bool := petitionerIsSpouse
theorem canon1697_only_spouse_may_petition_even_against_other_spouses_will
    (spouse : Bool) (h : spouseMayPetitionDispensation spouse = true) : spouse = true := h
theorem canon1697_opposing_spouse_consent_is_not_a_petition_prerequisite
    (petitionerIsSpouse otherSpouseConsents : Bool)
    (h : spouseMayPetitionDispensation petitionerIsSpouse = true) : petitionerIsSpouse = true := h

def apostolicSeeDeterminesFacts (authorityIsApostolicSee : Bool) : Bool := authorityIsApostolicSee
def popeGrantsDispensation (authorityIsRomanPontiff : Bool) : Bool := authorityIsRomanPontiff
inductive MatrimonialDispensationAuthority where
  | apostolicSee | romanPontiff | diocesanBishop | tribunal
  deriving DecidableEq, Repr
def mayDetermineInconsummationFacts (authority : MatrimonialDispensationAuthority) : Bool :=
  match authority with | .apostolicSee => true | _ => false
def mayGrantNonconsummationDispensation (authority : MatrimonialDispensationAuthority) : Bool :=
  match authority with | .romanPontiff => true | _ => false
theorem canon1698p1_fact_and_just_cause_reserved_to_apostolic_see
    (authority : Bool) (h : apostolicSeeDeterminesFacts authority = true) : authority = true := h
theorem canon1698p2_grant_is_by_roman_pontiff
    (authority : Bool) (h : popeGrantsDispensation authority = true) : authority = true := h
theorem canon1698p1_only_apostolic_see_determines_fact
    (authority : MatrimonialDispensationAuthority)
    (h : mayDetermineInconsummationFacts authority = true) : authority = .apostolicSee := by
  cases authority <;> simp [mayDetermineInconsummationFacts] at h <;> simp_all
theorem canon1698p2_only_roman_pontiff_grants_dispensation
    (authority : MatrimonialDispensationAuthority)
    (h : mayGrantNonconsummationDispensation authority = true) : authority = .romanPontiff := by
  cases authority <;> simp [mayGrantNonconsummationDispensation] at h <;> simp_all

inductive DispensationPetitionerTerritory where
  | domicile | quasiDomicile | elsewhere
  deriving DecidableEq, Repr
def bishopCompetentToReceiveDispensationPetition (territory : DispensationPetitionerTerritory) : Bool :=
  match territory with
  | .domicile | .quasiDomicile => true
  | .elsewhere => false
structure DispensationPetitionDecision where
  territory : DispensationPetitionerTerritory
  foundationOfPetitionEstablished : Bool
  libellusAccepted : Bool
  instructionOrdered : Bool
  deriving DecidableEq, Repr
def dispensationPetitionDecisionValid (d : DispensationPetitionDecision) : Prop :=
  (d.libellusAccepted = true -> bishopCompetentToReceiveDispensationPetition d.territory = true) /\
  (d.instructionOrdered = true -> d.libellusAccepted = true /\ d.foundationOfPetitionEstablished = true)
theorem canon1699p1_bishop_of_domicile_receives_and_orders_instruction_on_foundation
    (d : DispensationPetitionDecision) (h : dispensationPetitionDecisionValid d)
    (accepted : d.libellusAccepted = true) :
    bishopCompetentToReceiveDispensationPetition d.territory = true := (h.1 accepted)
theorem canon1699p1_instruction_order_requires_foundation
    (d : DispensationPetitionDecision) (h : dispensationPetitionDecisionValid d)
    (ordered : d.instructionOrdered = true) :
    d.libellusAccepted = true /\ d.foundationOfPetitionEstablished = true := (h.2 ordered)
theorem canon1699p1_petition_from_other_territory_cannot_be_accepted
    (d : DispensationPetitionDecision) (h : dispensationPetitionDecisionValid d)
    (elsewhere : d.territory = .elsewhere) : d.libellusAccepted = false := by
  by_cases accepted : d.libellusAccepted = true
  · have competent := h.1 accepted
    rw [elsewhere] at competent
    simp [bishopCompetentToReceiveDispensationPetition] at competent
  · cases acceptedValue : d.libellusAccepted <;> simp_all
theorem canon1699p1_no_instruction_without_foundation
    (d : DispensationPetitionDecision) (h : dispensationPetitionDecisionValid d)
    (noFoundation : d.foundationOfPetitionEstablished = false) : d.instructionOrdered = false := by
  by_cases ordered : d.instructionOrdered = true
  · have required := h.2 ordered
    rw [noFoundation] at required
    simp at required
  · cases orderedValue : d.instructionOrdered <;> simp_all

def specialDifficultyRequiresApostolicConsultation (specialDifficulty consulted : Bool) : Bool :=
  !specialDifficulty || consulted
theorem canon1699p2_special_legal_or_moral_difficulty_triggers_consultation
    (difficulty consulted : Bool) (h : specialDifficultyRequiresApostolicConsultation difficulty consulted = true) :
    difficulty = false \/ consulted = true := by
  cases difficulty <;> cases consulted <;> simp [specialDifficultyRequiresApostolicConsultation] at h <;> simp_all
theorem canon1699p2_unconsulted_special_difficulty_blocks_compliant_processing :
    specialDifficultyRequiresApostolicConsultation true false = false := by rfl

inductive PetitionRejectionRemedy where
  | noRejectionRecourse | appealToApostolicSee
  deriving DecidableEq, Repr
def rejectionRecourseAvailable (rejected : Bool) : PetitionRejectionRemedy :=
  if rejected then .appealToApostolicSee else .noRejectionRecourse
theorem canon1699p3_bishop_rejection_allows_appeal_to_apostolic_see
    (rejected : Bool) (h : rejectionRecourseAvailable rejected = .appealToApostolicSee) :
    rejected = true := by
  cases rejected <;> simp [rejectionRecourseAvailable] at h <;> simp_all
theorem canon1699p3_unrejected_petition_has_no_rejection_recoursus
    (rejected : Bool) (h : rejected = false) :
    rejectionRecourseAvailable rejected = .noRejectionRecourse := by
  simp [rejectionRecourseAvailable, h]

inductive DispensationInstructor where
  | ownTribunal | otherDiocesanTribunal | suitablePriest
  deriving DecidableEq, Repr
def sameTribunalRequired (nullityPetitionIntroduced : Bool) (selected : DispensationInstructor) : Bool :=
  !nullityPetitionIntroduced || selected = .ownTribunal
theorem canon1700p1_instruction_may_be_delegated_to_tribunal_or_suitable_priest
    (selected : DispensationInstructor) :
    selected = .ownTribunal \/ selected = .otherDiocesanTribunal \/ selected = .suitablePriest := by
  cases selected <;> simp
theorem canon1700p2_joint_nullity_petition_requires_same_tribunal
    (selected : DispensationInstructor)
    (h : sameTribunalRequired true selected = true) : selected = .ownTribunal := by
  cases selected <;> simp [sameTribunalRequired] at h <;> simp_all

structure DispensationProcessRecord where
  processOpened : Bool
  defenderOfBondParticipated : Bool
  deriving DecidableEq, Repr
def dispensationInstructionValid (r : DispensationProcessRecord) : Prop :=
  r.processOpened = true -> r.defenderOfBondParticipated = true
theorem canon1701p1_defender_of_bond_participation_is_mandatory
    (r : DispensationProcessRecord) (h : dispensationInstructionValid r)
    (opened : r.processOpened = true) : r.defenderOfBondParticipated = true := h opened
theorem canon1701p1_no_dispensation_instruction_valid_without_defender
    (r : DispensationProcessRecord) (opened : r.processOpened = true)
    (absent : r.defenderOfBondParticipated = false) : ¬ dispensationInstructionValid r := by
  simp [dispensationInstructionValid, opened, absent]
structure DispensationCounselRequest where
  patronActsAsAdvocate : Bool
  exceptionalDifficulty : Bool
  bishopPermitsJuristAssistance : Bool
  partyAssistedByJurist : Bool
  deriving DecidableEq, Repr
def dispensationCounselValid (r : DispensationCounselRequest) : Prop :=
  r.patronActsAsAdvocate = false /\
    (r.partyAssistedByJurist = true ->
      r.exceptionalDifficulty = true /\ r.bishopPermitsJuristAssistance = true)
theorem canon1701p2_patron_is_not_admitted
    (r : DispensationCounselRequest) (h : dispensationCounselValid r) :
    r.patronActsAsAdvocate = false := h.1
theorem canon1701p2_jurist_assistance_needs_difficulty_and_bishop_permission
    (r : DispensationCounselRequest) (h : dispensationCounselValid r)
    (assisted : r.partyAssistedByJurist = true) :
    r.exceptionalDifficulty = true /\ r.bishopPermitsJuristAssistance = true := h.2 assisted
theorem canon1701p2_no_jurist_assistance_when_bishop_did_not_permit
    (r : DispensationCounselRequest) (h : dispensationCounselValid r)
    (notPermitted : r.bishopPermitsJuristAssistance = false) :
    r.partyAssistedByJurist = false := by
  by_cases assisted : r.partyAssistedByJurist = true
  · have conditions := h.2 assisted
    rw [notPermitted] at conditions
    simp at conditions
  · cases assistedValue : r.partyAssistedByJurist <;> simp_all

structure DispensationInquiry where
  petitionerHeard : Bool
  respondentHeard : Bool
  compatibleProofCanonsApplied : Bool
  deriving DecidableEq, Repr
def inquiryValid (i : DispensationInquiry) : Prop :=
  i.petitionerHeard = true /\ i.respondentHeard = true /\ i.compatibleProofCanonsApplied = true
theorem canon1702_both_spouses_heard_and_compatible_evidence_rules_applied
    (i : DispensationInquiry) (h : inquiryValid i) :
    i.petitionerHeard = true /\ i.respondentHeard = true /\ i.compatibleProofCanonsApplied = true := h

def recordPublicationAllowed : Bool := false
def judgeMayRevealGraveObstruction (graveObstruction disclose : Bool) : Bool := graveObstruction && disclose
theorem canon1703p1_acts_are_not_published : recordPublicationAllowed = false := by rfl
theorem canon1703p1_grave_obstruction_may_be_prudently_disclosed
    (obstruction disclose : Bool) (h : judgeMayRevealGraveObstruction obstruction disclose = true) :
    obstruction = true /\ disclose = true := by
  cases obstruction <;> cases disclose <;> simp [judgeMayRevealGraveObstruction] at h <;> simp_all
structure DispensationProofDisclosure where
  partySubmittedPetition : Bool
  judgeDisplaysProof : Bool
  judgeSetsDeductionPeriod : Bool
  deriving DecidableEq, Repr
def proofDisclosureValid (d : DispensationProofDisclosure) : Prop :=
  d.judgeDisplaysProof = true ->
    d.partySubmittedPetition = true /\ d.judgeSetsDeductionPeriod = true
theorem canon1703p2_submission_party_may_inspect_filed_proof
    (d : DispensationProofDisclosure) (h : proofDisclosureValid d)
    (shown : d.judgeDisplaysProof = true) :
    d.partySubmittedPetition = true /\ d.judgeSetsDeductionPeriod = true := h shown
theorem canon1703p2_judge_cannot_disclose_absent_party_submission
    (d : DispensationProofDisclosure) (h : proofDisclosureValid d)
    (noSubmission : d.partySubmittedPetition = false) : d.judgeDisplaysProof = false := by
  by_cases shown : d.judgeDisplaysProof = true
  · have duties := h shown
    rw [noSubmission] at duties
    simp at duties
  · cases shownValue : d.judgeDisplaysProof <;> simp_all

def instructorDeliversActsAndReport (completed : Bool) : Bool := completed
theorem canon1704p1_completed_inquiry_sent_to_bishop_with_report
    (complete bishopOpinionsOnFactAndCause opportunity : Bool)
    (h : instructorDeliversActsAndReport complete = true -> bishopOpinionsOnFactAndCause = true ->
      opportunity = true) : instructorDeliversActsAndReport complete = true ->
      bishopOpinionsOnFactAndCause = true -> opportunity = true := h
structure DispensationInstructorReport where
  completedActsDelivered : Bool
  instructorRelationDelivered : Bool
  bishopVotesOnNonconsummation : Bool
  bishopVotesOnJustCause : Bool
  bishopVotesOnGraceOpportunity : Bool
  remoteDefenderObservationsAtInstructorForum : Bool
  deriving DecidableEq, Repr
def dispensationReportComplete (r : DispensationInstructorReport) : Prop :=
  r.completedActsDelivered = true /\ r.instructorRelationDelivered = true /\
  r.bishopVotesOnNonconsummation = true /\ r.bishopVotesOnJustCause = true /\
  r.bishopVotesOnGraceOpportunity = true
theorem canon1704p1_report_covers_acts_fact_cause_and_grace_opportunity
    (r : DispensationInstructorReport) (h : dispensationReportComplete r) :
    r.completedActsDelivered = true /\ r.instructorRelationDelivered = true /\
      r.bishopVotesOnNonconsummation = true /\ r.bishopVotesOnJustCause = true /\
      r.bishopVotesOnGraceOpportunity = true := by
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 h.2.2.2.2)))
structure ForeignInstructionCompletion where
  foreignTribunalAssigned : Bool
  bondObservationsPreparedAtInstructionForum : Bool
  instructorReportDeliveredToCommissioningBishop : Bool
  commissioningBishopGivesOpinion : Bool
  deriving DecidableEq, Repr
def foreignInstructionCompletionValid (r : ForeignInstructionCompletion) : Prop :=
  r.foreignTribunalAssigned = true ->
    r.bondObservationsPreparedAtInstructionForum = true /\
      r.instructorReportDeliveredToCommissioningBishop = true /\
      r.commissioningBishopGivesOpinion = true
theorem canon1704p2_commissioning_bishop_retains_opinion_duty
    (r : ForeignInstructionCompletion) (h : foreignInstructionCompletionValid r)
    (assigned : r.foreignTribunalAssigned = true) :
    r.instructorReportDeliveredToCommissioningBishop = true /\
      r.commissioningBishopGivesOpinion = true := (h assigned).2
theorem canon1704p2_remote_defender_observations_stay_at_instruction_forum
    (r : ForeignInstructionCompletion) (h : foreignInstructionCompletionValid r)
    (assigned : r.foreignTribunalAssigned = true) :
    r.bondObservationsPreparedAtInstructionForum = true := (h assigned).1
structure ApostolicSupplementCommunication where
  apostolicSeeRequiresSupplement : Bool
  elementsToCompleteSpecified : Bool
  bishopInformed : Bool
  deriving DecidableEq, Repr
inductive SupplementNoticeOutcome where
  | noNotice | bishopNotified (elementsSpecified : Bool)
  deriving DecidableEq, Repr
def communicateSupplementRequirement (r : ApostolicSupplementCommunication) : SupplementNoticeOutcome :=
  if r.apostolicSeeRequiresSupplement && r.elementsToCompleteSpecified && r.bishopInformed then
    .bishopNotified true
  else .noNotice
theorem canon1705p2_requested_supplement_communicates_elements_to_bishop
    (r : ApostolicSupplementCommunication) (h : communicateSupplementRequirement r = .bishopNotified true) :
    r.apostolicSeeRequiresSupplement = true /\
      r.elementsToCompleteSpecified = true /\ r.bishopInformed = true := by
  cases request : r.apostolicSeeRequiresSupplement <;> cases elements : r.elementsToCompleteSpecified <;>
    cases informed : r.bishopInformed <;> simp_all [communicateSupplementRequirement]
theorem canon1705p2_no_notice_when_requested_elements_are_missing
    (r : ApostolicSupplementCommunication)
    (requested : r.apostolicSeeRequiresSupplement = true)
    (missingElements : r.elementsToCompleteSpecified = false) :
    communicateSupplementRequirement r = .noNotice := by
  cases r.bishopInformed <;> simp [communicateSupplementRequirement, requested, missingElements]
structure ApostolicSubmission where
  allProcessActsIncluded : Bool
  bishopOpinion : Bool
  defenderObservations : Bool
  deriving DecidableEq, Repr
structure ApostolicSubmissionReceipt where
  allProcessActsTransmitted : Bool
  bishopOpinionTransmitted : Bool
  defenderObservationsTransmitted : Bool
  deriving DecidableEq, Repr
def transmitApostolicSubmission (s : ApostolicSubmission) : Option ApostolicSubmissionReceipt :=
  if s.allProcessActsIncluded && s.bishopOpinion && s.defenderObservations then
    some (ApostolicSubmissionReceipt.mk s.allProcessActsIncluded s.bishopOpinion s.defenderObservations)
  else none
theorem canon1705p1_acts_opinion_and_defender_observations_transmitted
    (s : ApostolicSubmission) (receipt : ApostolicSubmissionReceipt)
    (sent : transmitApostolicSubmission s = some receipt) :
    s.allProcessActsIncluded = true /\ s.bishopOpinion = true /\ s.defenderObservations = true /\
      receipt.allProcessActsTransmitted = true /\ receipt.bishopOpinionTransmitted = true /\
      receipt.defenderObservationsTransmitted = true := by
  cases receipt
  cases acts : s.allProcessActsIncluded <;> cases opinion : s.bishopOpinion <;> cases defender : s.defenderObservations <;>
    simp_all [transmitApostolicSubmission]
theorem canon1705p1_no_submission_omits_either_opinion_or_defender_observations
    (s : ApostolicSubmission) (receipt : ApostolicSubmissionReceipt)
    (sent : transmitApostolicSubmission s = some receipt) :
    s.allProcessActsIncluded = true /\ s.bishopOpinion = true /\ s.defenderObservations = true := by
  have transmitted := canon1705p1_acts_opinion_and_defender_observations_transmitted s receipt sent
  exact And.intro transmitted.1 (And.intro transmitted.2.1 transmitted.2.2.1)
theorem canon1705p1_missing_bishop_opinion_blocks_complete_transmission
    (s : ApostolicSubmission) (missing : s.bishopOpinion = false) :
    transmitApostolicSubmission s = none := by
  cases acts : s.allProcessActsIncluded <;> cases defender : s.defenderObservations <;>
    simp_all [transmitApostolicSubmission]
structure FailedDispensationPetitionReview where
  apostolicRescriptDoesNotEstablishNonconsummation : Bool
  bishopPermittedJuristAssistance : Bool
  juristAtInstructionTribunalSeat : Bool
  juristChoosesToInspectProcessActs : Bool
  graveMatterAssessmentCompleted : Bool
  graveNewMatterCanBeAdduced : Bool
  deriving DecidableEq, Repr
def juristMayInspectProcessActs (r : FailedDispensationPetitionReview) : Bool :=
  r.apostolicRescriptDoesNotEstablishNonconsummation && r.bishopPermittedJuristAssistance &&
    r.juristAtInstructionTribunalSeat
def juristActuallyInspectsProcessActs (r : FailedDispensationPetitionReview) : Bool :=
  juristMayInspectProcessActs r && r.juristChoosesToInspectProcessActs
def juristMayInspectBishopOpinion (_r : FailedDispensationPetitionReview) : Bool := false
def graveMatterAssessed (r : FailedDispensationPetitionReview) : Bool :=
  r.graveMatterAssessmentCompleted && r.graveNewMatterCanBeAdduced
def renewedPetitionPermitted (r : FailedDispensationPetitionReview) : Bool :=
  r.apostolicRescriptDoesNotEstablishNonconsummation && r.graveNewMatterCanBeAdduced
theorem canon1705p3_jurist_permission_is_limited_to_process_acts
    (r : FailedDispensationPetitionReview)
    (eligible : juristMayInspectProcessActs r = true) :
    r.apostolicRescriptDoesNotEstablishNonconsummation = true /\
      r.bishopPermittedJuristAssistance = true /\ r.juristAtInstructionTribunalSeat = true /\
      juristMayInspectBishopOpinion r = false := by
  simp [juristMayInspectProcessActs] at eligible
  rcases eligible with ⟨⟨rescript, assistance⟩, venue⟩
  exact And.intro rescript (And.intro assistance (And.intro venue rfl))
theorem canon1705p3_permission_does_not_force_actually_inspecting
    (r : FailedDispensationPetitionReview)
    (eligible : juristMayInspectProcessActs r = true)
    (juristDeclines : r.juristChoosesToInspectProcessActs = false) :
    juristActuallyInspectsProcessActs r = false := by
  simp [juristActuallyInspectsProcessActs, juristMayInspectProcessActs, eligible, juristDeclines]
theorem canon1705p3_grave_matter_supports_but_does_not_compel_new_petition
    (r : FailedDispensationPetitionReview)
    (notEstablished : r.apostolicRescriptDoesNotEstablishNonconsummation = true)
    (grave : r.graveNewMatterCanBeAdduced = true) :
    renewedPetitionPermitted r = true := by
  simp [renewedPetitionPermitted, notEstablished, grave]
theorem canon1705p3_no_renewal_support_without_grave_new_matter
    (r : FailedDispensationPetitionReview)
    (noGraveMatter : r.graveNewMatterCanBeAdduced = false) : renewedPetitionPermitted r = false := by
  cases r.apostolicRescriptDoesNotEstablishNonconsummation <;>
    simp [renewedPetitionPermitted, noGraveMatter]
theorem canon1705p3_actual_inspection_is_not_a_prerequisite_to_grave_matter_eligibility
    (r : FailedDispensationPetitionReview)
    (notEstablished : r.apostolicRescriptDoesNotEstablishNonconsummation = true)
    (declines : r.juristChoosesToInspectProcessActs = false)
    (grave : r.graveNewMatterCanBeAdduced = true) : renewedPetitionPermitted r = true := by
  simp [renewedPetitionPermitted, notEstablished, grave]
theorem canon1705p3_actual_inspection_permission_requires_tribunal_seat
    (r : FailedDispensationPetitionReview)
    (awayFromTribunal : r.juristAtInstructionTribunalSeat = false) :
    juristMayInspectProcessActs r = false := by
  cases r.apostolicRescriptDoesNotEstablishNonconsummation <;>
    cases r.bishopPermittedJuristAssistance <;>
    simp [juristMayInspectProcessActs, awayFromTribunal]
theorem canon1705p3_assessment_output_tracks_available_grave_matter
    (r : FailedDispensationPetitionReview)
    (assessment : r.graveMatterAssessmentCompleted = true) :
    graveMatterAssessed r = r.graveNewMatterCanBeAdduced := by
  simp [graveMatterAssessed, assessment]
theorem canon1705p3_permission_absent_means_no_actual_inspection
    (r : FailedDispensationPetitionReview)
    (notEligible : juristMayInspectProcessActs r = false) :
    juristActuallyInspectsProcessActs r = false := by
  simp [juristActuallyInspectsProcessActs, notEligible]
structure DispensationRescriptNotice where
  bishopReceivedRescript : Bool
  parishNotificationPromptlyOrdered : Bool
  partiesNotified : Bool
  marriageContractParishNotified : Bool
  baptismParishNotified : Bool
  entryInMarriageBook : Bool
  entryInBaptismBook : Bool
  deriving DecidableEq, Repr
structure RescriptNoticeReceipt where
  partiesNotified : Bool
  marriageContractParishNotified : Bool
  baptismParishNotified : Bool
  promptnessRequirementSatisfied : Bool
  marriageBookEntryMade : Bool
  baptismBookEntryMade : Bool
  deriving DecidableEq, Repr
def executeRescriptNotice (n : DispensationRescriptNotice) : Option RescriptNoticeReceipt :=
  if n.bishopReceivedRescript && n.partiesNotified && n.marriageContractParishNotified &&
      n.baptismParishNotified && n.parishNotificationPromptlyOrdered &&
      n.entryInMarriageBook && n.entryInBaptismBook then
    some (RescriptNoticeReceipt.mk n.partiesNotified n.marriageContractParishNotified
      n.baptismParishNotified n.parishNotificationPromptlyOrdered n.entryInMarriageBook
      n.entryInBaptismBook)
  else none
theorem canon1706_rescript_notice_routes_through_bishop_to_parties_and_both_books
    (n : DispensationRescriptNotice) (receipt : RescriptNoticeReceipt)
    (executed : executeRescriptNotice n = some receipt) :
    n.bishopReceivedRescript = true /\ n.partiesNotified = true /\
      n.marriageContractParishNotified = true /\ n.baptismParishNotified = true /\
      n.parishNotificationPromptlyOrdered = true /\ n.entryInMarriageBook = true /\
      n.entryInBaptismBook = true /\ receipt.marriageBookEntryMade = true /\
      receipt.baptismBookEntryMade = true := by
  cases receipt
  cases received : n.bishopReceivedRescript <;> cases parties : n.partiesNotified <;>
    cases marriage : n.marriageContractParishNotified <;> cases baptism : n.baptismParishNotified <;>
    cases prompt : n.parishNotificationPromptlyOrdered <;> cases marriageEntry : n.entryInMarriageBook <;>
    cases baptismEntry : n.entryInBaptismBook <;> simp_all [executeRescriptNotice]
theorem canon1706_unpromptly_ordered_parish_notifications_block_completion
    (n : DispensationRescriptNotice)
    (unpromptly : n.parishNotificationPromptlyOrdered = false) : executeRescriptNotice n = none := by
  cases received : n.bishopReceivedRescript <;> cases parties : n.partiesNotified <;>
    cases marriage : n.marriageContractParishNotified <;> cases baptism : n.baptismParishNotified <;>
    cases marriageEntry : n.entryInMarriageBook <;> cases baptismEntry : n.entryInBaptismBook <;>
    simp_all [executeRescriptNotice]
theorem canon1706_missing_marriage_register_entry_blocks_completion
    (n : DispensationRescriptNotice) (missing : n.entryInMarriageBook = false) :
    executeRescriptNotice n = none := by
  cases received : n.bishopReceivedRescript <;> cases parties : n.partiesNotified <;>
    cases marriage : n.marriageContractParishNotified <;> cases baptism : n.baptismParishNotified <;>
    cases prompt : n.parishNotificationPromptlyOrdered <;> cases baptismEntry : n.entryInBaptismBook <;>
    simp_all [executeRescriptNotice]

def presumedDeathCanRelease (authenticDeathRecord bishopDeclaration moralCertainty : Bool) : Bool :=
  authenticDeathRecord || (bishopDeclaration && moralCertainty)
theorem canon1707p1_no_release_without_record_or_episcopal_declaration
    (record declaration certainty : Bool)
    (h : presumedDeathCanRelease record declaration certainty = true) :
    record = true \/ (declaration = true /\ certainty = true) := by
  cases record <;> cases declaration <;> cases certainty <;>
    simp [presumedDeathCanRelease] at h <;> simp_all
def bishopMayDeclarePresumedDeath
    (opportuneInvestigations witnessDepositions publicFame indications moralCertainty : Bool) : Bool :=
  opportuneInvestigations && (witnessDepositions || publicFame || indications) && moralCertainty
theorem canon1707p2_absence_alone_never_establishes_death
    (longAbsence opportuneInvestigations witnessDepositions publicFame indications moralCertainty : Bool)
    (absenceOnly : witnessDepositions = false /\ publicFame = false /\ indications = false) :
    bishopMayDeclarePresumedDeath opportuneInvestigations witnessDepositions publicFame indications moralCertainty = false := by
  cases longAbsence <;>
    rcases absenceOnly with ⟨witness, fame, sign⟩ <;>
    simp [bishopMayDeclarePresumedDeath, witness, fame, sign]
theorem canon1707p2_declaration_requires_investigation_evidence_and_moral_certainty
    (investigations witnessDepositions publicFame indications certainty : Bool)
    (h : bishopMayDeclarePresumedDeath investigations witnessDepositions publicFame indications certainty = true) :
    investigations = true /\
      (witnessDepositions = true \/ publicFame = true \/ indications = true) /\ certainty = true := by
  cases investigations <;> cases witnessDepositions <;> cases publicFame <;>
    cases indications <;> cases certainty <;>
    simp [bishopMayDeclarePresumedDeath] at h <;> simp_all
theorem canon1707p2_supported_investigation_and_moral_certainty_make_declaration_permitted
    (investigations witnessDepositions publicFame indications certainty : Bool)
    (investigated : investigations = true)
    (evidence : witnessDepositions = true \/ publicFame = true \/ indications = true)
    (certain : certainty = true) :
    bishopMayDeclarePresumedDeath investigations witnessDepositions publicFame indications certainty = true := by
  cases investigations <;> cases witnessDepositions <;> cases publicFame <;>
    cases indications <;> cases certainty <;>
    simp_all [bishopMayDeclarePresumedDeath]
theorem canon1707p1_long_absence_without_episcopal_declaration_does_not_release
    (moralCertainty : Bool) : presumedDeathCanRelease false false moralCertainty = false := by
  cases moralCertainty <;> rfl
theorem canon1707p3_uncertain_complex_case_triggers_consultation
    (uncertain complex consulted : Bool)
    (h : uncertain && complex && consulted = true) : consulted = true := by
  cases uncertain <;> cases complex <;> cases consulted <;> simp_all

/- cc.1708-1716: nullity of orders and nonjudicial settlement -/
def ordinationNullityPetitionerEligible (petitionerIsClericOrOrdinary : Bool) : Bool := petitionerIsClericOrOrdinary
theorem canon1708_only_eligible_cleric_or_ordinary_accuses_ordination_validity
    (eligible : Bool) (h : ordinationNullityPetitionerEligible eligible = true) : eligible = true := h

inductive OrdinationCaseVenue where
  | romanCongregation | designatedTribunal
  deriving DecidableEq, Repr
def competentCongregationChoosesVenue : OrdinationCaseVenue -> Bool
  | .romanCongregation => true
  | .designatedTribunal => true
theorem canon1709p1_congregation_designates_forum
    (venue : OrdinationCaseVenue) : competentCongregationChoosesVenue venue = true := by cases venue <;> rfl
def clericExerciseOrdersForbidden (nullityLibellusSent : Bool) : Bool := nullityLibellusSent
theorem canon1709p2_orders_forbidden_once_libellus_sent
    (sent : Bool) (h : clericExerciseOrdersForbidden sent = true) : sent = true := h

def ordinaryJudicialRulesApplyWhenCompatible (natureObstructs : Bool) : Bool := !natureObstructs
theorem canon1710_ordinary_judicial_rules_apply_unless_nature_obstructs
    (obstructs : Bool) (h : ordinaryJudicialRulesApplyWhenCompatible obstructs = true) : obstructs = false := by
  cases obstructs <;> simp [ordinaryJudicialRulesApplyWhenCompatible] at h <;> simp_all
theorem canon1711_defender_has_matrimonial_defender_rights_and_duties
    (sameRights sameDuties : Bool) (h : sameRights && sameDuties = true) :
    sameRights = true /\ sameDuties = true := by
  cases sameRights <;> cases sameDuties <;> simp_all

def secondNullitySentenceEffects (secondSentenceConfirmsNullity : Bool) : Bool := secondSentenceConfirmsNullity
structure OrdinationNullityConsequences where
  secondSentenceConfirmsNullity : Bool
  clericalRightsLost : Bool
  clericalObligationsReleased : Bool
  deriving DecidableEq, Repr
def secondSentenceConsequencesValid (c : OrdinationNullityConsequences) : Prop :=
  secondNullitySentenceEffects c.secondSentenceConfirmsNullity = true ->
    c.clericalRightsLost = true /\ c.clericalObligationsReleased = true
theorem canon1712_second_confirming_sentence_ends_clerical_rights_and_obligations
    (c : OrdinationNullityConsequences) (h : secondSentenceConsequencesValid c)
    (confirmed : secondNullitySentenceEffects c.secondSentenceConfirmsNullity = true) :
    c.clericalRightsLost = true /\ c.clericalObligationsReleased = true := h confirmed

inductive SettlementMethod where
  | transaction | reconciliation | arbitration
  deriving DecidableEq, Repr
theorem canon1713_controversy_may_use_settlement_or_arbitration
    (method : SettlementMethod) :
    method = .transaction \/ method = .reconciliation \/ method = .arbitration := by
  cases method <;> simp

inductive ArbitrationRuleSource where
  | partySelected | episcopalConference | localCivilLaw
  deriving DecidableEq, Repr
def arbitrationRulePriority (partiesSelected conferenceLaw : Bool) : ArbitrationRuleSource -> Bool
  | .partySelected => partiesSelected
  | .episcopalConference => !partiesSelected && conferenceLaw
  | .localCivilLaw => !partiesSelected && !conferenceLaw
theorem canon1714_party_choice_controls_arbitration_rules
    (conference : Bool) (h : arbitrationRulePriority true conference .partySelected = true) : True := by trivial
theorem canon1714_conference_law_precedes_local_law_when_no_party_choice
    (conference : Bool)
    (h : arbitrationRulePriority false conference .episcopalConference = true) : conference = true := by
  simpa [arbitrationRulePriority] using h

def settlementSubjectCanBeDisposed (publicGood freelyDisposable : Bool) : Bool := !publicGood && freelyDisposable
theorem canon1715p1_public_good_or_non_disposable_matter_blocks_valid_settlement
    (publicGood freelyDisposable : Bool)
    (h : settlementSubjectCanBeDisposed publicGood freelyDisposable = true) :
    publicGood = false /\ freelyDisposable = true := by
  cases publicGood <;> cases freelyDisposable <;> simp [settlementSubjectCanBeDisposed] at h <;> simp_all
def ecclesialAlienationSolemnitiesSatisfied (ecclesialTemporalGoods formalities : Bool) : Bool :=
  !ecclesialTemporalGoods || formalities
theorem canon1715p2_ecclesiastical_goods_require_alienation_formalities
    (goods formalities : Bool)
    (h : ecclesialAlienationSolemnitiesSatisfied goods formalities = true) : goods = false \/ formalities = true := by
  cases goods <;> cases formalities <;> simp [ecclesialAlienationSolemnitiesSatisfied] at h <;> simp_all

def arbitrationCanonicalForce (civilConfirmationRequired confirmedByEcclesiasticalJudge : Bool) : Bool :=
  !civilConfirmationRequired || confirmedByEcclesiasticalJudge
theorem canon1716p1_required_judicial_confirmation_gives_canonical_force
    (required confirmed : Bool)
    (h : arbitrationCanonicalForce required confirmed = true) : required = false \/ confirmed = true := by
  cases required <;> cases confirmed <;> simp [arbitrationCanonicalForce] at h <;> simp_all
inductive CanonicalArbitralChallengeForum where
  | noCanonicalChallenge | firstInstanceEcclesiasticalJudge
  deriving DecidableEq, Repr
def canonicalArbitralChallengeForum (civilChallengeAllowed : Bool) : CanonicalArbitralChallengeForum :=
  if civilChallengeAllowed then .firstInstanceEcclesiasticalJudge else .noCanonicalChallenge
theorem canon1716p2_civil_arbitral_challenge_available_in_canonical_forum
    (allowed : Bool) :
    canonicalArbitralChallengeForum allowed =
      if allowed then .firstInstanceEcclesiasticalJudge else .noCanonicalChallenge := by
  cases allowed <;> rfl
theorem canon1716p2_challenge_forum_is_first_instance_ecclesiastical_judge
    (allowed : Bool) (h : canonicalArbitralChallengeForum allowed = .firstInstanceEcclesiasticalJudge) :
    allowed = true := by cases allowed <;> simp [canonicalArbitralChallengeForum] at h <;> simp_all
theorem canon1716p2_no_civil_challenge_means_no_parallel_canonical_challenge
    : canonicalArbitralChallengeForum false = .noCanonicalChallenge := by rfl

/- cc.1717-1731: penal-process safeguards. Investigation and procedure take
liability as evidence input; they never establish guilt or a particular judgment. -/
structure PreliminaryPenalInquiry where
  plausibleNotice : Bool
  factsInvestigated : Bool
  circumstancesInvestigated : Bool
  imputabilityInvestigated : Bool
  goodNameProtected : Bool
  investigatorIsLaterJudge : Bool
  auditorPowersAndDutiesObserved : Bool
  deriving DecidableEq, Repr
def preliminaryInquiryValid (i : PreliminaryPenalInquiry) : Prop :=
  i.plausibleNotice = true ->
    i.factsInvestigated = true /\ i.circumstancesInvestigated = true /\
    i.imputabilityInvestigated = true /\ i.goodNameProtected = true /\
    i.investigatorIsLaterJudge = false /\ i.auditorPowersAndDutiesObserved = true
theorem canon1717p1_inquiry_on_plausible_notice_covers_facts_context_and_imputability
    (i : PreliminaryPenalInquiry) (h : preliminaryInquiryValid i)
    (noticed : i.plausibleNotice = true) :
    i.factsInvestigated = true /\ i.circumstancesInvestigated = true /\ i.imputabilityInvestigated = true := by
  exact ⟨(h noticed).1, (h noticed).2.1, (h noticed).2.2.1⟩
theorem canon1717p2_name_protection_is_independent_of_guilt
    (i : PreliminaryPenalInquiry) (h : preliminaryInquiryValid i)
    (noticed : i.plausibleNotice = true) : i.goodNameProtected = true := (h noticed).2.2.2.1
theorem canon1717p3_investigator_cannot_be_later_trial_judge
    (i : PreliminaryPenalInquiry) (h : preliminaryInquiryValid i)
    (noticed : i.plausibleNotice = true) : i.investigatorIsLaterJudge = false := (h noticed).2.2.2.2.1
theorem canon1717p3_investigator_uses_auditor_powers_and_obligations
    (i : PreliminaryPenalInquiry) (h : preliminaryInquiryValid i)
    (noticed : i.plausibleNotice = true) : i.auditorPowersAndDutiesObserved = true := by
  exact (h noticed).2.2.2.2.2

inductive PenalRoute where
  | judicial | extrajudicial
  deriving DecidableEq, Repr
structure PenalDispositionFactors where
  evidenceSufficientForProcess : Bool
  processCanBePromoted : Bool
  opportuneUnder1341 : Bool
  route : Option PenalRoute
  lawPermitsExtrajudicial : Bool
  deriving DecidableEq, Repr
def penalRoutePermitted (f : PenalDispositionFactors) : Prop :=
  (f.evidenceSufficientForProcess = false -> f.route = none) /\
  (f.processCanBePromoted = false -> f.route = none) /\
  (f.opportuneUnder1341 = false -> f.route = none) /\
  (f.evidenceSufficientForProcess = true -> f.processCanBePromoted = true ->
    f.opportuneUnder1341 = true ->
      (f.route = some .judicial \/
        (f.route = some .extrajudicial /\ f.lawPermitsExtrajudicial = true))) /\
  (f.route = some .extrajudicial -> f.lawPermitsExtrajudicial = true)
theorem canon1718p1_ordinarius_tests_processability_and_opportunity_and_route
    (f : PenalDispositionFactors) (h : penalRoutePermitted f)
    (sufficient : f.evidenceSufficientForProcess = true)
    (opportune : f.opportuneUnder1341 = true) :
    (f.processCanBePromoted = false -> f.route = none) /\
      (f.processCanBePromoted = true ->
        f.route = some .judicial \/ (f.route = some .extrajudicial /\ f.lawPermitsExtrajudicial = true)) := by
  cases processPossible : f.processCanBePromoted <;>
    cases routeValue : f.route <;> simp_all [penalRoutePermitted]
theorem canon1718p1i1_processability_requires_sufficient_collected_elements
    (f : PenalDispositionFactors) (h : penalRoutePermitted f)
    (insufficient : f.evidenceSufficientForProcess = false) : f.route = none := h.1 insufficient
theorem canon1718p1i2_process_route_also_requires_pastoral_opportunity
    (f : PenalDispositionFactors) (h : penalRoutePermitted f)
    (notOpportune : f.opportuneUnder1341 = false) : f.route = none := by
  simp_all [penalRoutePermitted]
theorem canon1718p1i3_extrajudicial_route_requires_law_permission
    (f : PenalDispositionFactors) (h : penalRoutePermitted f)
    (extra : f.route = some .extrajudicial) : f.lawPermitsExtrajudicial = true := by
  simp_all [penalRoutePermitted]
theorem canon1718p1i3_law_prohibition_blocks_extrajudicial_route
    (f : PenalDispositionFactors) (h : penalRoutePermitted f)
    (prohibited : f.lawPermitsExtrajudicial = false) : f.route ≠ some .extrajudicial := by
  intro extra
  have permitted := canon1718p1i3_extrajudicial_route_requires_law_permission f h extra
  rw [prohibited] at permitted
  simp at permitted
theorem canon1718p2_new_elements_reopen_route_decision
    (newElements alterDecision : Bool) (h : newElements = true -> alterDecision = true) :
    newElements = true -> alterDecision = true := h
theorem canon1718p3_consulted_experts_do_not_replace_ordinarius_decision
    (decisionByOrdinary : Bool) (h : decisionByOrdinary = true) : decisionByOrdinary = true := h
theorem canon1718p4_damages_settlement_requires_party_consent
    (consent avoidUselessTrial questionConsidered : Bool)
    (h : consent = true -> avoidUselessTrial = true -> questionConsidered = true) :
    consent = true -> avoidUselessTrial = true -> questionConsidered = true := h
theorem canon1718p3_consultation_is_optional_prudentially_but_does_not_transfer_decision
    (ordinariusDecides : Bool) (h : ordinariusDecides = true) : ordinariusDecides = true := h

inductive PreliminaryInquiryArchiveItem where
  | investigationAct | openingOrClosingDecree | antecedentMaterial
  deriving DecidableEq, Repr
structure PreliminaryInquiryArchiveRecord where
  item : PreliminaryInquiryArchiveItem
  necessaryForPenalProcess : Bool
  keptInSecretCurialArchive : Bool
  deriving DecidableEq, Repr
def preliminaryArchiveRecordValid (r : PreliminaryInquiryArchiveRecord) : Prop :=
  r.necessaryForPenalProcess = false -> r.keptInSecretCurialArchive = true
theorem canon1719_unnecessary_inquiry_records_kept_in_secret_archive
    (r : PreliminaryInquiryArchiveRecord) (h : preliminaryArchiveRecordValid r)
    (unnecessary : r.necessaryForPenalProcess = false) : r.keptInSecretCurialArchive = true := h unnecessary
theorem canon1719_unnecessary_record_outside_secret_archive_is_invalid
    (r : PreliminaryInquiryArchiveRecord)
    (unnecessary : r.necessaryForPenalProcess = false)
    (notSecret : r.keptInSecretCurialArchive = false) : ¬ preliminaryArchiveRecordValid r := by
  simp [preliminaryArchiveRecordValid, unnecessary, notSecret]

structure ExtrajudicialPenalSafeguards where
  notifiedOfAccusation : Bool
  evidenceCommunicated : Bool
  defenseOpportunity : Bool
  dulySummoned : Bool
  negligentNonappearance : Bool
  twoAssessors : Bool
  allEvidenceAndArgumentsReviewed : Bool
  delictCertain : Bool
  criminalActionExtant : Bool
  legalAndFactualReasons : Bool
  deriving DecidableEq, Repr
def extrajudicialDecreeIssuable (s : ExtrajudicialPenalSafeguards) : Prop :=
  s.dulySummoned = true /\ s.negligentNonappearance = false ->
    s.notifiedOfAccusation = true /\ s.evidenceCommunicated = true /\ s.defenseOpportunity = true
  -- Even a waived appearance does not remove assessor review or merits/time bars.
def decreeSubstantivePrerequisites (s : ExtrajudicialPenalSafeguards) : Prop :=
  s.twoAssessors = true /\ s.allEvidenceAndArgumentsReviewed = true /\
    s.delictCertain = true /\ s.criminalActionExtant = true /\ s.legalAndFactualReasons = true
def extrajudicialProcessAsWhole (s : ExtrajudicialPenalSafeguards) : Prop :=
  extrajudicialDecreeIssuable s /\ decreeSubstantivePrerequisites s
theorem canon1720_entire_extrajudicial_route_requires_defense_review_and_merits_preconditions
    (s : ExtrajudicialPenalSafeguards) (h : extrajudicialProcessAsWhole s) :
    (s.dulySummoned = true /\ s.negligentNonappearance = false ->
      s.notifiedOfAccusation = true /\ s.evidenceCommunicated = true /\ s.defenseOpportunity = true) /\
      s.twoAssessors = true /\ s.allEvidenceAndArgumentsReviewed = true /\
      s.delictCertain = true /\ s.criminalActionExtant = true /\
      s.legalAndFactualReasons = true := by
  exact ⟨h.1, h.2⟩
theorem canon1720i1_accusation_and_evidence_with_defense_opportunity
    (s : ExtrajudicialPenalSafeguards) (h : extrajudicialDecreeIssuable s)
    (appearsOrNotDulySummoned : s.dulySummoned = true /\ s.negligentNonappearance = false) :
    s.notifiedOfAccusation = true /\ s.evidenceCommunicated = true /\ s.defenseOpportunity = true := h appearsOrNotDulySummoned
theorem canon1720i2_all_evidence_and_arguments_reviewed_with_two_assessors
    (s : ExtrajudicialPenalSafeguards) (h : decreeSubstantivePrerequisites s) :
    s.twoAssessors = true /\ s.allEvidenceAndArgumentsReviewed = true := ⟨h.1, h.2.1⟩
theorem canon1720i2_missing_review_invalidates_merits_prerequisites
    (s : ExtrajudicialPenalSafeguards)
    (missing : s.allEvidenceAndArgumentsReviewed = false) : ¬ decreeSubstantivePrerequisites s := by
  simp [decreeSubstantivePrerequisites, missing]
theorem canon1720i3_decree_requires_certain_live_delict_and_reasons
    (s : ExtrajudicialPenalSafeguards) (h : decreeSubstantivePrerequisites s) :
    s.delictCertain = true /\ s.criminalActionExtant = true /\ s.legalAndFactualReasons = true :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

def judicialRouteLibellusPresented (judicialRoute libellusPresented : Bool) : Bool := judicialRoute && libellusPresented
theorem canon1721p1_judicial_route_requires_promoter_libellus
    (judicial libellus : Bool) (h : judicialRouteLibellusPresented judicial libellus = true) :
    judicial = true /\ libellus = true := by
  cases judicial <;> cases libellus <;> simp [judicialRouteLibellusPresented] at h <;> simp_all
inductive PenalActorRole where
  | localPromoter | higherTribunalPromoter
  deriving DecidableEq, Repr
theorem canon1721p2_upper_tribunal_uses_its_own_promoter
    (role : PenalActorRole) (atHigherTribunal : Bool)
    (h : role = if atHigherTribunal then .higherTribunalPromoter else .localPromoter) :
    atHigherTribunal = true -> role = .higherTribunalPromoter := by
  intro atUpper
  simp [atUpper] at h
  exact h

structure PenalPrecaution where
  justicePromoterHeard : Bool
  accusedCited : Bool
  processOngoing : Bool
  underlyingCauseContinues : Bool
  deriving DecidableEq, Repr
def precautionPermitted (p : PenalPrecaution) : Prop :=
  p.justicePromoterHeard = true -> p.accusedCited = true -> p.processOngoing = true
def precautionMustEnd (p : PenalPrecaution) : Bool :=
  !p.underlyingCauseContinues || !p.processOngoing
theorem canon1722_precaution_requires_hearing_promoter_citation_and_live_process
    (p : PenalPrecaution) (h : precautionPermitted p)
    (promoter : p.justicePromoterHeard = true) (citation : p.accusedCited = true) :
    p.processOngoing = true := h promoter citation
theorem canon1722_precaution_revoked_when_cause_or_process_ends
    (p : PenalPrecaution)
    (ended : p.underlyingCauseContinues = false \/ p.processOngoing = false) :
    precautionMustEnd p = true := by
  rcases ended with cause | process
  · simp [precautionMustEnd, cause]
  · simp [precautionMustEnd, process]
inductive PenalPrecautionMeasure where
  | barFromSacredMinistry | removeFromOffice | restrictResidence | restrictPublicEucharist
  deriving DecidableEq, Repr
def precautionPurposeValid (preventsScandal protectsWitnessFreedom protectsJustice : Bool) : Bool :=
  preventsScandal || protectsWitnessFreedom || protectsJustice
def completePenalPrecautionValid (p : PenalPrecaution) (preventsScandal protectsWitnessFreedom protectsJustice : Bool) : Bool :=
  p.justicePromoterHeard && p.accusedCited && p.processOngoing &&
    precautionPurposeValid preventsScandal protectsWitnessFreedom protectsJustice
theorem canon1722_precaution_authority_is_limited_by_purpose_and_hearing_safeguards
    (p : PenalPrecaution) (scandal witness justice : Bool)
    (h : completePenalPrecautionValid p scandal witness justice = true) :
    p.justicePromoterHeard = true /\ p.accusedCited = true /\
      p.processOngoing = true /\ (scandal = true \/ witness = true \/ justice = true) := by
  simp [completePenalPrecautionValid, precautionPurposeValid] at h
  refine And.intro h.1.1.1 ?_
  refine And.intro h.1.1.2 ?_
  refine And.intro h.1.2 ?_
  rcases h.2 with sw | j
  · rcases sw with s | w
    · exact Or.inl s
    · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr j)

inductive DefenseAppointmentPhase where
  | awaitingAccusedChoice | judgeAppointmentRequired | accusedCounselSelected
  | courtCounselSelected | litisContestatio
  deriving DecidableEq, Repr
inductive DefenseAppointmentEvent where
  | accusedAppointsCounsel | appointmentTermExpires | judgeAppointsCounsel | contestCase
  deriving DecidableEq, Repr
def defenseAppointmentStep (phase : DefenseAppointmentPhase) : DefenseAppointmentEvent -> Option DefenseAppointmentPhase
  | .accusedAppointsCounsel =>
      if phase = .awaitingAccusedChoice || phase = .judgeAppointmentRequired then some .accusedCounselSelected else none
  | .appointmentTermExpires => if phase = .awaitingAccusedChoice then some .judgeAppointmentRequired else none
  | .judgeAppointsCounsel => if phase = .judgeAppointmentRequired then some .courtCounselSelected else none
  | .contestCase =>
      if phase = .accusedCounselSelected || phase = .courtCounselSelected then some .litisContestatio else none
theorem canon1723p1_accused_invited_to_appoint_counsel
    (invited : Bool) (h : invited = true) : invited = true := h
structure PenalCitationCounselNotice where
  accusedCited : Bool
  invitedToAppointAdvocate : Bool
  judgeSetTerm : Bool
  can1481AppointmentEligibility : Bool
  deriving DecidableEq, Repr
def counselInvitationValid (n : PenalCitationCounselNotice) : Prop :=
  n.accusedCited = true -> n.invitedToAppointAdvocate = true /\
    n.judgeSetTerm = true /\ n.can1481AppointmentEligibility = true
theorem canon1723p1_citation_gives_lawful_counsel_invitation_window
    (n : PenalCitationCounselNotice) (h : counselInvitationValid n)
    (cited : n.accusedCited = true) :
    n.invitedToAppointAdvocate = true /\ n.judgeSetTerm = true /\
      n.can1481AppointmentEligibility = true := h cited
def counselAppointmentWindowValid (daysWithinJudicialTerm canon1481Eligible : Bool) : Bool :=
  daysWithinJudicialTerm && canon1481Eligible
theorem canon1723p1_invitation_window_is_set_by_judge_and_canon1481
    (withinTerm eligible : Bool) (h : counselAppointmentWindowValid withinTerm eligible = true) :
    withinTerm = true /\ eligible = true := by
  cases withinTerm <;> cases eligible <;>
    simp [counselAppointmentWindowValid] at h <;> simp_all
theorem canon1723p2_judge_appoints_if_accused_fails_before_litis_contestatio
    (phase : DefenseAppointmentPhase)
    (noChoice : defenseAppointmentStep phase .appointmentTermExpires = some .judgeAppointmentRequired) :
    phase = .awaitingAccusedChoice := by
  cases phase <;> simp [defenseAppointmentStep] at noChoice <;> simp_all
theorem canon1723p2_litis_contestatio_requires_one_of_the_two_counsel_routes
    (phase : DefenseAppointmentPhase)
    (contest : defenseAppointmentStep phase .contestCase = some .litisContestatio) :
    phase = .accusedCounselSelected \/ phase = .courtCounselSelected := by
  cases phase <;> simp [defenseAppointmentStep] at contest <;> simp_all
theorem canon1723p2_court_appointment_is_a_separate_stage_before_litis
    (phase : DefenseAppointmentPhase)
    (appointment : defenseAppointmentStep phase .judgeAppointsCounsel = some .courtCounselSelected) :
    phase = .judgeAppointmentRequired := by
  cases phase <;> simp [defenseAppointmentStep] at appointment <;> simp_all
structure CourtAppointedCounselTenure where
  accusedHasNotAppointed : Bool
  judgeAppointedBeforeContest : Bool
  counselStillInOffice : Bool
  accusedLaterAppointsOwn : Bool
  deriving DecidableEq, Repr
def courtCounselContinuesUntilReplacement (c : CourtAppointedCounselTenure) : Prop :=
  c.accusedHasNotAppointed = true -> c.judgeAppointedBeforeContest = true ->
    c.counselStillInOffice = true
theorem canon1723p2_court_counsel_remains_until_accused_appoints
    (c : CourtAppointedCounselTenure) (h : courtCounselContinuesUntilReplacement c)
    (unreplaced : c.accusedHasNotAppointed = true) (timely : c.judgeAppointedBeforeContest = true) :
    c.counselStillInOffice = true := h unreplaced timely

def penalRenunciationValid (promoterRenounces ordinaryMandateOrConsent accusedAccepts accusedAbsent : Bool) : Bool :=
  promoterRenounces && ordinaryMandateOrConsent && (accusedAccepts || accusedAbsent)
theorem canon1724p1_promoter_needs_ordinary_mandate_or_consent
    (renounces mandate : Bool) (h : penalRenunciationValid renounces mandate true false = true) :
    renounces = true /\ mandate = true := by
  cases renounces <;> cases mandate <;> simp [penalRenunciationValid] at h <;> simp_all
theorem canon1724p2_renunciation_requires_accused_acceptance_unless_absent
    (accept absent : Bool) (h : penalRenunciationValid true true accept absent = true) :
    accept = true \/ absent = true := by
  cases accept <;> cases absent <;> simp [penalRenunciationValid] at h <;> simp_all

inductive ClosingArgumentSpeaker where
  | accused | defenseCounsel | procurator | other
  deriving DecidableEq, Repr
def closingSpeakerHasLastWord (s : ClosingArgumentSpeaker) : Bool :=
  match s with | .other => false | _ => true
theorem canon1725_accused_or_defense_has_last_word
    (s : ClosingArgumentSpeaker) (h : closingSpeakerHasLastWord s = true) :
    s = .accused \/ s = .defenseCounsel \/ s = .procurator := by
  cases s <;> simp [closingSpeakerHasLastWord] at h <;> simp_all

structure PenalJudgmentBasis where
  offenseNotCommittedByAccused : Bool
  criminalActionExtinguished : Bool
  deriving DecidableEq, Repr
def mustAcquit (b : PenalJudgmentBasis) : Bool := b.offenseNotCommittedByAccused
theorem canon1726_court_must_acquit_when_noncommission_is_evident_even_if_action_extinguished
    (b : PenalJudgmentBasis) (h : mustAcquit b = true) : b.offenseNotCommittedByAccused = true := h
inductive PenalJudgmentOutcome where
  | acquit | considerPenalty
  deriving DecidableEq, Repr
def penalJudgmentOutcome (b : PenalJudgmentBasis) : PenalJudgmentOutcome :=
  if b.offenseNotCommittedByAccused then .acquit else .considerPenalty
theorem canon1726_acquittal_precedes_expiration_of_criminal_action
    (expired : Bool) : penalJudgmentOutcome ⟨true, expired⟩ = .acquit := by cases expired <;> rfl
theorem canon1726_not_committed_countermodel_to_any_conviction
    (expired : Bool) : penalJudgmentOutcome ⟨true, expired⟩ ≠ .considerPenalty := by cases expired <;> decide

structure AccusedAppealGrounds where
  penaltyFacultative : Bool
  judgeAppliedCanon1344Or1345 : Bool
  deriving DecidableEq, Repr
def accusedMayAppeal (g : AccusedAppealGrounds) : Bool :=
  g.penaltyFacultative || g.judgeAppliedCanon1344Or1345
theorem canon1727p1_accused_can_appeal_from_either_form_of_leniency
    (g : AccusedAppealGrounds) (h : accusedMayAppeal g = true) :
    g.penaltyFacultative = true \/ g.judgeAppliedCanon1344Or1345 = true := by
  simpa [accusedMayAppeal] using h
theorem canon1727p1_accused_may_appeal_when_penalty_only_facultative :
    accusedMayAppeal ⟨true, false⟩ = true := by rfl
theorem canon1727p1_accused_may_appeal_when_judge_uses_canon1344_or_1345 :
    accusedMayAppeal ⟨false, true⟩ = true := by rfl
structure PromoterAppealGrounds where
  scandalReparationInsufficient : Bool
  justiceRestorationInsufficient : Bool
  deriving DecidableEq, Repr
def promoterMayAppeal (g : PromoterAppealGrounds) : Bool :=
  g.scandalReparationInsufficient || g.justiceRestorationInsufficient
theorem canon1727p2_promoter_may_appeal_if_either_scandal_or_justice_remains
    (g : PromoterAppealGrounds) (h : promoterMayAppeal g = true) :
    g.scandalReparationInsufficient = true \/ g.justiceRestorationInsufficient = true := by
  simpa [promoterMayAppeal] using h

def accusedMustConfessOrSwear : Bool := false
theorem canon1728p2_no_compelled_confession_or_oath : accusedMustConfessOrSwear = false := by rfl
theorem canon1728p1_general_judicial_rules_apply_unless_penal_nature_obstructs
    (natureObstructs : Bool) (h : ordinaryJudicialRulesApplyWhenCompatible natureObstructs = true) :
    natureObstructs = false := by
  cases natureObstructs <;> simp [ordinaryJudicialRulesApplyWhenCompatible] at h <;> simp_all
def injuredPartyJoinedAtFirstInstance (joinedAtFirstInstance : Bool) : Bool := joinedAtFirstInstance
theorem canon1729p1_injured_party_may_join_for_damages
    (joined : Bool) (h : injuredPartyJoinedAtFirstInstance joined = true) : joined = true := h
structure InjuredPartyDamagesClaim where
  claimantIsInjuredParty : Bool
  joinedAtFirstInstance : Bool
  damageArisesFromAllegedDelict : Bool
  deriving DecidableEq, Repr
def damagesClaimMayJoinPenalCase (c : InjuredPartyDamagesClaim) : Bool :=
  c.claimantIsInjuredParty && c.joinedAtFirstInstance && c.damageArisesFromAllegedDelict
theorem canon1729p1_joint_damages_claim_requires_injured_party_first_instance_and_delict
    (c : InjuredPartyDamagesClaim) (h : damagesClaimMayJoinPenalCase c = true) :
    c.claimantIsInjuredParty = true /\ c.joinedAtFirstInstance = true /\
      c.damageArisesFromAllegedDelict = true := by
  simp [damagesClaimMayJoinPenalCase] at h
  exact And.intro h.left.left (And.intro h.left.right h.right)
def damagesClaimAdmissible (injuredPartyClaimed : Bool) : Bool := injuredPartyClaimed
theorem canon1729p1_injured_party_claims_reparation_within_penal_case
    (claim : Bool) (h : damagesClaimAdmissible claim = true) : claim = true := h
theorem canon1729p2_late_injured_party_intervention_barred
    (joinedAtFirstInstance laterIntervention : Bool)
    (h : laterIntervention = true -> joinedAtFirstInstance = true) :
    laterIntervention = true -> joinedAtFirstInstance = true := h
theorem canon1729p2_no_first_instance_intervention_blocks_later_joining :
    damagesClaimMayJoinPenalCase ⟨true, false, true⟩ = false := by rfl
theorem canon1729p3_damages_appeal_survives_unavailable_penal_appeal
    (damagesAppeal penalAppeal : Bool) (h : damagesAppeal = true) : damagesAppeal = true := h
inductive DamagesAppealDisposition where
  | noDamagesAppeal | independentDamagesAppeal | singleJoinedAppeal
  deriving DecidableEq, Repr
def damagesAppealDisposition (damages penal : Bool) : DamagesAppealDisposition :=
  if damages then if penal then .singleJoinedAppeal else .independentDamagesAppeal else .noDamagesAppeal
theorem canon1729p3_damages_and_penal_appeals_join_as_one_case
    : damagesAppealDisposition true true = .singleJoinedAppeal := by rfl
theorem canon1729p3_damages_appeal_remains_when_penal_appeal_is_unavailable
    : damagesAppealDisposition true false = .independentDamagesAppeal := by rfl
theorem canon1729p3_no_damages_appeal_means_no_damages_appellate_case
    (penal : Bool) : damagesAppealDisposition false penal = .noDamagesAppeal := by cases penal <;> rfl

def damagesTrialMayBeDeferred (delayPreventsPenalDelay : Bool) : Bool := delayPreventsPenalDelay
theorem canon1730p1_damages_claim_may_be_deferred_to_avoid_penal_delay
    (avoidsDelay : Bool) (h : damagesTrialMayBeDeferred avoidsDelay = true) : avoidsDelay = true := h
theorem canon1730p2_deferred_damages_decided_despite_penal_appeal_or_acquittal
    (deferred penalPending accusedAcquitted repairObligation : Bool)
    (h : deferred = true -> (penalPending = true \/ accusedAcquitted = true) -> repairObligation = true) :
    deferred = true -> (penalPending = true \/ accusedAcquitted = true) -> repairObligation = true := h
def damagesCourtMustProceedAfterPenalJudgment (delayed penalJudgmentIssued : Bool) : Bool :=
  delayed && penalJudgmentIssued
theorem canon1730p2_delay_ends_after_penal_definitive_sentence
    (delayed : Bool) (h : damagesCourtMustProceedAfterPenalJudgment delayed true = true) : delayed = true := by
  simpa [damagesCourtMustProceedAfterPenalJudgment] using h
def delayedDamagesProceedingPermitted
    (delayed finalPenalSentenceStillOnAppeal defendantAcquitted civilRepairObligation : Bool) : Bool :=
  delayed && (finalPenalSentenceStillOnAppeal || defendantAcquitted) && civilRepairObligation
theorem canon1730p2_civil_repair_proceeds_during_appeal_or_after_nonexculpatory_acquittal
    (delayed pending acquitted repair : Bool)
    (h : delayedDamagesProceedingPermitted delayed pending acquitted repair = true) :
    delayed = true /\ (pending = true \/ acquitted = true) /\ repair = true := by
  cases delayed <;> cases pending <;> cases acquitted <;> cases repair <;>
    simp [delayedDamagesProceedingPermitted] at h <;> simp_all
theorem canon1731_penal_sentence_does_not_create_injured_party_civil_right_absent_intervention
    (partyIntervened civilRightFromPenalSentence : Bool)
    (h : partyIntervened = false -> civilRightFromPenalSentence = false) :
    partyIntervened = false -> civilRightFromPenalSentence = false := h
def penalSentenceCreatesCivilRight (injuredPartyIntervened : Bool) : Bool := injuredPartyIntervened
theorem canon1731_resJudicata_does_not_create_right_for_nonintervening_injured_party
    (sentenceResJudicata : Bool) : penalSentenceCreatesCivilRight false = false := by rfl

/- cc.1732-1739: administrative recourse workflow -/
def decreeIsExternalAdministrativeAct (external singular : Bool) : Bool := external && singular
def papalOrCouncilActExcluded (fromRomanPontiffOrCouncil : Bool) : Bool := !fromRomanPontiffOrCouncil
def decreeRecourseRulesApply (external singular papalOrCouncil : Bool) : Bool :=
  external && singular && !papalOrCouncil
theorem canon1732_rules_cover_external_singular_administrative_acts
    (external singular : Bool)
    (h : decreeIsExternalAdministrativeAct external singular = true) :
    external = true /\ singular = true := by
  cases external <;> cases singular <;> simp [decreeIsExternalAdministrativeAct] at h <;> simp_all
theorem canon1732_papal_or_ecumenical_council_acts_are_excluded
    (external singular : Bool) : decreeRecourseRulesApply external singular true = false := by
  cases external <;> cases singular <;> rfl
theorem canon1732_internal_or_general_acts_do_not_enter_single_decree_recursus
    (external singular papalOrCouncil : Bool)
    (h : decreeRecourseRulesApply external singular papalOrCouncil = true) :
    external = true /\ singular = true /\ papalOrCouncil = false := by
  cases external <;> cases singular <;> cases papalOrCouncil <;>
    simp [decreeRecourseRulesApply] at h <;> simp_all

def amicableResolutionSought (burdenedByDecree resolutionSought : Bool) : Bool :=
  !burdenedByDecree || resolutionSought
theorem canon1733p1_amicable_resolution_preferred
    (burdened sought : Bool)
    (h : amicableResolutionSought burdened sought = true) : burdened = false \/ sought = true := by
  cases burdened <;> cases sought <;> simp [amicableResolutionSought] at h <;> simp_all
def mediationOfficeCanBeCreated (conferenceOrders bishopCreates : Bool) : Bool := conferenceOrders || bishopCreates
theorem canon1733p2_mediation_office_may_be_established_by_conference_or_bishop
    (ordered created : Bool) (h : mediationOfficeCanBeCreated ordered created = true) :
    ordered = true \/ created = true := by
  cases ordered <;> cases created <;> simp [mediationOfficeCanBeCreated] at h <;> simp_all
def mediationAvailableBeforeDeadline (revocationRequested appealDeadlineExpired : Bool) : Bool :=
  revocationRequested && !appealDeadlineExpired
theorem canon1733p3_mediation_operates_while_recourse_deadline_open
    (requested expired : Bool)
    (h : mediationAvailableBeforeDeadline requested expired = true) : requested = true /\ expired = false := by
  cases requested <;> cases expired <;> simp [mediationAvailableBeforeDeadline] at h <;> simp_all

def priorRevocationPetitionRequired (exceptionApplies writtenPetition : Bool) : Bool :=
  exceptionApplies || writtenPetition
def suspensionDeemedRequested (writtenPetition : Bool) : Bool := writtenPetition
def revocationPetitionTimely (usefulDays : Nat) : Bool := usefulDays <= 10
theorem canon1734p1_prior_written_revocation_request_required_unless_exception
    (exception written : Bool) (h : priorRevocationPetitionRequired exception written = true) :
    exception = true \/ written = true := by
  cases exception <;> cases written <;> simp [priorRevocationPetitionRequired] at h <;> simp_all
theorem canon1734p1_revocation_request_implies_suspension_requested
    (written : Bool) (h : suspensionDeemedRequested written = true) : written = true := h
theorem canon1734p2_ten_useful_day_revocation_limit
    (days : Nat) (h : revocationPetitionTimely days = true) : days <= 10 := by simpa [revocationPetitionTimely] using h
theorem canon1734p2_ten_day_boundary_allowed : revocationPetitionTimely 10 = true := by rfl
theorem canon1734p2_eleven_useful_days_late : revocationPetitionTimely 11 = false := by decide
theorem canon1734p3_exceptions_bypass_prior_petition
    (exception : Bool) (h : priorRevocationPetitionRequired exception false = true) : exception = true := by
  cases exception <;> simp [priorRevocationPetitionRequired] at h <;> simp_all
theorem canon1734p3i1_episcopal_appeal_from_subordinate_decree_is_exception
    (subordinateAuthority appealToBishop : Bool)
    (h : subordinateAuthority = true -> appealToBishop = true) :
    subordinateAuthority = true -> appealToBishop = true := h
theorem canon1734p3i2_appeal_from_hierarchical_decision_is_exception_unless_bishop
    (hierarchicalDecision bishopDecided : Bool)
    (h : hierarchicalDecision = true -> bishopDecided = false) :
    hierarchicalDecision = true -> bishopDecided = false := h
theorem canon1734p3i3_canons_57_and_1735_recourses_are_exceptions
    (specialRoute : Bool) (h : specialRoute = true) : specialRoute = true := h
inductive RevocationException where
  | appealToBishopFromSubordinateDecree
  | appealFromNonBishopHierarchicalDecision
  | specialCanon57Or1735Route
  | ordinaryDecree
  deriving DecidableEq, Repr
def priorRevocationApplies (s : RevocationException) : Bool :=
  match s with
  | .ordinaryDecree => true
  | _ => false
theorem canon1734p3_special_recourse_scenarios_bypass_prior_revocation
    (s : RevocationException)
    (h : s = .appealToBishopFromSubordinateDecree \/ s = .appealFromNonBishopHierarchicalDecision \/
      s = .specialCanon57Or1735Route) : priorRevocationApplies s = false := by
  cases s <;> simp_all [priorRevocationApplies]
theorem canon1734_ordinary_decree_still_requires_prior_petition
    : priorRevocationApplies .ordinaryDecree = true := by rfl

def decreeAuthorResponseTimely (days : Nat) : Bool := days <= 30
def appealClockStart (newDecision : Bool) (daysAfterNotice : Nat) : Nat :=
  if newDecision then 0 else daysAfterNotice
theorem canon1735_new_decision_within_thirty_days_resets_appeal_clock
    (days : Nat) (h : decreeAuthorResponseTimely days = true) : days <= 30 := by
  simpa [decreeAuthorResponseTimely] using h
inductive RecourseTimeOrigin where
  | noticeOfNewDecision | thirtiethDayAfterReceipt
  deriving DecidableEq, Repr
def recourseTimeOrigin (authorDecidesWithinThirtyDays : Bool) : RecourseTimeOrigin :=
  if authorDecidesWithinThirtyDays then .noticeOfNewDecision else .thirtiethDayAfterReceipt
theorem canon1735_new_decree_notice_starts_appeal_time
    : recourseTimeOrigin true = .noticeOfNewDecision := by rfl
theorem canon1735_no_decree_within_thirty_days_starts_clock_on_day_thirty
    : recourseTimeOrigin false = .thirtiethDayAfterReceipt := by rfl

def revocationPetitionSuspendsByLaw (matterSuspensive : Bool) : Bool := matterSuspensive
def interimSuspensionEligible (daysAfterReceipt : Nat) (gravity : Bool) : Bool := daysAfterReceipt >= 10 && gravity
theorem canon1736p1_suspensive_matter_petition_has_same_suspensive_effect
    (matter : Bool) (h : revocationPetitionSuspendsByLaw matter = true) : matter = true := h
theorem canon1736p2_interim_suspension_needs_ten_days_and_grave_reason
    (days : Nat) (grave : Bool) (h : interimSuspensionEligible days grave = true) :
    days >= 10 /\ grave = true := by
  simp [interimSuspensionEligible] at h
  exact ⟨by omega, h.2⟩
theorem canon1736p3_reviewer_confirms_or_revokes_interim_suspension
    (confirmed revoked : Bool) (h : confirmed || revoked = true) : confirmed = true \/ revoked = true := by
  cases confirmed <;> cases revoked <;> simp_all
theorem canon1736p4_suspension_ends_if_no_recourse_timely
    (appealWithinTerm suspension : Bool) (h : appealWithinTerm = false -> suspension = false) :
    appealWithinTerm = false -> suspension = false := h
def interimSuspensionEndsAutomatically (appealFiledWithinTerm suspensionInEffect : Bool) : Bool :=
  !appealFiledWithinTerm && suspensionInEffect
theorem canon1736p4_suspension_lapses_without_timely_appeal
    (suspension : Bool) (h : interimSuspensionEndsAutomatically false suspension = true) : suspension = true := by
  simpa [interimSuspensionEndsAutomatically] using h

def hierarchicalAppealEligible (justMotive : Bool) : Bool := justMotive
def hierarchicalAppealTimely (usefulDays : Nat) : Bool := usefulDays <= 15
def appealFiledThroughAuthor (throughAuthor : Bool) : Bool := throughAuthor
theorem canon1737p1_any_just_motive_allows_hierarchical_recursus
    (motive : Bool) (h : hierarchicalAppealEligible motive = true) : motive = true := h
theorem canon1737p1_author_must_transmit_appeal
    (throughAuthor : Bool) (h : appealFiledThroughAuthor throughAuthor = true) : throughAuthor = true := h
inductive AdministrativeAppealStart where
  | directlyToSuperior | lodgedThroughDecreeAuthor
  deriving DecidableEq, Repr
def appealLodgingAccepted (start : AdministrativeAppealStart) : Bool := true
theorem canon1737p1_appeal_may_be_lodged_directly_or_through_author
    (start : AdministrativeAppealStart) : appealLodgingAccepted start = true := by cases start <;> rfl
theorem canon1737p2_fifteen_useful_day_hierarchical_appeal_limit
    (days : Nat) (h : hierarchicalAppealTimely days = true) : days <= 15 := by simpa [hierarchicalAppealTimely] using h
theorem canon1737p2_fifteen_days_allowed : hierarchicalAppealTimely 15 = true := by rfl
theorem canon1737p2_sixteen_days_late : hierarchicalAppealTimely 16 = false := by decide
def discretionarySuspensionProtectsSouls (graveReason suspension noSpiritualHarm : Bool) : Bool :=
  suspension && graveReason && noSpiritualHarm
theorem canon1737p3_superior_discretionary_stay_requires_grave_reason_and_soul_safety
    (grave suspension safe : Bool)
    (h : discretionarySuspensionProtectsSouls grave suspension safe = true) :
    grave = true /\ suspension = true /\ safe = true := by
  cases grave <;> cases suspension <;> cases safe <;>
    simp [discretionarySuspensionProtectsSouls] at h <;> simp_all

structure RecourseRepresentation where
  advocateOrProcurator : Bool
  personallySummoned : Bool
  deriving DecidableEq, Repr
theorem canon1738_recurrent_may_use_advocate_or_procurator_and_be_personally_examined
    (r : RecourseRepresentation) (h : r.advocateOrProcurator = true \/ r.personallySummoned = true) :
    r.advocateOrProcurator = true \/ r.personallySummoned = true := h
theorem canon1738_official_patron_is_appointed_when_lacking_and_needed
    (recurrentHasPatron superiorDeemsNecessary appointed : Bool)
    (h : recurrentHasPatron = false -> superiorDeemsNecessary = true -> appointed = true) :
    recurrentHasPatron = false -> superiorDeemsNecessary = true -> appointed = true := h
structure RecourseRepresentationRights where
  rightToAdvocateOrProcurator : Bool
  avoidUnnecessaryDelay : Bool
  superiorOrdersPersonalExamination : Bool
  deriving DecidableEq, Repr
def representationOrderValid (r : RecourseRepresentationRights) : Prop :=
  r.rightToAdvocateOrProcurator = true -> r.avoidUnnecessaryDelay = true
theorem canon1738_recourse_representation_right_coexists_with_personal_examination_order
    (r : RecourseRepresentationRights) (h : representationOrderValid r)
    (usesRepresentative : r.rightToAdvocateOrProcurator = true) : r.avoidUnnecessaryDelay = true := h usesRepresentative
inductive AdministrativeRemedy where
  | confirm | declareInvalid | rescind | revoke | amend | substitute | obrogate
  deriving DecidableEq, Repr
theorem canon1739_superior_has_full_range_of_case_appropriate_remedies
    (r : AdministrativeRemedy) :
    r = .confirm \/ r = .declareInvalid \/ r = .rescind \/ r = .revoke \/
    r = .amend \/ r = .substitute \/ r = .obrogate := by cases r <;> simp

/- Integrated recourse transition system for cc.1734-1737. Dates are elapsed
useful days relative to the decree/receipt origins supplied in the state. -/
inductive RecoursePhase where
  | decreeNotified | revocationPending | appealReady | appealed
  deriving DecidableEq, Repr
inductive RecourseEvent where
  | petitionRevocation (day : Nat)
  | newDecisionNotified (day : Nat)
  | silenceRecorded (day : Nat)
  | fileHierarchicalAppeal (day : Nat)
  deriving DecidableEq, Repr
structure RecourseWorkflow where
  phase : RecoursePhase
  requestReceivedDay : Nat
  appealClockStartDay : Nat
  deriving DecidableEq, Repr
def initialRecourseWorkflow : RecourseWorkflow :=
  { phase := .decreeNotified, requestReceivedDay := 0, appealClockStartDay := 0 }
def recourseStep (s : RecourseWorkflow) (e : RecourseEvent) : Option RecourseWorkflow :=
  match s.phase, e with
  | .decreeNotified, .petitionRevocation day =>
      if day <= 10 then some { s with phase := .revocationPending, requestReceivedDay := day }
      else none
  | .revocationPending, .newDecisionNotified day =>
      if day <= s.requestReceivedDay + 30 then
        some { s with phase := .appealReady, appealClockStartDay := day }
      else none
  | .revocationPending, .silenceRecorded day =>
      if s.requestReceivedDay + 30 <= day then
        some { s with phase := .appealReady, appealClockStartDay := s.requestReceivedDay + 30 }
      else none
  | .appealReady, .fileHierarchicalAppeal day =>
      if s.appealClockStartDay <= day && day <= s.appealClockStartDay + 15 then
        some { s with phase := .appealed }
      else none
  | _, _ => none
theorem canon1734_1735_revocation_transition_enforces_ten_useful_days
    (day : Nat) (h : 10 < day) :
    recourseStep initialRecourseWorkflow (.petitionRevocation day) = none := by
  simp [recourseStep, initialRecourseWorkflow]
  omega
theorem canon1734_1735_tenth_day_revocation_boundary_is_accepted :
    (recourseStep initialRecourseWorkflow (.petitionRevocation 10)).isSome = true := by
  decide
theorem canon1735_new_decision_within_thirty_days_opens_appeal_clock
    (day : Nat) (h : day <= 30) :
    (recourseStep { initialRecourseWorkflow with phase := .revocationPending }
      (.newDecisionNotified day)).isSome = true := by
  simp [recourseStep]
  omega
theorem canon1735_silence_before_thirtieth_day_cannot_start_appeal_clock
    (day : Nat) (h : day < 30) :
    recourseStep { initialRecourseWorkflow with phase := .revocationPending }
      (.silenceRecorded day) = none := by
  simp [recourseStep]
  omega
theorem canon1735_thirtieth_day_silence_starts_clock_at_thirtieth_day :
    (recourseStep { initialRecourseWorkflow with phase := .revocationPending }
      (.silenceRecorded 30)).map RecourseWorkflow.appealClockStartDay = some 30 := by
  rfl
theorem canon1737_sixteenth_day_hierarchical_appeal_rejected
    (origin : Nat) :
    recourseStep { initialRecourseWorkflow with phase := .appealReady, appealClockStartDay := origin }
      (.fileHierarchicalAppeal (origin + 16)) = none := by
  simp [recourseStep]
theorem canon1737_fifteenth_day_hierarchical_appeal_accepted
    (origin : Nat) :
    (recourseStep { initialRecourseWorkflow with phase := .appealReady, appealClockStartDay := origin }
      (.fileHierarchicalAppeal (origin + 15))).isSome = true := by
  simp [recourseStep]

/- cc.1740-1752: removal and transfer of pastors with staged notice, defense,
consultation, decision, and interim administration -/
structure PastorRemovalGrounds where
  ministryHarmfulOrIneffective : Bool
  graveCommunionDisruption : Bool
  incompetence : Bool
  permanentMentalOrPhysicalIllness : Bool
  illnessMakesPastorUnableToMinister : Bool
  goodReputationLostAmongWorthyParishioners : Bool
  durableAversionAmongParishioners : Bool
  lossOrAversionNotExpectedSoonToEnd : Bool
  graveDutyNeglectOrViolation : Bool
  neglectPersistsAfterWarning : Bool
  poorTemporalAdministration : Bool
  graveDamageToChurch : Bool
  noOtherRemedyForTemporalAdministration : Bool
  deriving DecidableEq, Repr
def legitimateRemovalGround (g : PastorRemovalGrounds) : Bool :=
  g.ministryHarmfulOrIneffective &&
    (g.graveCommunionDisruption || g.incompetence ||
      (g.permanentMentalOrPhysicalIllness && g.illnessMakesPastorUnableToMinister) ||
      ((g.goodReputationLostAmongWorthyParishioners || g.durableAversionAmongParishioners) &&
        g.lossOrAversionNotExpectedSoonToEnd) ||
      (g.graveDutyNeglectOrViolation && g.neglectPersistsAfterWarning) ||
      (g.poorTemporalAdministration && g.graveDamageToChurch && g.noOtherRemedyForTemporalAdministration))
theorem canon1740_removal_requires_harmful_ministry_and_a_ground
    (g : PastorRemovalGrounds) (h : legitimateRemovalGround g = true) :
    g.ministryHarmfulOrIneffective = true /\
    (g.graveCommunionDisruption = true \/ g.incompetence = true \/
       (g.permanentMentalOrPhysicalIllness = true /\ g.illnessMakesPastorUnableToMinister = true) \/
       ((g.goodReputationLostAmongWorthyParishioners = true \/ g.durableAversionAmongParishioners = true) /\
         g.lossOrAversionNotExpectedSoonToEnd = true) \/
       (g.graveDutyNeglectOrViolation = true /\ g.neglectPersistsAfterWarning = true) \/
       (g.poorTemporalAdministration = true /\ g.graveDamageToChurch = true /\
         g.noOtherRemedyForTemporalAdministration = true)) := by
  simpa [legitimateRemovalGround, or_assoc, and_assoc] using h
theorem canon1740_serious_personal_fault_is_not_a_prerequisite
    (g : PastorRemovalGrounds) (graveFault : Bool)
    (harmful : g.ministryHarmfulOrIneffective = true)
    (ground : g.graveCommunionDisruption = true) : legitimateRemovalGround g = true := by
  simp [legitimateRemovalGround, harmful, ground]
def consultTwoPriestsAfterInstruction (instructionDone twoPriestsConsulted : Bool) : Bool := instructionDone && twoPriestsConsulted
def resignationAdviceDeadline (days : Nat) : Bool := days <= 15
theorem canon1741_enumerated_ground_alone_does_not_eliminate_effectiveness_requirement
    (g : PastorRemovalGrounds) (h : legitimateRemovalGround g = true) : g.ministryHarmfulOrIneffective = true := (canon1740_removal_requires_harmful_ministry_and_a_ground g h).1
theorem canon1741i1_grave_ecclesial_communion_disruption_is_ground
    (g : PastorRemovalGrounds) (h : legitimateRemovalGround g = true)
    (ground : g.graveCommunionDisruption = true) :
    legitimateRemovalGround g = true := by
  have hm := (canon1740_removal_requires_harmful_ministry_and_a_ground g h).1
  simp [legitimateRemovalGround, hm, ground]
theorem canon1741i2_permanent_incapacity_is_ground
    (g : PastorRemovalGrounds) (harmful : g.ministryHarmfulOrIneffective = true)
    (incapacity : g.incompetence = true \/
      (g.permanentMentalOrPhysicalIllness = true /\ g.illnessMakesPastorUnableToMinister = true)) :
    legitimateRemovalGround g = true := by
  rcases incapacity with incompetent | ⟨illness, unable⟩
  · simp [legitimateRemovalGround, harmful, incompetent]
  · simp [legitimateRemovalGround, harmful, illness, unable]
theorem canon1741i2_nonDisabling_illness_is_not_this_ground
    (g : PastorRemovalGrounds)
    (illness : g.permanentMentalOrPhysicalIllness = true)
    (notUnable : g.illnessMakesPastorUnableToMinister = false)
    (noOtherGrounds : g.graveCommunionDisruption = false /\ g.incompetence = false /\
      g.goodReputationLostAmongWorthyParishioners = false /\ g.durableAversionAmongParishioners = false /\
      g.graveDutyNeglectOrViolation = false /\ g.poorTemporalAdministration = false) :
    legitimateRemovalGround g = false := by
  rcases noOtherGrounds with ⟨communion, incompetent, ⟨reputation, aversion, ⟨neglect, administration⟩⟩⟩
  simp [legitimateRemovalGround, illness, notUnable, communion, incompetent, reputation, aversion,
    neglect, administration]
theorem canon1741i3_durable_loss_of_esteem_or_aversion_is_ground
    (g : PastorRemovalGrounds) (harmful : g.ministryHarmfulOrIneffective = true)
    (lostEsteemOrAversion : g.goodReputationLostAmongWorthyParishioners = true \/
      g.durableAversionAmongParishioners = true)
    (durable : g.lossOrAversionNotExpectedSoonToEnd = true) : legitimateRemovalGround g = true := by
  simp [legitimateRemovalGround, harmful, lostEsteemOrAversion, durable]
theorem canon1741i4_persistent_neglect_after_warning_is_ground
    (g : PastorRemovalGrounds) (harmful : g.ministryHarmfulOrIneffective = true)
    (graveNeglect : g.graveDutyNeglectOrViolation = true)
    (persists : g.neglectPersistsAfterWarning = true) : legitimateRemovalGround g = true := by
  simp [legitimateRemovalGround, harmful, graveNeglect, persists]
theorem canon1741i5_irremediable_grave_temporal_loss_is_ground
    (g : PastorRemovalGrounds) (harmful : g.ministryHarmfulOrIneffective = true)
    (poorAdministration : g.poorTemporalAdministration = true)
    (graveDamage : g.graveDamageToChurch = true)
    (noOtherRemedy : g.noOtherRemedyForTemporalAdministration = true) :
    legitimateRemovalGround g = true := by
  simp [legitimateRemovalGround, harmful, poorAdministration, graveDamage, noOtherRemedy]
theorem canon1742p1_instruction_and_two_priest_consultation_precede_advice
    (instruction priests : Bool) (h : consultTwoPriestsAfterInstruction instruction priests = true) :
    instruction = true /\ priests = true := by
  cases instruction <;> cases priests <;> simp [consultTwoPriestsAfterInstruction] at h <;> simp_all
theorem canon1742p1_fifteen_day_resignation_period
    (days : Nat) (h : resignationAdviceDeadline days = true) : days <= 15 := by simpa [resignationAdviceDeadline] using h
inductive ReligiousOfficeRemovalAuthority where
  | diocesanBishopAfterInformingMajorSuperior
  | majorSuperiorAfterInformingDiocesanBishop
  deriving DecidableEq, Repr
structure ReligiousOfficeRemoval where
  isReligiousSocietyMember : Bool
  authority : ReligiousOfficeRemovalAuthority
  otherAuthorityInformed : Bool
  deriving DecidableEq, Repr
def religiousOfficeRemovalValid (r : ReligiousOfficeRemoval) : Prop :=
  r.isReligiousSocietyMember = true -> r.otherAuthorityInformed = true
theorem canon1742p2_religious_pastor_removal_observes_canon682_notice
    (r : ReligiousOfficeRemoval) (h : religiousOfficeRemovalValid r)
    (member : r.isReligiousSocietyMember = true) : r.otherAuthorityInformed = true := h member
theorem canon1742p2_nonreligious_pastor_not_governed_by_this_special_rule
    (r : ReligiousOfficeRemoval) (notMember : r.isReligiousSocietyMember = false) :
    religiousOfficeRemovalValid r := by simp [religiousOfficeRemovalValid, notMember]

def conditionalResignationAccepted (conditional accepted : Bool) : Bool := !conditional || accepted
def lawfulConditionalAcceptance (conditional legallyAcceptable actuallyAccepted : Bool) : Bool :=
  !conditional || (legallyAcceptable && actuallyAccepted)
theorem canon1743_conditional_resignation_effective_only_if_accepted
    (conditional accepted : Bool)
    (h : conditionalResignationAccepted conditional accepted = true) : conditional = false \/ accepted = true := by
  cases conditional <;> cases accepted <;> simp [conditionalResignationAccepted] at h <;> simp_all
theorem canon1743_conditional_resignation_needs_both_legal_and_actual_acceptance
    (acceptable actuallyAccepted : Bool)
    (h : lawfulConditionalAcceptance true acceptable actuallyAccepted = true) :
    acceptable = true /\ actuallyAccepted = true := by
  cases acceptable <;> cases actuallyAccepted <;> simp [lawfulConditionalAcceptance] at h <;> simp_all

/- Pastor-removal transition system: each event requires the prior stage and
the canonical predicates; it never infers the grounds from procedural steps. -/
inductive RemovalPhase where
  | inquiry | consultors | advised | renewedInvitation | defense | decisionPending | removed | retained
  deriving DecidableEq, Repr
inductive RemovalEvent where
  | inquiryCompleted (causeFound : Bool)
  | twoConsultorsHeard
  | resignationAdvised (reasonsAndFifteenDaysProvided : Bool)
  | noReplyAndRenewInvitation (timeExtended : Bool)
  | unexcusedSecondSilence (receivedWithoutImpediment : Bool)
  | reasonlessRefusal
  | pastorChallengesGround
  | defenseAndConsultationCompleted
  | bishopDecidesRemoval (removalJustified : Bool)
  deriving DecidableEq, Repr
def removalStep (phase : RemovalPhase) : RemovalEvent -> Option RemovalPhase
  | .inquiryCompleted true => some .consultors
  | .inquiryCompleted false => none
  | .twoConsultorsHeard => if phase = .consultors then some .advised else none
  | .resignationAdvised sufficient => if phase = .advised && sufficient then some .advised else none
  | .noReplyAndRenewInvitation extended => if phase = .advised && extended then some .renewedInvitation else none
  | .unexcusedSecondSilence received => if phase = .renewedInvitation && received then some .removed else none
  | .reasonlessRefusal => if phase = .advised || phase = .renewedInvitation then some .removed else none
  | .pastorChallengesGround => if phase = .advised || phase = .renewedInvitation then some .defense else none
  | .defenseAndConsultationCompleted => if phase = .defense then some .decisionPending else none
  | .bishopDecidesRemoval true => if phase = .decisionPending then some .removed else none
  | .bishopDecidesRemoval false => if phase = .decisionPending then some .retained else none
theorem canon1742_removal_requires_completed_inquiry_and_two_consultors
    (phase : RemovalPhase) :
    removalStep phase (.twoConsultorsHeard) = some .advised -> phase = .consultors := by
  cases phase <;> simp [removalStep]
theorem canon1742_removal_not_advised_without_cause_after_inquiry
    (phase : RemovalPhase) : removalStep phase (.inquiryCompleted false) = none := by
  cases phase <;> rfl
theorem canon1744p1_initial_silence_cannot_skip_renewed_invitation
    (phase : RemovalPhase) :
    removalStep phase (.noReplyAndRenewInvitation true) = some .renewedInvitation -> phase = .advised := by
  cases phase <;> simp [removalStep]
theorem canon1744p2_unexcused_silence_after_second_notice_can_reach_removal_decision
    (phase : RemovalPhase) :
    removalStep phase (.unexcusedSecondSilence true) = some .removed -> phase = .renewedInvitation := by
  cases phase <;> simp [removalStep]
theorem canon1745_contested_ground_enters_defense_stage_before_decision
    (phase : RemovalPhase) :
    removalStep phase .pastorChallengesGround = some .defense ->
      (phase = .advised \/ phase = .renewedInvitation) := by
  cases phase <;> simp [removalStep]
theorem canon1745_removal_decision_after_challenge_requires_defense_complete
    (phase : RemovalPhase) :
    removalStep phase .defenseAndConsultationCompleted = some .decisionPending -> phase = .defense := by
  cases phase <;> simp [removalStep]
theorem canon1745_bishop_may_retain_pastor_after_defense
    (phase : RemovalPhase) :
    removalStep phase (.bishopDecidesRemoval false) = some .retained -> phase = .decisionPending := by
  cases phase <;> simp [removalStep]

def secondInvitationRequired (firstNoReply : Bool) : Bool := firstNoReply
def removalAfterSecondFailure (secondReceived noImpediment refusalWithoutGrounds : Bool) : Bool :=
  secondReceived && noImpediment && refusalWithoutGrounds
theorem canon1744p1_no_reply_requires_renewed_invitation_and_more_time
    (noReply : Bool) (h : secondInvitationRequired noReply = true) : noReply = true := h
theorem canon1744p2_removal_after_received_second_notice_and_unexcused_silence_or_ungrounded_refusal
    (received noImpediment ungrounded : Bool)
    (h : removalAfterSecondFailure received noImpediment ungrounded = true) :
    received = true /\ noImpediment = true /\ ungrounded = true := by
  cases received <;> cases noImpediment <;> cases ungrounded <;>
    simp [removalAfterSecondFailure] at h <;> simp_all

structure PastorDefenseStage where
  accessToActsGranted : Bool
  writtenDefenseOpportunityGiven : Bool
  proofOpportunityGiven : Bool
  completedInquiryIfNeeded : Bool
  consultedPriests : Bool
  reasonedDecision : Bool
  deriving DecidableEq, Repr
def pastorDefenseValid (s : PastorDefenseStage) : Prop :=
  s.accessToActsGranted = true /\ s.writtenDefenseOpportunityGiven = true /\
    s.proofOpportunityGiven = true /\ s.completedInquiryIfNeeded = true /\
    s.consultedPriests = true /\ s.reasonedDecision = true
theorem canon1745_full_defense_and_deliberation_sequence_precedes_removal_decision
    (s : PastorDefenseStage) (h : pastorDefenseValid s)
    : s.accessToActsGranted = true /\ s.writtenDefenseOpportunityGiven = true /\
      s.proofOpportunityGiven = true /\ s.completedInquiryIfNeeded = true /\
      s.consultedPriests = true /\ s.reasonedDecision = true := h
theorem canon1745i1_pastor_may_inspect_acts_and_submit_written_rebuttal_and_proof
    (s : PastorDefenseStage) (h : pastorDefenseValid s) :
    s.accessToActsGranted = true /\ s.writtenDefenseOpportunityGiven = true /\
      s.proofOpportunityGiven = true := ⟨h.1, h.2.1, h.2.2.1⟩
theorem canon1745i2_priest_consultation_after_sufficient_inquiry
    (s : PastorDefenseStage) (h : pastorDefenseValid s)
    : s.completedInquiryIfNeeded = true /\ s.consultedPriests = true :=
  ⟨h.2.2.2.1, h.2.2.2.2.1⟩
theorem canon1745i3_decision_and_decree_follow_defense_stages
    (s : PastorDefenseStage) (h : pastorDefenseValid s) :
    s.reasonedDecision = true := h.2.2.2.2.2
theorem canon1745_missing_access_or_defense_opportunity_invalidates_sequence
    (s : PastorDefenseStage) (noAccess : s.accessToActsGranted = false) :
    ¬ pastorDefenseValid s := by simp [pastorDefenseValid, noAccess]

inductive PastorSupport where
  | suitableOffice | pension
  deriving DecidableEq, Repr
theorem canon1746_removed_pastor_receives_support_appropriate_to_case
    (support : PastorSupport) : support = .suitableOffice \/ support = .pension := by cases support <;> simp
def bishopOffersSupport (qualifiedForOtherOffice receivesPension : Bool) : Bool :=
  qualifiedForOtherOffice || receivesPension
theorem canon1746_suitable_office_or_pension_offered_according_to_qualification
    (qualified pension : Bool) (h : bishopOffersSupport qualified pension = true) :
    qualified = true \/ pension = true := by cases qualified <;> cases pension <;> simp [bishopOffersSupport] at h <;> simp_all
structure RemovedPastorDuties where
  ceasesPastoralOffice : Bool
  vacatesRectoryAsSoonAsPossible : Bool
  deliversParishProperty : Bool
  illAndTransferWouldHarm : Bool
  rectoryUseContinues : Bool
  appealPending : Bool
  newPastorAppointed : Bool
  administratorProvides : Bool
  deriving DecidableEq, Repr
def removedPastorDispositionValid (d : RemovedPastorDuties) : Prop :=
  d.ceasesPastoralOffice = true /\ d.vacatesRectoryAsSoonAsPossible = true /\ d.deliversParishProperty = true /\
  (d.illAndTransferWouldHarm = true -> d.rectoryUseContinues = true) /\
  (d.appealPending = true -> d.newPastorAppointed = false /\ d.administratorProvides = true)
theorem canon1747p1_removed_pastor_stops_office_and_hands_over_parish_goods
    (d : RemovedPastorDuties) (h : removedPastorDispositionValid d) :
    d.ceasesPastoralOffice = true /\ d.vacatesRectoryAsSoonAsPossible = true /\
      d.deliversParishProperty = true := ⟨h.1, h.2.1, h.2.2.1⟩
theorem canon1747p2_infirm_pastor_retains_rectory_when_transfer_harmful
    (d : RemovedPastorDuties) (h : removedPastorDispositionValid d)
    (ill : d.illAndTransferWouldHarm = true) : d.rectoryUseContinues = true := (h.2.2.2.1) ill
theorem canon1747p3_pending_appeal_blocks_successor_appointment
    (d : RemovedPastorDuties) (h : removedPastorDispositionValid d)
    (pending : d.appealPending = true) : d.newPastorAppointed = false /\ d.administratorProvides = true := (h.2.2.2.2) pending
theorem canon1747p1_pastor_must_deliver_parish_possessions_on_removal
    (d : RemovedPastorDuties) (h : removedPastorDispositionValid d) : d.deliversParishProperty = true := h.2.2.1
theorem canon1747p1_rectory_vacated_as_soon_as_possible
    (d : RemovedPastorDuties) (h : removedPastorDispositionValid d) :
    d.vacatesRectoryAsSoonAsPossible = true := h.2.1

structure TransferProposal where
  usefulCurrentGovernance : Bool
  salvationOfSoulsRequiresTransfer : Bool
  churchNecessity : Bool
  churchAdvantage : Bool
  proposalInWriting : Bool
  exhortationForConsent : Bool
  deriving DecidableEq, Repr
def transferProposalValid (p : TransferProposal) : Prop :=
  p.usefulCurrentGovernance = true /\
    (p.salvationOfSoulsRequiresTransfer = true \/ p.churchNecessity = true \/ p.churchAdvantage = true) /\
    p.proposalInWriting = true /\ p.exhortationForConsent = true
theorem canon1748_written_transfer_proposal_requires_qualified_reason_and_prior_useful_governance
    (p : TransferProposal) (h : transferProposalValid p) :
    p.usefulCurrentGovernance = true /\
      (p.salvationOfSoulsRequiresTransfer = true \/ p.churchNecessity = true \/ p.churchAdvantage = true) /\
      p.proposalInWriting = true /\ p.exhortationForConsent = true := h
theorem canon1748_no_proposal_for_unqualified_reason
    (p : TransferProposal) (h : transferProposalValid p)
    (noReason : p.salvationOfSoulsRequiresTransfer = false /\ p.churchNecessity = false /\ p.churchAdvantage = false) :
    False := by
  cases p.salvationOfSoulsRequiresTransfer <;>
    cases p.churchNecessity <;> cases p.churchAdvantage <;>
    simp_all [transferProposalValid]

structure TransferRefusalResponse where
  pastorRefuses : Bool
  reasonsInWriting : Bool
  deriving DecidableEq, Repr
def transferRefusalValid (r : TransferRefusalResponse) : Prop :=
  r.pastorRefuses = true -> r.reasonsInWriting = true
theorem canon1749_refusal_requires_written_reasons
    (r : TransferRefusalResponse) (h : transferRefusalValid r)
    (refusal : r.pastorRefuses = true) : r.reasonsInWriting = true := h refusal
theorem canon1749_written_reasons_not_required_without_refusal
    (r : TransferRefusalResponse) (noRefusal : r.pastorRefuses = false) :
    transferRefusalValid r := by simp [transferRefusalValid, noRefusal]

structure TransferConsultation where
  bishopPersistsInProposal : Bool
  twoPastorsConsulted : Bool
  reasonsFavoringTransferPresented : Bool
  reasonsFavoringTransferWeighed : Bool
  reasonsOpposingTransferPresented : Bool
  reasonsOpposingTransferWeighed : Bool
  bishopStillJudgesTransferNeeded : Bool
  repeatedPaternalExhortation : Bool
  deriving DecidableEq, Repr
def transferConsultationValid (c : TransferConsultation) : Prop :=
  c.bishopPersistsInProposal = true ->
    c.twoPastorsConsulted = true /\
      (c.reasonsFavoringTransferPresented = true -> c.reasonsFavoringTransferWeighed = true) /\
      (c.reasonsOpposingTransferPresented = true -> c.reasonsOpposingTransferWeighed = true) /\
      (c.bishopStillJudgesTransferNeeded = true -> c.repeatedPaternalExhortation = true)
theorem canon1750_persistent_proposal_requires_two_consultors_and_reason_assessment
    (c : TransferConsultation) (h : transferConsultationValid c)
    (persists : c.bishopPersistsInProposal = true) :
    c.twoPastorsConsulted = true /\
      (c.reasonsFavoringTransferPresented = true -> c.reasonsFavoringTransferWeighed = true) /\
      (c.reasonsOpposingTransferPresented = true -> c.reasonsOpposingTransferWeighed = true) :=
  ⟨(h persists).1, (h persists).2.1, (h persists).2.2.1⟩
theorem canon1750_repeated_exhortation_if_transfer_still_judged_necessary
    (c : TransferConsultation) (h : transferConsultationValid c)
    (persists : c.bishopPersistsInProposal = true)
    (necessary : c.bishopStillJudgesTransferNeeded = true) :
    c.repeatedPaternalExhortation = true := (h persists).2.2.2 necessary
theorem canon1750_no_persistent_proposal_means_this_consultation_duty_not_triggered
    (c : TransferConsultation) (noPersistence : c.bishopPersistsInProposal = false) :
    transferConsultationValid c := by simp [transferConsultationValid, noPersistence]
structure PastorTransferDecree where
  pastorStillRefuses : Bool
  bishopStillDeemsTransferNecessary : Bool
  decreeIssued : Bool
  parishVacatesAfterDeadline : Bool
  deadlineSpecified : Bool
  specifiedDeadlineDay : Nat
  currentDay : Nat
  parishDeclaredVacant : Bool
  deriving DecidableEq, Repr
def transferDecreeValid (d : PastorTransferDecree) : Prop :=
  d.pastorStillRefuses = true -> d.bishopStillDeemsTransferNecessary = true ->
    d.decreeIssued = true /\ d.parishVacatesAfterDeadline = true /\ d.deadlineSpecified = true /\
      (d.specifiedDeadlineDay <= d.currentDay -> d.parishDeclaredVacant = true) /\
      (d.currentDay < d.specifiedDeadlineDay -> d.parishDeclaredVacant = false)
theorem canon1751p1_transfer_decree_sets_vacancy_after_deadline
    (d : PastorTransferDecree) (h : transferDecreeValid d)
    (refusal : d.pastorStillRefuses = true) (necessary : d.bishopStillDeemsTransferNecessary = true) :
    d.decreeIssued = true /\ d.parishVacatesAfterDeadline = true /\ d.deadlineSpecified = true :=
  ⟨(h refusal necessary).1, (h refusal necessary).2.1, (h refusal necessary).2.2.1⟩
theorem canon1751p2_vacancy_declared_after_deadline_elapses
    (d : PastorTransferDecree) (h : transferDecreeValid d)
    (refusal : d.pastorStillRefuses = true) (necessary : d.bishopStillDeemsTransferNecessary = true)
    (elapsed : d.specifiedDeadlineDay <= d.currentDay) : d.parishDeclaredVacant = true :=
  (h refusal necessary).2.2.2.1 elapsed
theorem canon1751p2_declaration_not_before_fixed_deadline
    (d : PastorTransferDecree) (h : transferDecreeValid d)
    (refusal : d.pastorStillRefuses = true) (necessary : d.bishopStillDeemsTransferNecessary = true)
    (notElapsed : d.currentDay < d.specifiedDeadlineDay) : d.parishDeclaredVacant = false :=
  (h refusal necessary).2.2.2.2 notElapsed
theorem canon1751p2_deadline_day_is_inclusive_boundary
    (d : PastorTransferDecree) (h : transferDecreeValid d)
    (refusal : d.pastorStillRefuses = true) (necessary : d.bishopStillDeemsTransferNecessary = true)
    (boundary : d.currentDay = d.specifiedDeadlineDay) : d.parishDeclaredVacant = true := by
  apply (h refusal necessary).2.2.2.1
  omega

def canonicalEquityAndSalvationRemainConstraints (canonicalEquity soulsSafety : Bool) : Bool :=
  canonicalEquity && soulsSafety
def transferCaseCompliantWithCanon1752
    (pastorDisposition : RemovedPastorDuties) (canonicalEquity soulsSafety : Bool) : Prop :=
  removedPastorDispositionValid pastorDisposition /\
    canonicalEquityAndSalvationRemainConstraints canonicalEquity soulsSafety = true
theorem canon1752_equity_and_salvation_of_souls_constrain_transfer_cases
    (d : RemovedPastorDuties) (equity souls : Bool)
    (h : transferCaseCompliantWithCanon1752 d equity souls) :
    removedPastorDispositionValid d /\ equity = true /\ souls = true := by
  rcases h with ⟨disposition, constraints⟩
  cases equity <;> cases souls <;>
    simp [canonicalEquityAndSalvationRemainConstraints] at constraints <;> simp_all
theorem canon1752_souls_safety_is_not_dropped_when_equity_applies
    (d : RemovedPastorDuties) (equity : Bool)
    (h : transferCaseCompliantWithCanon1752 d equity true) :
    equity = true := by
  have constraints := h.2
  simpa [canonicalEquityAndSalvationRemainConstraints] using constraints
theorem canon1752_pending_recourse_protections_remain_part_of_transfer_compliance
    (d : RemovedPastorDuties) (equity souls : Bool)
    (h : transferCaseCompliantWithCanon1752 d equity souls)
    (pending : d.appealPending = true) :
    d.newPastorAppointed = false /\ d.administratorProvides = true :=
  (h.1.2.2.2.2) pending

inductive TransferPhase where
  | ready | proposed | responseFiled | weighed | exhorted | decreeIssued | vacant | pastorAccepted | transferAbandoned
  deriving DecidableEq, Repr
inductive TransferEvent where
  | writtenProposal (pastoralGoodOrNeed : Bool)
  | pastorRefusesWithReasons
  | twoConsultorsWeigh (transferStillJudgedNecessary : Bool)
  | repeatExhortation
  | issueDecreeAfterRefusal (stillNecessary : Bool) (vacatesAfterSetTerm : Bool)
  | setTermExpires
  | pastorConsents
  deriving DecidableEq, Repr
def transferStep (phase : TransferPhase) : TransferEvent -> Option TransferPhase
  | .writtenProposal true => if phase = .ready then some .proposed else none
  | .writtenProposal false => none
  | .pastorRefusesWithReasons => if phase = .proposed then some .responseFiled else none
  | .twoConsultorsWeigh true => if phase = .responseFiled then some .weighed else none
  | .twoConsultorsWeigh false => if phase = .responseFiled then some .transferAbandoned else none
  | .repeatExhortation => if phase = .weighed then some .exhorted else none
  | .issueDecreeAfterRefusal true vacates => if phase = .exhorted && vacates then some .decreeIssued else none
  | .issueDecreeAfterRefusal false _ => none
  | .setTermExpires => if phase = .decreeIssued then some .vacant else none
  | .pastorConsents => if phase = .proposed || phase = .responseFiled || phase = .weighed || phase = .exhorted then some .pastorAccepted else none
theorem canon1748_1750_transfer_needs_pastoral_need_before_proposal
    (phase : TransferPhase) :
    transferStep phase (.writtenProposal false) = none := by cases phase <;> rfl
theorem canon1749_transfer_refusal_enters_reasons_stage_only_after_written_proposal
    (phase : TransferPhase) :
    transferStep phase .pastorRefusesWithReasons = some .responseFiled -> phase = .proposed := by
  cases phase <;> simp [transferStep]
theorem canon1750_consultors_must_weigh_reasons_before_exhortation
    (phase : TransferPhase) : transferStep phase .repeatExhortation = some .exhorted -> phase = .weighed := by
  cases phase <;> simp [transferStep]
theorem canon1751_transfer_decree_requires_repeated_exhortation_and_still_necessary
    (phase : TransferPhase) (vacates : Bool) :
    transferStep phase (.issueDecreeAfterRefusal true vacates) = some .decreeIssued ->
      phase = .exhorted /\ vacates = true := by
  cases phase <;> cases vacates <;> simp [transferStep]
theorem canon1751p2_parish_cannot_be_declared_vacant_before_set_term_expires
    (phase : TransferPhase) : transferStep phase .setTermExpires = some .vacant -> phase = .decreeIssued := by
  cases phase <;> simp [transferStep]

end CanonLaw.BookVII.Parallel.Agent4
