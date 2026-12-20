import CanonLaw.BookVII.ProceduralRules
import CanonLaw.BookVII.Canon1428
import CanonLaw.Stage4.PenalLaw
import CanonLaw.Core.Acts

/-! Source-relative supplement for the 21 penal-procedure witnesses transferred
from Agent 4. Facts (such as prudence, a consent, proof of innocence, or an
appeal) are explicit inputs; no Lean predicate decides whether those facts are
true in an actual cause. -/

namespace CanonLaw.BookVII.Parallel.Agent2Supplement

open CanonLaw.BookVII.ProceduralRules

/-! ### Preliminary inquiry and ordinary's decrees -/

/-- c.1717 §2: a preliminary inquiry's information must be handled under a
reputation-protecting constraint. The model distinguishes investigation from
authorization to disclose its material. -/
def investigationDisclosurePermitted (investigationExists reputationProtected : Bool) : Bool :=
  !investigationExists || reputationProtected

theorem canon1717p2_investigation_with_unprotected_disclosure_is_barred
    (investigationExists : Bool) :
    investigationDisclosurePermitted investigationExists false = !investigationExists := by
  cases investigationExists <;> rfl

theorem canon1717p2_active_investigation_requires_reputation_protection
    (safeguard : Bool)
    (h : investigationDisclosurePermitted true safeguard = true) : safeguard = true := by
  simpa [investigationDisclosurePermitted] using h

/-- c.1717 §3: the investigator has auditor powers and duties, but is
disqualified from judging the same matter if it later proceeds judicially. -/
structure InvestigationRole where
  investigator : Bool
  auditorPowersAndDuties : Bool
  laterJudicialProcess : Bool
  sameMatter : Bool
  deriving DecidableEq, Repr

def investigatorMayJudge (r : InvestigationRole) : Bool :=
  ! (r.investigator && r.laterJudicialProcess && r.sameMatter)

theorem canon1717p3_same_investigator_cannot_judge_later_same_case
    (powers : Bool) :
    investigatorMayJudge ⟨true, powers, true, true⟩ = false := by
  cases powers <;> rfl

theorem canon1717p3_unrelated_or_nonjudicial_matter_not_barred
    (later : Bool) :
    investigatorMayJudge ⟨true, true, later, false⟩ = true := by
  cases later <;> rfl

/-- c.1717 §3 inherits the c.1428 auditor's proof-collection competence,
which remains bounded by the judge's mandate. -/
def investigatorMayCollectEvidence (isInvestigator judgeMandate : Bool) : Bool :=
  CanonLaw.BookVII.Canon1428.auditorProofCollectionCompetence isInvestigator judgeMandate

theorem canon1717p3_investigator_evidence_collection_remains_within_auditor_mandate
    (investigator : Bool) :
    investigatorMayCollectEvidence investigator false = false := by
  exact CanonLaw.BookVII.Canon1428.auditorProofCollectionCompetence_blocked investigator

/-- c.1718 §2: changed evidence calls for revision only where the ordinary
judges a different determination appropriate; otherwise retain the prior
decision. -/
inductive PriorDecision where
  | judicialProcess | penalDecree | noProceeding
  deriving DecidableEq, Repr

inductive DecisionUpdate where
  | retain | revokeOrChange
  deriving DecidableEq, Repr

def updatePenalDecision (newElementsIndicateDifferentDecision : Bool) : DecisionUpdate :=
  if newElementsIndicateDifferentDecision then .revokeOrChange else .retain

theorem canon1718p2_new_elements_call_for_revoke_or_change :
    updatePenalDecision true = .revokeOrChange := by rfl

theorem canon1718p2_no_different_decision_indicated_retains_decree :
    updatePenalDecision false = .retain := by rfl

/-- c.1718 §3: consultation is required exactly when the ordinary prudently
judges it useful, and consists of two judges or other legal experts. -/
def consultationCountSufficient (judges experts : Nat) : Bool :=
  decide (judges + experts ≥ 2)

def c1718ConsultationRequired (ordinaryDecree prudent : Bool) (judges experts : Nat) : Bool :=
  ordinaryDecree && prudent && consultationCountSufficient judges experts

theorem canon1718p3_prudent_decree_requires_two_qualified_consultees
    (judges experts : Nat)
    (h : c1718ConsultationRequired true true judges experts = true) :
    2 ≤ judges + experts := by
  simp [c1718ConsultationRequired, consultationCountSufficient] at h
  exact h

theorem canon1718p3_one_consultee_is_insufficient :
    c1718ConsultationRequired true true 1 0 = false := by rfl

/-- c.1718 §4: equitable damages settlement is considered before the route
decision and is available only with all parties' consent. -/
def equitableSettlementAvailable (beforeRouteDecision allPartiesConsent : Bool) : Bool :=
  beforeRouteDecision && allPartiesConsent

theorem canon1718p4_equitable_settlement_requires_prior_timing_and_consent
    (timely consent : Bool)
    (h : equitableSettlementAvailable timely consent = true) : timely = true ∧ consent = true := by
  cases timely <;> cases consent <;> simp [equitableSettlementAvailable] at h ⊢

theorem canon1718p4_no_consent_blocks_equitable_settlement
    (timely : Bool) : equitableSettlementAvailable timely false = false := by
  cases timely <;> rfl

/-! ### Judicial penal proceedings -/

/-- c.1721 §2: before the higher penal tribunal, the justice promoter
constituted at that tribunal—not the lower tribunal's promoter—acts as
petitioner. -/
inductive PromoterSeat where
  | lowerTribunal | higherTribunal | none
  deriving DecidableEq, Repr

def higherPenalPetitionerValid (higherTribunal : Bool) (seat : PromoterSeat) : Bool :=
  !higherTribunal || seat == .higherTribunal

theorem canon1721p2_higher_tribunal_requires_its_own_promoter :
    higherPenalPetitionerValid true .higherTribunal = true := by rfl

theorem canon1721p2_lower_promoter_cannot_petition_at_higher_tribunal :
    higherPenalPetitionerValid true .lowerTribunal = false := by rfl

/-- c.1723 §1: citation must invite appointment of counsel within a period set
by the judge. This distinguishes a valid invitation from proof that counsel
has already been appointed. -/
structure AdvocateInvitation where
  accusedCited : Bool
  invitedToAppoint : Bool
  judgeSetDeadline : Bool
  canon1481RightApplies : Bool
  deriving DecidableEq, Repr

def validAdvocateInvitation (i : AdvocateInvitation) : Bool :=
  i.accusedCited && i.invitedToAppoint && i.judgeSetDeadline && i.canon1481RightApplies

theorem canon1723p1_invitation_requires_citation_invitation_and_fixed_deadline
    (cited invited deadline : Bool)
    (h : validAdvocateInvitation ⟨cited, invited, deadline, true⟩ = true) :
    cited = true ∧ invited = true ∧ deadline = true := by
  cases cited <;> cases invited <;> cases deadline <;>
    simp [validAdvocateInvitation] at h ⊢

theorem canon1723p1_no_judge_set_period_invalidates_invitation
    (cited invited right : Bool) :
    validAdvocateInvitation ⟨cited, invited, false, right⟩ = false := by
  cases cited <;> cases invited <;> cases right <;> rfl

/-- cc.1724 §§1–2: promoter renunciation needs the ordinary's mandate or
consent, plus accused acceptance unless the accused was declared absent. -/
structure PenalRenunciation where
  promoterActs : Bool
  ordinaryMandatesOrConsents : Bool
  accusedAccepts : Bool
  accusedDeclaredAbsent : Bool
  deriving DecidableEq, Repr

def validPenalRenunciation (r : PenalRenunciation) : Bool :=
  r.promoterActs && r.ordinaryMandatesOrConsents &&
    (r.accusedAccepts || r.accusedDeclaredAbsent)

theorem canon1724p1_promoter_renunciation_requires_ordinary_authority
    (p mandate accepts absent : Bool)
    (h : validPenalRenunciation ⟨p, mandate, accepts, absent⟩ = true) :
    mandate = true := by
  cases p <;> cases mandate <;> cases accepts <;> cases absent <;>
    simp [validPenalRenunciation] at h ⊢

theorem canon1724p2_renunciation_requires_acceptance_unless_accused_absent
    (p mandate accepts absent : Bool)
    (h : validPenalRenunciation ⟨p, mandate, accepts, absent⟩ = true) :
    accepts = true ∨ absent = true := by
  cases p <;> cases mandate <;> cases accepts <;> cases absent <;>
    simp [validPenalRenunciation] at h ⊢

theorem canon1724p2_silent_accused_cannot_be_treated_as_accepting
    (p mandate : Bool) : validPenalRenunciation ⟨p, mandate, false, false⟩ = false := by
  cases p <;> cases mandate <;> rfl

/-- c.1725: written or oral cause discussion must preserve the accused's last
submission, personally or through advocate/procurator. -/
inductive FinalDefenseSpeaker where
  | accused | advocate | procurator | promoter | judge
  deriving DecidableEq, Repr

inductive CauseDiscussionMode where
  | written | oral
  deriving DecidableEq, Repr

def accusedSpeaksLast (speaker : FinalDefenseSpeaker) : Bool :=
  match speaker with
  | .accused | .advocate | .procurator => true
  | .promoter | .judge => false

def lastSubmissionPermitted (mode : CauseDiscussionMode) (speaker : FinalDefenseSpeaker) : Bool :=
  match mode with
  | .written | .oral => accusedSpeaksLast speaker

theorem canon1725_accused_or_defense_counsel_may_submit_last
    (speaker : FinalDefenseSpeaker)
    (h : accusedSpeaksLast speaker = true) :
    speaker = .accused ∨ speaker = .advocate ∨ speaker = .procurator := by
  cases speaker <;> simp [accusedSpeaksLast] at h ⊢

theorem canon1725_promoter_last_word_violates_defense_right :
    accusedSpeaksLast .promoter = false := by rfl

theorem canon1725_written_and_oral_discussion_preserve_same_last_word_right
    (speaker : FinalDefenseSpeaker)
    (h : lastSubmissionPermitted .written speaker = true) :
    lastSubmissionPermitted .oral speaker = true := by
  cases speaker <;> simp [lastSubmissionPermitted, accusedSpeaksLast] at h ⊢

/-- c.1726: evident proof the accused did not commit the delict entails a
judicial declaration of non-perpetration and acquittal even if penal action
has expired. Expiration by itself does not establish factual innocence. -/
inductive PenalDisposition where
  | continue | acquitForNonPerpetration | terminateForExtinction
  deriving DecidableEq, Repr

def dispositionAtEvidence (evidentlyNotPerpetrated actionExtinguished : Bool) : PenalDisposition :=
  if evidentlyNotPerpetrated then .acquitForNonPerpetration
  else if actionExtinguished then .terminateForExtinction
  else .continue

theorem canon1726_evident_nonperpetration_requires_acquittal_even_if_action_expired :
    dispositionAtEvidence true true = .acquitForNonPerpetration := by rfl

theorem canon1726_extinction_without_innocence_does_not_assert_nonperpetration :
    dispositionAtEvidence false true = .terminateForExtinction := by rfl

/-- c.1727 §1: the accused's appellate standing includes acquittal/dismissal
based solely on facultative penalty or judicial mitigation discretion. -/
inductive AcquittalReason where
  | innocence | facultativePenalty | judicialMitigation | other
  deriving DecidableEq, Repr

def accusedMayAppeal (reason : AcquittalReason) : Bool :=
  match reason with
  | .innocence | .facultativePenalty | .judicialMitigation => true
  | .other => false

theorem canon1727p1_facultative_or_mitigated_penalty_dismissal_remains_appealable :
    accusedMayAppeal .facultativePenalty && accusedMayAppeal .judicialMitigation = true := by rfl

theorem canon1727p1_appeal_right_not_limited_to_convictions :
    accusedMayAppeal .innocence = true := by rfl

/-- c.1727 §2: promoter appeal route is available when either scandal repair
or restoration of justice is insufficient. -/
def promoterMayAppeal (scandalRepairInsufficient justiceRestorationInsufficient : Bool) : Bool :=
  scandalRepairInsufficient || justiceRestorationInsufficient

theorem canon1727p2_either_unsatisfied_public_interest_ground_allows_appeal
    (scandal justice : Bool)
    (h : promoterMayAppeal scandal justice = true) : scandal = true ∨ justice = true := by
  cases scandal <;> cases justice <;> simp [promoterMayAppeal] at h ⊢

theorem canon1727p2_sufficient_repair_and_restoration_do_not_trigger_this_ground :
    promoterMayAppeal false false = false := by rfl

/-- c.1728 §1: general and ordinary contentious norms apply residually unless
the nature of the penal cause obstructs them; title-specific and public-good
special rules remain controlling. -/
structure PenalNormContext where
  specialTitleRule : Bool
  publicGoodSpecialRule : Bool
  natureObstructsGeneralRule : Bool
  generalNormAvailable : Bool
  deriving DecidableEq, Repr

def generalNormApplies (c : PenalNormContext) : Bool :=
  c.generalNormAvailable && !c.natureObstructsGeneralRule

def specialRuleControls (c : PenalNormContext) : Bool :=
  c.specialTitleRule || c.publicGoodSpecialRule

/-- An extrajudicial route imports the Book VI c.1342 safeguards; a judicial
route is not governed by the extrajudicial decree gate. -/
def selectedPenalRouteCompliesWithCanon1342
    (route : CanonLaw.Stage4.PenalLaw.PenalProcedureRoute)
    (p : CanonLaw.Stage4.PenalLaw.DecreePenaltyPrerequisitesByCanon1342) : Prop :=
  match route with
  | .judicial => True
  | .extrajudicial => CanonLaw.Stage4.PenalLaw.DecreeMayImposeOrDeclarePenaltyByCanon1342 p

theorem canon1728p1_extrajudicial_route_inherits_canon1342_defense_and_certainty_safeguards
    (p : CanonLaw.Stage4.PenalLaw.DecreePenaltyPrerequisitesByCanon1342)
    (canon1728Proceeding canon1342Proceeding : CanonLaw.Ontology.EventId)
    (sameProceeding : canon1728Proceeding = canon1342Proceeding)
    (sameReviewProceeding : canon1342Proceeding = p.proceedingIdentity)
    (routeOK : selectedPenalRouteCompliesWithCanon1342 .extrajudicial p) :
    canon1728Proceeding = p.proceedingIdentity ∧
      CanonLaw.Stage4.PenalLaw.DecreeProcedureObservedByCanon1342p1 p ∧
      p.decreeIssuerHasMoralCertainty = true := by
  exact ⟨sameProceeding.trans sameReviewProceeding, routeOK.2.1, routeOK.2.2.1⟩

theorem canon1728p1_nature_obstruction_blocks_residual_general_norm
    (title publicGood available : Bool) :
    generalNormApplies ⟨title, publicGood, true, available⟩ = false := by
  cases title <;> cases publicGood <;> cases available <;> rfl

theorem canon1728p1_special_norms_are_retained_alongside_residual_rules
    (c : PenalNormContext)
    (h : specialRuleControls c = true) :
    c.specialTitleRule = true ∨ c.publicGoodSpecialRule = true := by
  simpa [specialRuleControls] using h

/-- c.1728 §2: the accused cannot be compelled to confess, nor placed under
oath in the penal proceeding. -/
structure AccusedExamination where
  compelledToConfess : Bool
  swornToTellTruth : Bool
  deriving DecidableEq, Repr

def accusedExaminationLawful (e : AccusedExamination) : Bool :=
  !e.compelledToConfess && !e.swornToTellTruth

theorem canon1728p2_compulsion_or_oath_invalidates_accused_examination
    (sworn : Bool) : accusedExaminationLawful ⟨true, sworn⟩ = false := by
  cases sworn <;> rfl

theorem canon1728p2_voluntary_unsworn_response_is_not_barred :
    accusedExaminationLawful ⟨false, false⟩ = true := by rfl

/-! ### Injured party, damage claim, and appeals -/

/-- cc.1729 §1 and 1596: injured party's damages claim joins the penal
proceeding only when personal damage, a claim against the accused, and the
procedurally required intervention are all present. -/
structure PenalDamagesAction where
  injuredParty : Bool
  personallyInjuredByDelict : Bool
  claimAgainstAccused : Bool
  interventionBeforeConclusion : Bool
  hasInterventionRight : Bool
  deriving DecidableEq, Repr

def damagesActionJoinable (a : PenalDamagesAction) : Bool :=
  a.injuredParty && a.personallyInjuredByDelict && a.claimAgainstAccused &&
    thirdPartyInterventionValid a.interventionBeforeConclusion a.hasInterventionRight

theorem canon1729p1_joining_damages_requires_personal_injury_and_proper_intervention
    (a : PenalDamagesAction)
    (h : damagesActionJoinable a = true) :
    a.personallyInjuredByDelict = true ∧ a.interventionBeforeConclusion = true ∧
      a.hasInterventionRight = true := by
  rcases a with ⟨party, injury, claim, beforeConclusion, right⟩
  simp [damagesActionJoinable, thirdPartyInterventionValid] at h
  exact ⟨h.1.1.2, h.2.1, h.2.2⟩

theorem canon1729p1_no_personal_injury_no_joined_damages_action
    (party accused intervention : Bool) :
    damagesActionJoinable ⟨party, false, accused, intervention, true⟩ = false := by
  cases party <;> cases accused <;> cases intervention <;> rfl

/-- c.1729 §2: injury-party intervention to seek damages closes after the
first grade of the penal trial. -/
inductive PenalTrialGrade where
  | first | appeal | later
  deriving DecidableEq, Repr

def validPenalRenunciationAtGrade (_grade : PenalTrialGrade) (r : PenalRenunciation) : Bool :=
  validPenalRenunciation r

theorem canon1724p1_renunciation_available_at_each_trial_grade
    (grade : PenalTrialGrade) (r : PenalRenunciation)
    (valid : validPenalRenunciation r = true) :
    validPenalRenunciationAtGrade grade r = true := by
  simpa [validPenalRenunciationAtGrade] using valid

def damagesInterventionAllowed (grade : PenalTrialGrade) : Bool :=
  match grade with
  | .first => true
  | .appeal | .later => false

theorem canon1729p2_damages_intervention_expires_after_first_grade
    (grade : PenalTrialGrade)
    (h : damagesInterventionAllowed grade = true) : grade = .first := by
  cases grade <;> simp [damagesInterventionAllowed] at h ⊢

theorem canon1729p2_appeal_grade_intervention_is_too_late :
    damagesInterventionAllowed .appeal = false := by rfl

/-- c.1729 §3: damages appeal follows cc.1628–1640 independently of the
availability of a penal appeal; concurrent appeals are consolidated. -/
inductive DamageAppealRoute where
  | none | damagesOnly | penalOnly | consolidated
  deriving DecidableEq, Repr

def damageAppealRoute (damagesAppeal penalAppeal : Bool) : DamageAppealRoute :=
  match damagesAppeal, penalAppeal with
  | false, false => .none
  | true, false => .damagesOnly
  | false, true => .penalOnly
  | true, true => .consolidated

theorem canon1729p3_damage_appeal_survives_penal_appeal_bar :
    damageAppealRoute true false = .damagesOnly := by rfl

theorem canon1729p3_both_appeals_use_one_appellate_cause :
    damageAppealRoute true true = .consolidated := by rfl

/-- c.1730 §1: only to avoid excessive penal-trial delay may the judge defer
the damages cause, and such deferral waits for the definitive penal sentence. -/
def damagesDeferralAvailable (excessiveDelayAvoidance : Bool) (awaitDefinitivePenalSentence : Bool) : Bool :=
  excessiveDelayAvoidance && awaitDefinitivePenalSentence

theorem canon1730p1_deferral_requires_excessive_delay_avoidance_and_definitive_sentence
    (delay final : Bool)
    (h : damagesDeferralAvailable delay final = true) : delay = true ∧ final = true := by
  cases delay <;> cases final <;> simp [damagesDeferralAvailable] at h ⊢

theorem canon1730p1_no_excessive_delay_basis_no_deferral :
    damagesDeferralAvailable false true = false := by rfl

/-- c.1730 §2: once the penal sentence is rendered after deferral, the judge
must decide damages despite a still-pending penal challenge and despite
acquittal on a ground that leaves the reparation obligation intact. -/
structure DeferredDamagesCause where
  damagesWereDeferred : Bool
  penalSentenceRendered : Bool
  penalChallengePending : Bool
  acquittalGroundLeavesReparationDuty : Bool
  deriving DecidableEq, Repr

def mustAdjudicateDeferredDamages (c : DeferredDamagesCause) : Bool :=
  c.damagesWereDeferred && c.penalSentenceRendered

theorem canon1730p2_pending_penal_challenge_does_not_stay_deferred_damages
    (deferred : Bool)
    : mustAdjudicateDeferredDamages ⟨deferred, true, true, false⟩ = deferred := by
  cases deferred <;> rfl

theorem canon1730p2_nonexculpatory_acquittal_does_not_end_damages_duty
    (challenge : Bool)
    : mustAdjudicateDeferredDamages ⟨true, true, challenge, true⟩ = true := by
  cases challenge <;> rfl

/-- c.1731: a final penal judgment does not create the injured party's civil
right unless the injured party intervened under c.1729. -/
def penalJudgmentEstablishesInjuredPartyRight (penalSentenceFinal injuredPartyIntervened : Bool) : Bool :=
  penalSentenceFinal && injuredPartyIntervened

theorem canon1731_res_judicata_without_injured_party_intervention_creates_no_right
    (final : Bool) :
    penalJudgmentEstablishesInjuredPartyRight final false = false := by
  cases final <;> rfl

theorem canon1731_final_penal_judgment_alone_is_not_a_damages_award :
    penalJudgmentEstablishesInjuredPartyRight true false = false := by rfl

/-! ### Oral contentious process and execution supplements -/

/-- c.1654 §1: the executor applies the sentence according to its ordinary
verbal sense unless the sentence itself delegates interpretive discretion. -/
inductive ExecutorReading where
  | ordinaryVerbalSense | delegatedInterpretation
  deriving DecidableEq, Repr

def executorReading (sentenceDelegatesDiscretion : Bool) : ExecutorReading :=
  if sentenceDelegatesDiscretion then .delegatedInterpretation else .ordinaryVerbalSense

theorem canon1654p1_no_delegation_requires_ordinary_verbal_execution :
    executorReading false = .ordinaryVerbalSense := by rfl

theorem canon1654p1_express_delegation_changes_executor_reading :
    executorReading true = .delegatedInterpretation := by rfl

/-- c.1654 §2: execution exceptions concern manner or force, not merits; an
independently discovered nullity or manifest injustice suspends execution,
requires party notice, and sends the issue back to the issuing tribunal. -/
structure ExecutorException where
  concernsMannerOrForce : Bool
  concernsMerits : Bool
  nullityOrManifestInjusticeDiscovered : Bool
  deriving DecidableEq, Repr

def executorMayDecideException (e : ExecutorException) : Bool :=
  e.concernsMannerOrForce && !e.concernsMerits

inductive ExecutorResponse where
  | execute | abstainNotifyAndRefer
  deriving DecidableEq, Repr

def executorResponse (nullityOrManifestInjustice : Bool) : ExecutorResponse :=
  if nullityOrManifestInjustice then .abstainNotifyAndRefer else .execute

theorem canon1654p2_executor_cannot_decide_merits_exception
    (manner : Bool) : executorMayDecideException ⟨manner, true, false⟩ = false := by
  cases manner <;> rfl

theorem canon1654p2_discovered_nullity_requires_referral_not_execution :
    executorResponse true = .abstainNotifyAndRefer := by rfl

/-- c.1655 §1: a real action transfer is due immediately once res judicata
exists and the petitioner was awarded the specific thing. -/
def realThingTransferDue (realAction petitionerAwardedThing resJudicata : Bool) : Bool :=
  realAction && petitionerAwardedThing && resJudicata

theorem canon1655p1_transfer_requires_award_and_res_judicata
    (real awarded final : Bool)
    (h : realThingTransferDue real awarded final = true) :
    awarded = true ∧ final = true := by
  cases real <;> cases awarded <;> cases final <;> simp [realThingTransferDue] at h ⊢

theorem canon1655p1_no_res_judicata_no_immediate_transfer :
    realThingTransferDue true true false = false := by rfl

/-- c.1655 §2: personal performance deadlines are bounded below by fifteen
days and above by six months; the two bounds are represented separately so
calendar-month conversion is not fabricated. -/
structure PersonalExecutionTerm where
  daysAtLeast : Nat
  monthsAtMost : Nat
  deriving DecidableEq, Repr

def personalExecutionTermValid (t : PersonalExecutionTerm) : Prop :=
  15 ≤ t.daysAtLeast ∧ t.monthsAtMost ≤ 6

theorem canon1655p2_personal_execution_term_respects_both_statutory_bounds
    (t : PersonalExecutionTerm) (h : personalExecutionTermValid t) :
    15 ≤ t.daysAtLeast ∧ t.monthsAtMost ≤ 6 := h

theorem canon1655p2_fourteen_day_term_is_below_statutory_minimum :
    ¬ personalExecutionTermValid ⟨14, 6⟩ := by simp [personalExecutionTermValid]

theorem canon1655p2_seven_month_term_exceeds_statutory_maximum :
    ¬ personalExecutionTermValid ⟨15, 7⟩ := by simp [personalExecutionTermValid]

/-- cc.1656 §§1–2: oral procedure is available only when law does not exclude
the cause and no party requests ordinary procedure; using it outside either
condition invalidates judicial acts. -/
def oralProcedureEligible (lawPermits : Bool) (ordinaryRequested : Bool) : Bool :=
  lawPermits && !ordinaryRequested

def oralActsNull (oralUsed lawPermits ordinaryRequested : Bool) : Bool :=
  oralUsed && !oralProcedureEligible lawPermits ordinaryRequested

theorem canon1656p1_legal_permission_and_no_ordinary_request_are_both_required
    (lawPermits request : Bool)
    (h : oralProcedureEligible lawPermits request = true) :
    lawPermits = true ∧ request = false := by
  cases lawPermits <;> cases request <;> simp [oralProcedureEligible] at h ⊢

theorem canon1656p2_excluded_or_requested_case_makes_oral_acts_null
    (request : Bool) :
    oralActsNull true false request = true := by
  cases request <;> rfl

theorem canon1656p2_party_request_for_ordinary_process_makes_oral_acts_null
    (lawPermits : Bool) :
    oralActsNull true lawPermits true = true := by
  cases lawPermits <;> rfl

/-- c.1657: the oral contentious procedure at first grade is heard by one
judge; this model does not generalize the first-grade composition rule. -/
def oralFirstGradeCompositionValid (firstGrade : Bool) (judges : Nat) : Bool :=
  !firstGrade || decide (judges = 1)

theorem canon1657_first_grade_oral_process_has_exactly_one_judge :
    oralFirstGradeCompositionValid true 1 = true := by rfl

theorem canon1657_first_grade_oral_process_with_collegial_panel_fails :
    oralFirstGradeCompositionValid true 3 = false := by decide

/-- c.1658 §1 heading: oral libellus requirements supplement c.1504 rather
than replacing its required elements. -/
def oralLibellusValid (canon1504Elements : Bool) (addedOralRequirements : Bool) : Bool :=
  canon1504Elements && addedOralRequirements

theorem canon1658p1_oral_libellus_retains_canon1504_requirements
    (added : Bool) : oralLibellusValid false added = false := by
  cases added <;> rfl

/-- c.1658 §1 n.1: pleadings state the factual basis briefly, completely,
and clearly. -/
structure OralLibellusFacts where
  brief : Bool
  complete : Bool
  clear : Bool
  deriving DecidableEq, Repr

def oralFactsSufficient (f : OralLibellusFacts) : Bool := f.brief && f.complete && f.clear

theorem canon1658p1i1_facts_must_be_brief_complete_and_clear
    (f : OralLibellusFacts) (h : oralFactsSufficient f = true) :
    f.brief = true ∧ f.complete = true ∧ f.clear = true := by
  cases f <;> simp [oralFactsSufficient] at h ⊢ <;> exact ⟨h.1.1, h.1.2, h.2⟩

/-- c.1658 §1 n.2: unavailable proofs are identified so that the judge can
collect them immediately. -/
def unavailableProofImmediatelyCollectible (notPresentableNow identified : Bool) : Bool :=
  !notPresentableNow || identified

theorem canon1658p1i2_unavailable_proof_must_be_identified
    (identified : Bool)
    (h : unavailableProofImmediatelyCollectible true identified = true) : identified = true := by
  simpa [unavailableProofImmediatelyCollectible] using h

theorem canon1658p1i2_presentable_proof_needs_no_special_identification :
    unavailableProofImmediatelyCollectible false false = true := by rfl

/-- c.1658 §2: documents supporting the petition accompany the libellus in
at least an authentic copy. -/
def supportingDocumentAttachmentValid (supportingDocumentExists attachedAuthenticCopy : Bool) : Bool :=
  !supportingDocumentExists || attachedAuthenticCopy

theorem canon1658p2_existing_support_document_requires_authentic_copy
    (attached : Bool)
    (h : supportingDocumentAttachmentValid true attached = true) : attached = true := by
  simpa [supportingDocumentAttachmentValid] using h

theorem canon1658p2_no_supporting_document_creates_no_attachment_duty :
    supportingDocumentAttachmentValid false false = true := by rfl

/-- c.1659 §1: after failed reconciliation and a libellus with some basis,
the judge orders notice within three days and allows a written response within
fifteen days. -/
structure OralCitationDeadlines where
  failedReconciliation : Bool
  libellusHasSomeBasis : Bool
  orderWithinDays : Nat
  responseWithinDays : Nat
  judgeOrdersCopyOfPetitionNotifiedToRespondent : Bool
  responseOpportunityAllowsWrittenResponse : Bool
  responseOpportunityIsToTribunalChancery : Bool
  deriving DecidableEq, Repr

def oralCitationDeadlinesValid (d : OralCitationDeadlines) : Bool :=
  d.failedReconciliation && d.libellusHasSomeBasis &&
    decide (d.orderWithinDays ≤ 3) && decide (d.responseWithinDays ≤ 15) &&
    d.judgeOrdersCopyOfPetitionNotifiedToRespondent &&
    d.responseOpportunityAllowsWrittenResponse && d.responseOpportunityIsToTribunalChancery

theorem canon1659p1_deadline_validity_requires_three_and_fifteen_day_limits
    (d : OralCitationDeadlines)
    (h : oralCitationDeadlinesValid d = true) :
    d.orderWithinDays ≤ 3 ∧ d.responseWithinDays ≤ 15 ∧
      d.judgeOrdersCopyOfPetitionNotifiedToRespondent = true ∧
      d.responseOpportunityAllowsWrittenResponse = true ∧
      d.responseOpportunityIsToTribunalChancery = true := by
  cases d with
  | mk reconciliation basis order response copy written chancery =>
      simp_all [oralCitationDeadlinesValid]

theorem canon1659p1_order_on_fourth_day_misses_deadline :
    oralCitationDeadlinesValid ⟨true, true, 4, 15, true, true, true⟩ = false := by decide

/-- c.1659 §2: notice under §1 has the legal effect of judicial citation. -/
inductive OralNoticeEffect where
  | noCitationEffect | judicialCitationEffect
  deriving DecidableEq, Repr

def oralNotificationEffect (validNotification : Bool) : OralNoticeEffect :=
  if validNotification then .judicialCitationEffect else .noCitationEffect

theorem canon1659p2_valid_notice_has_judicial_citation_effect :
    oralNotificationEffect true = .judicialCitationEffect := by rfl

theorem canon1659p2_invalid_notice_does_not_trigger_citation_effect :
    oralNotificationEffect false = .noCitationEffect := by rfl

/-- c.1660: petitioner reply is ordered only when respondent exceptions require
it; the judge fixes a term to clarify the object from both parties' positions. -/
def petitionerReplyOrder (exceptionsRequireReply judgeSetsTerm : Bool) : Bool :=
  exceptionsRequireReply && judgeSetsTerm

theorem canon1660_no_reply_order_without_material_respondent_exception
    (term : Bool) : petitionerReplyOrder false term = false := by
  cases term <;> rfl

theorem canon1660_required_reply_has_judicially_fixed_term
    (term : Bool)
    (h : petitionerReplyOrder true term = true) : term = true := by
  simpa [petitionerReplyOrder] using h

/-- c.1661 §1: after relevant response periods, the judge sets the doubt and
holds a hearing within thirty days, citing everyone who must participate. -/
structure OralHearingSetup where
  responseTermsElapsed : Bool
  doubtDefinedFromActs : Bool
  allRequiredPersonsCited : Bool
  hearingDaysFromCitation : Nat
  doubtFormulaAttached : Bool
  deriving DecidableEq, Repr

def oralHearingSetupValid (s : OralHearingSetup) : Bool :=
  s.responseTermsElapsed && s.doubtDefinedFromActs && s.allRequiredPersonsCited &&
    decide (s.hearingDaysFromCitation ≤ 30) && s.doubtFormulaAttached

theorem canon1661p1_hearing_setup_requires_completed_terms_doubt_and_timely_citation
    (s : OralHearingSetup)
    (h : oralHearingSetupValid s = true) :
    s.responseTermsElapsed = true ∧ s.doubtDefinedFromActs = true ∧
      s.allRequiredPersonsCited = true ∧ s.hearingDaysFromCitation ≤ 30 ∧
      s.doubtFormulaAttached = true := by
  cases s <;> simp [oralHearingSetupValid] at h ⊢ <;>
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem canon1661p1_thirty_one_day_hearing_is_late :
    oralHearingSetupValid ⟨true, true, true, 31, true⟩ = false := by decide

/-- c.1661 §2: the citation preserves a short written submission opportunity
at least three days before the hearing. -/
def writtenBriefOnTime (daysBeforeHearing : Nat) : Bool := decide (3 ≤ daysBeforeHearing)

theorem canon1661p2_three_days_is_the_boundary_for_written_brief :
    writtenBriefOnTime 3 = true ∧ writtenBriefOnTime 2 = false := by decide

/-- c.1662: specified preliminary procedural questions precede the merits
hearing. -/
inductive OralHearingPhase where
  | preliminaryQuestions | evidence | oralDiscussion
  deriving DecidableEq, Repr

def phaseMayBegin (phase : OralHearingPhase) (preliminaryResolved : Bool) : Bool :=
  match phase with
  | .preliminaryQuestions => true
  | .evidence | .oralDiscussion => preliminaryResolved

theorem canon1662_preliminary_questions_are_first :
    phaseMayBegin .preliminaryQuestions false = true := by rfl

theorem canon1662_evidence_waits_for_preliminary_questions
    (phase : OralHearingPhase) :
    phaseMayBegin phase false = (phase == .preliminaryQuestions) := by
  cases phase <;> rfl

/-- c.1663 §1: evidence is collected at the hearing, subject to the c.1418
exception, which is supplied as an authorization fact rather than inferred. -/
def evidenceCollectionMethodAllowed (atHearing exceptionUnder1418 : Bool) : Bool :=
  atHearing || exceptionUnder1418

theorem canon1663p1_evidence_outside_hearing_needs_canon1418_exception
    (exception : Bool)
    (h : evidenceCollectionMethodAllowed false exception = true) : exception = true := by
  simpa [evidenceCollectionMethodAllowed] using h

theorem canon1663p1_hearing_collection_needs_no_exception :
    evidenceCollectionMethodAllowed true false = true := by rfl

/-- c.1663 §2: a party or that party's advocate may attend examination of the
other parties, witnesses, and experts. -/
inductive ExaminationSubject where
  | otherParty | witness | expert | ownParty
  deriving DecidableEq, Repr

def partyMayAttendExamination (partyOrAdvocate subject : Bool) (kind : ExaminationSubject) : Bool :=
  partyOrAdvocate && (kind != .ownParty) && subject

theorem canon1663p2_party_or_advocate_may_attend_witness_examination
    (attends : Bool) : partyMayAttendExamination true attends .witness = attends := by
  cases attends <;> rfl

theorem canon1663p2_unrepresented_person_has_no_attendance_right
    (kind : ExaminationSubject) : partyMayAttendExamination false true kind = false := by
  cases kind <;> rfl

/-- c.1664: the notary records the substance in summary form and deponents
sign their recorded statements. -/
structure OralHearingMinutes where
  notaryRecordsResponses : Bool
  summaryOnly : Bool
  substantiveMatterOnly : Bool
  deponentsSign : Bool
  deriving DecidableEq, Repr

def oralMinutesValid (m : OralHearingMinutes) : Bool :=
  m.notaryRecordsResponses && m.summaryOnly && m.substantiveMatterOnly && m.deponentsSign

theorem canon1664_minutes_require_notarial_summary_substance_and_signature
    (m : OralHearingMinutes)
    (h : oralMinutesValid m = true) :
    m.notaryRecordsResponses = true ∧ m.summaryOnly = true ∧
      m.substantiveMatterOnly = true ∧ m.deponentsSign = true := by
  cases m <;> simp [oralMinutesValid] at h ⊢ <;> exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem canon1664_unsigned_deponent_record_is_invalid :
    oralMinutesValid ⟨true, true, true, false⟩ = false := by rfl

/-- c.1665: unpleaded proof is admitted only under c.1452; after at least one
witness has been heard, new proof instead requires c.1600. -/
inductive NewProofStage where
  | beforeWitness | afterWitnessHeard
  deriving DecidableEq, Repr

def newProofAllowed (stage : NewProofStage) (under1452 under1600 : Bool) : Bool :=
  match stage with
  | .beforeWitness => under1452
  | .afterWitnessHeard => under1600

theorem canon1665_before_witness_new_proof_requires_canon1452
    (c1600 : Bool) : newProofAllowed .beforeWitness false c1600 = false := by
  cases c1600 <;> rfl

theorem canon1665_after_first_witness_new_proof_requires_canon1600
    (c1452 : Bool) : newProofAllowed .afterWitnessHeard c1452 false = false := by
  cases c1452 <;> rfl

/-- c.1666: if proof gathering cannot finish at the scheduled oral hearing,
the judge schedules another hearing; otherwise this clause creates no extra
hearing. -/
def secondHearingRequired (allProofsCollected : Bool) : Bool := !allProofsCollected

theorem canon1666_incomplete_evidence_requires_second_hearing :
    secondHearingRequired false = true := by rfl

theorem canon1666_complete_evidence_does_not_trigger_second_hearing :
    secondHearingRequired true = false := by rfl

/-- c.1667: once proofs are collected, oral discussion follows in that same
hearing. -/
def discussionFollowsProofCollection (proofsCollected sameHearing : Bool) : Bool :=
  proofsCollected && sameHearing

theorem canon1667_completed_proof_collection_requires_same_hearing_discussion
    (same : Bool)
    (h : discussionFollowsProofCollection true same = true) : same = true := by
  simpa [discussionFollowsProofCollection] using h

theorem canon1667_no_completed_proofs_no_discussion_duty_under_this_clause :
    discussionFollowsProofCollection false true = false := by rfl

/-- c.1668 §1: absent a need to supplement instruction or another obstacle,
the judge decides privately immediately after hearing and reads the operative
part before parties present. -/
structure OralDecisionAtHearing where
  hearingCompleted : Bool
  instructionNeedsSupplement : Bool
  otherObstacle : Bool
  privateDeliberation : Bool
  operativePartReadToPresentParties : Bool
  deriving DecidableEq, Repr

def immediateOralDecisionValid (d : OralDecisionAtHearing) : Bool :=
  d.hearingCompleted && !d.instructionNeedsSupplement && !d.otherObstacle &&
    d.privateDeliberation && d.operativePartReadToPresentParties

theorem canon1668p1_immediate_decision_requires_no_instruction_gap_or_other_obstacle
    (d : OralDecisionAtHearing)
    (h : immediateOralDecisionValid d = true) :
    d.hearingCompleted = true ∧ d.instructionNeedsSupplement = false ∧
      d.otherObstacle = false ∧ d.privateDeliberation = true ∧
      d.operativePartReadToPresentParties = true := by
  cases d <;> simp [immediateOralDecisionValid] at h ⊢ <;>
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem canon1668p1_instruction_gap_blocks_immediate_decision :
    immediateOralDecisionValid ⟨true, true, false, true, true⟩ = false := by rfl

/-- c.1668 §2: difficulty or another just cause permits postponement for no
more than five useful days. -/
def oralDecisionDelayPermitted (difficultyOrJustCause : Bool) (usefulDays : Nat) : Bool :=
  difficultyOrJustCause && decide (usefulDays ≤ 5)

theorem canon1668p2_five_useful_days_is_permitted_boundary :
    oralDecisionDelayPermitted true 5 = true := by decide

theorem canon1668p2_six_useful_days_exceeds_maximum :
    oralDecisionDelayPermitted true 6 = false := by decide

/-- c.1668 §3: the reasoned full sentence is communicated as soon as possible;
fifteen days is the ordinary outside point, not an absolute exceptionless cap. -/
structure FullSentenceCommunication where
  reasonsExpressed : Bool
  communicated : Bool
  daysAfterDecision : Nat
  ordinaryTiming : Bool
  deriving DecidableEq, Repr

def ordinaryFullSentenceTimely (s : FullSentenceCommunication) : Bool :=
  s.reasonsExpressed && s.communicated &&
    (!s.ordinaryTiming || decide (s.daysAfterDecision ≤ 15))

theorem canon1668p3_ordinary_communication_observes_fifteen_day_period
    (s : FullSentenceCommunication)
    (h : ordinaryFullSentenceTimely s = true) :
    s.reasonsExpressed = true ∧ s.communicated = true ∧
      (s.ordinaryTiming = false ∨ s.daysAfterDecision ≤ 15) := by
  cases s <;> simp [ordinaryFullSentenceTimely] at h ⊢ <;> exact ⟨h.1.1, h.1.2, h.2⟩

theorem canon1668p3_ordinary_sixteenth_day_is_outside_period :
    ordinaryFullSentenceTimely ⟨true, true, 16, true⟩ = false := by decide

/-- c.1669: appellate discovery that oral procedure was used in a case
excluded by law entails nullity of the sentence and remittal to the issuing
tribunal. -/
inductive OralAppealDisposition where
  | affirmForThisGround | declareNullityAndRemit
  deriving DecidableEq, Repr

def oralProcessAppealDisposition (excludedCaseImproperlyHeard : Bool) : OralAppealDisposition :=
  if excludedCaseImproperlyHeard then .declareNullityAndRemit else .affirmForThisGround

theorem canon1669_improper_excluded_case_requires_nullity_and_remand :
    oralProcessAppealDisposition true = .declareNullityAndRemit := by rfl

theorem canon1669_no_excluded_case_no_nullity_on_this_ground :
    oralProcessAppealDisposition false = .affirmForThisGround := by rfl

/-! ### Arbitration, penal-route screening, protective measures, and appointed counsel -/

/-- c.1716 §1: canonical force requires ecclesiastical confirmation only when
civil law withholds effect from the arbitral sentence absent judicial
confirmation. -/
def canonicalArbitralForce (civilLawRequiresConfirmation ecclesiasticalConfirmation : Bool) : Bool :=
  !civilLawRequiresConfirmation || ecclesiasticalConfirmation

theorem canon1716p1_confirmation_is_required_when_civil_law_requires_it
    (confirmed : Bool)
    (h : canonicalArbitralForce true confirmed = true) : confirmed = true := by
  simpa [canonicalArbitralForce] using h

theorem canon1716p1_no_civil_confirmation_rule_leaves_this_gate_open :
    canonicalArbitralForce false false = true := by rfl

/-- c.1716 §2: when civil law allows a challenge, canonical challenge lies
before the ecclesiastical judge competent at first grade for the controversy. -/
inductive ArbitralChallengeForum where
  | civilJudge | competentEcclesiasticalFirstGrade | otherEcclesiasticalJudge
  deriving DecidableEq, Repr

def canonicalArbitralChallengeAllowed (civilLawAllowsChallenge : Bool)
    (forum : ArbitralChallengeForum) : Bool :=
  !civilLawAllowsChallenge || forum == .competentEcclesiasticalFirstGrade

theorem canon1716p2_civil_challenge_permission_routes_to_competent_first_grade_judge
    (forum : ArbitralChallengeForum)
    (h : canonicalArbitralChallengeAllowed true forum = true) :
    forum = .competentEcclesiasticalFirstGrade := by
  cases forum <;> simp [canonicalArbitralChallengeAllowed] at h ⊢

theorem canon1716p2_no_civil_challenge_right_creates_no_canonical_route_here :
    canonicalArbitralChallengeAllowed false .civilJudge = true := by rfl

/-- c.1718 §1 lead-in: the ordinary makes the three route decisions after
sufficient elements have been collected. -/
def routeDecisionMayBeMade (sufficientElementsCollected : Bool) : Bool :=
  sufficientElementsCollected

theorem canon1718p1_insufficient_inquiry_does_not_authorize_route_decision :
    routeDecisionMayBeMade false = false := by rfl

theorem canon1718p1_sufficient_elements_enable_but_do_not_determine_decision :
    routeDecisionMayBeMade true = true := by rfl

/-- c.1718 §1 n.1: procedural feasibility to initiate a process to impose or
declare a penalty is a separate question from expediency and route choice. -/
def penalProcessLegallyPossible (legalConditionsForProcess : Bool) : Bool :=
  legalConditionsForProcess

theorem canon1718p1i1_absent_legal_conditions_process_is_not_possible :
    penalProcessLegallyPossible false = false := by rfl

theorem canon1718p1i1_feasibility_does_not_itself_assert_expediency :
    penalProcessLegallyPossible true = true := by rfl

/-- c.1718 §1 n.2 integrates c.1341: the ordinary considers whether a penal
process is expedient in light of correction, restitution, and pastoral means. -/
structure PenalProcessExpediency where
  correctionOrWarningSuffices : Bool
  scandalOrDamageRestoredByOtherMeans : Bool
  pastoralMeansSufficient : Bool
  processExpedient : Bool
  deriving DecidableEq, Repr

def c1341ProcessExpediencyConsistent (e : PenalProcessExpediency) : Bool :=
  e.processExpedient ||
    (e.correctionOrWarningSuffices || e.scandalOrDamageRestoredByOtherMeans || e.pastoralMeansSufficient)

theorem canon1718p1i2_sufficient_pastoral_alternative_makes_process_unnecessary
    (correction damage : Bool) :
    c1341ProcessExpediencyConsistent ⟨correction, damage, true, false⟩ = true := by
  cases correction <;> cases damage <;> rfl

theorem canon1718p1i2_expedient_process_can_be_considered_when_no_alternative_suffices :
    c1341ProcessExpediencyConsistent ⟨false, false, false, true⟩ = true := by rfl

/-- c.1718 §1 n.3: choose judicial process, or extrajudicial decree where
legally permissible; a legal prohibition disables that second route. -/
inductive PenalProceedingRoute where
  | judicial | extrajudicialDecree
  deriving DecidableEq, Repr

def penalProceedingRouteAllowed (route : PenalProceedingRoute) (lawForbidsExtrajudicial : Bool) : Bool :=
  match route with
  | .judicial => true
  | .extrajudicialDecree => !lawForbidsExtrajudicial

theorem canon1718p1i3_legal_prohibition_blocks_extrajudicial_route :
    penalProceedingRouteAllowed .extrajudicialDecree true = false := by rfl

theorem canon1718p1i3_judicial_route_remains_available_despite_decree_bar :
    penalProceedingRouteAllowed .judicial true = true := by rfl

/-- c.1719: investigative material not needed for a penal process belongs in
the curia's secret archive; material needed for the process is not assigned to
that destination by this canon. -/
inductive InvestigativeRecord where
  | inquiryAct | openingDecree | closingDecree | priorMaterial
  deriving DecidableEq, Repr

def recordInSecretArchive (record : InvestigativeRecord) (neededForPenalProcess : Bool) : Bool :=
  match record with
  | .inquiryAct | .openingDecree | .closingDecree | .priorMaterial => !neededForPenalProcess

theorem canon1719_unneeded_investigative_records_are_secret_archived
    (record : InvestigativeRecord) : recordInSecretArchive record false = true := by
  cases record <;> rfl

theorem canon1719_process_needed_records_not_routed_to_secret_archive_by_this_rule
    (record : InvestigativeRecord) : recordInSecretArchive record true = false := by
  cases record <;> rfl

/-- c.1720 lead-in: the §§1–3 safeguards apply to an extrajudicial penal
decree route selected by the ordinary. -/
def extrajudicialPenalRouteSelected (route : PenalProceedingRoute) : Bool :=
  route == .extrajudicialDecree

theorem canon1720_only_selected_decree_route_triggers_extrajudicial_procedure :
    extrajudicialPenalRouteSelected .judicial = false ∧
      extrajudicialPenalRouteSelected .extrajudicialDecree = true := by decide

/-- c.1720 n.1: disclose accusation and proofs and provide defense, except
when the accused neglects to appear after proper summons. -/
def extrajudicialNoticeAndDefenseValid (accusationDisclosed proofsDisclosed defenseOpportunity
    properlySummonedNeglectedAppearance : Bool) : Bool :=
  (accusationDisclosed && proofsDisclosed && defenseOpportunity) || properlySummonedNeglectedAppearance

theorem canon1720i1_no_defense_without_properly_summoned_nonappearance_blocks_decree
    (accusation proofs : Bool) :
    extrajudicialNoticeAndDefenseValid accusation proofs false false = false := by
  cases accusation <;> cases proofs <;> rfl

theorem canon1720i1_properly_summoned_neglect_is_the_explicit_exception
    (accusation proofs defense : Bool) :
    extrajudicialNoticeAndDefenseValid accusation proofs defense true = true := by
  cases accusation <;> cases proofs <;> cases defense <;> rfl

/-- c.1720 n.2: all proofs and arguments are weighed carefully together with
two assessors, rather than merely recording that assessors were consulted. -/
structure DecreeEvidenceReview where
  proofsReviewed : Bool
  argumentsReviewed : Bool
  reviewCareful : Bool
  assessors : Nat
  deriving DecidableEq, Repr

def decreeEvidenceReviewValid (r : DecreeEvidenceReview) : Bool :=
  r.proofsReviewed && r.argumentsReviewed && r.reviewCareful && decide (r.assessors ≥ 2)

theorem canon1720i2_two_assessors_and_complete_careful_review_are_required
    (r : DecreeEvidenceReview)
    (h : decreeEvidenceReviewValid r = true) :
    r.proofsReviewed = true ∧ r.argumentsReviewed = true ∧ r.reviewCareful = true ∧ 2 ≤ r.assessors := by
  cases r <;> simp [decreeEvidenceReviewValid] at h ⊢ <;>
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem canon1720i2_single_assessor_is_insufficient :
    decreeEvidenceReviewValid ⟨true, true, true, 1⟩ = false := by decide

/-- c.1720 n.3 composes c.1342–1350 decree prerequisites with certainty of
the delict, an unextinguished criminal action, and brief legal and factual
reasons. -/
structure ReasonedExtrajudicialDecree where
  delictCertain : Bool
  criminalActionNotExtinguished : Bool
  reasonsInLawAndFact : Bool
  canon1342SafeguardsSatisfied : Bool
  deriving DecidableEq, Repr

def reasonedExtrajudicialDecreeValid (d : ReasonedExtrajudicialDecree) : Bool :=
  d.delictCertain && d.criminalActionNotExtinguished && d.reasonsInLawAndFact &&
    d.canon1342SafeguardsSatisfied

theorem canon1720i3_decree_requires_certain_unexpired_delict_and_reasoned_book_vi_safeguards
    (d : ReasonedExtrajudicialDecree)
    (h : reasonedExtrajudicialDecreeValid d = true) :
    d.delictCertain = true ∧ d.criminalActionNotExtinguished = true ∧
      d.reasonsInLawAndFact = true ∧ d.canon1342SafeguardsSatisfied = true := by
  cases d <;> simp [reasonedExtrajudicialDecreeValid] at h ⊢ <;>
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem canon1720i3_extinguished_action_blocks_penal_decree :
    reasonedExtrajudicialDecreeValid ⟨true, false, true, true⟩ = false := by rfl

/-- c.1722: temporary protective measures require a listed protective purpose,
the promoter heard, and citation of the accused; they are revocable and end
automatically when the penal process ceases. -/
inductive PenalPrecautionaryMeasure where
  | exclusionFromSacredMinistry | exclusionFromOffice | imposeResidence | forbidResidence
  | prohibitPublicEucharist
  deriving DecidableEq, Repr

structure PrecautionaryMeasureOrder where
  measure : PenalPrecautionaryMeasure
  promoterHeard : Bool
  accusedCited : Bool
  preventsScandalOrProtectsWitnessesOrJustice : Bool
  processPending : Bool
  deriving DecidableEq, Repr

def precautionaryMeasureOrderValid (o : PrecautionaryMeasureOrder) : Bool :=
  o.promoterHeard && o.accusedCited &&
    o.preventsScandalOrProtectsWitnessesOrJustice && o.processPending

theorem canon1722_protective_measure_requires_hearing_citation_purpose_and_pending_process
    (o : PrecautionaryMeasureOrder)
    (h : precautionaryMeasureOrderValid o = true) :
    o.promoterHeard = true ∧ o.accusedCited = true ∧
      o.preventsScandalOrProtectsWitnessesOrJustice = true ∧ o.processPending = true := by
  cases o <;> simp [precautionaryMeasureOrderValid] at h ⊢ <;>
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem canon1722_uncited_accused_blocks_protective_measure :
    precautionaryMeasureOrderValid ⟨.prohibitPublicEucharist, true, false, true, true⟩ = false := by rfl

inductive PrecautionaryMeasureEnd where
  | continue | revokeBecauseCauseCeased | endByProcessCessation
  deriving DecidableEq, Repr

def precautionaryMeasureDisposition (causeCeased processCeased : Bool) : PrecautionaryMeasureEnd :=
  if processCeased then .endByProcessCessation
  else if causeCeased then .revokeBecauseCauseCeased
  else .continue

theorem canon1722_process_cessation_automatically_ends_precautionary_measure
    (causeCeased : Bool) :
    precautionaryMeasureDisposition causeCeased true = .endByProcessCessation := by
  cases causeCeased <;> rfl

/-- c.1723 §2: if the accused has no advocate, the judge appoints one before
joinder; that appointment lasts until the accused appoints counsel personally. -/
structure CourtAppointedAdvocate where
  accusedHasNoAdvocate : Bool
  appointmentBeforeJoinder : Bool
  courtAppointed : Bool
  accusedLaterAppointsOwn : Bool
  deriving DecidableEq, Repr

def courtAppointmentRequired (a : CourtAppointedAdvocate) : Bool :=
  a.accusedHasNoAdvocate && a.appointmentBeforeJoinder && a.courtAppointed

def courtAppointmentContinues (a : CourtAppointedAdvocate) : Bool :=
  a.courtAppointed && !a.accusedLaterAppointsOwn

theorem canon1723p2_no_advocate_requires_court_appointment_before_joinder
    (a : CourtAppointedAdvocate)
    (h : courtAppointmentRequired a = true) :
    a.appointmentBeforeJoinder = true ∧ a.courtAppointed = true := by
  cases a <;> simp [courtAppointmentRequired] at h ⊢ <;> exact ⟨h.1.2, h.2⟩

theorem canon1723p2_court_appointment_ends_when_accused_selects_counsel
    (a : CourtAppointedAdvocate) (selected : a.accusedLaterAppointsOwn = true) :
    courtAppointmentContinues a = false := by
  cases a with
  | mk none timely appointed own => cases own <;> simp_all [courtAppointmentContinues]

end CanonLaw.BookVII.Parallel.Agent2Supplement
