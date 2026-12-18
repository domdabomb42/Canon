import CanonLaw.BookVII.ProceduralRules
import CanonLaw.BookVII.Canon1428
import CanonLaw.Stage4.PenalLaw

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
    (routeOK : selectedPenalRouteCompliesWithCanon1342 .extrajudicial p) :
    p.accusationAndEvidenceCommunicated = true ∧
      p.defenseOpportunityProvided = true ∧ p.decreeIssuerHasMoralCertainty = true := by
  exact ⟨routeOK.2.1, routeOK.2.2.1, routeOK.2.2.2.1⟩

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

end CanonLaw.BookVII.Parallel.Agent2Supplement
