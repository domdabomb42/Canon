import CanonLaw.Stage4.ProceduralFramework
import CanonLaw.Stage4.Matrimony
import CanonLaw.Stage4.PenalLaw

namespace CanonLaw.BookVII.ProceduralRules

open CanonLaw.Stage4.ProceduralFramework
open CanonLaw.Stage4.Matrimony
open CanonLaw.Stage4.PenalLaw

inductive Forum where
  | ecclesiastical | civil | diocesanTribunal | appellateTribunal
  | administrativeSuperior | administrativeTribunal
  deriving DecidableEq, Repr

inductive TrialObject where
  | spiritualRight | relatedSpiritualMatter | juridicFact | ecclesiasticalLawViolation
  | sinForCulpabilityOrPenalty | ecclesiasticalOffense | merelyCivilMarriageEffect
  deriving DecidableEq, Repr

/-- c.1400 §2 limits the forum available for a controversy arising from an
administrative act. The fact that an act is administrative is a supplied
classification, not a conclusion of this predicate. -/
def administrativeForumPermitted (isAdministrativeAct : Bool) (forum : Forum) : Bool :=
  !isAdministrativeAct || forum == .administrativeSuperior || forum == .administrativeTribunal

theorem canon1400_administrative_act_excludes_ordinary_courts
    (forum : Forum) (h : administrativeForumPermitted true forum = true) :
    forum = .administrativeSuperior ∨ forum = .administrativeTribunal := by
  cases forum <;> simp [administrativeForumPermitted] at h ⊢

def ecclesiasticalForumAssigned (object : TrialObject) : Bool :=
  match object with
  | .spiritualRight | .relatedSpiritualMatter | .juridicFact
  | .ecclesiasticalLawViolation | .sinForCulpabilityOrPenalty | .ecclesiasticalOffense => true
  | .merelyCivilMarriageEffect => false

theorem canon1401_spiritual_object_is_assigned
    (object : TrialObject) (h : object = .spiritualRight ∨ object = .relatedSpiritualMatter) :
    ecclesiasticalForumAssigned object = true := by
  cases object <;> simp [ecclesiasticalForumAssigned] at h ⊢

theorem canon1401_offense_object_is_assigned
    (object : TrialObject) (h : object = .ecclesiasticalLawViolation ∨
      object = .sinForCulpabilityOrPenalty ∨ object = .ecclesiasticalOffense) :
    ecclesiasticalForumAssigned object = true := by
  cases object <;> simp [ecclesiasticalForumAssigned] at h ⊢

/-- cc.1404 and 1406: the First See is outside the jurisdiction of every
other judge; an attempted adjudication is consequently invalid. -/
def firstSeeProceedingValid (caseConcernsFirstSee : Bool) (judgeIsFirstSee : Bool) : Bool :=
  !caseConcernsFirstSee || judgeIsFirstSee

theorem canon1404_first_see_case_requires_first_see_judge
    (judgeIsFirstSee : Bool)
    (h : firstSeeProceedingValid true judgeIsFirstSee = true) : judgeIsFirstSee = true := by
  cases judgeIsFirstSee <;> simp [firstSeeProceedingValid] at h ⊢

theorem canon1406_judgment_by_other_judge_is_invalid :
    firstSeeProceedingValid true false = false := by rfl

/-- c.1405 §2: review of an act specifically confirmed by the Roman Pontiff
requires a prior mandate from him. -/
def specificPapalConfirmationReviewAllowed (priorPapalMandate : Bool) : Bool :=
  priorPapalMandate

theorem canon1405_specific_confirmation_requires_prior_mandate
    (mandate : Bool)
    (h : specificPapalConfirmationReviewAllowed mandate = true) : mandate = true := h

theorem canon1405_no_prior_mandate_blocks_review :
    specificPapalConfirmationReviewAllowed false = false := by rfl

/-- c.1410 assigns a property action to the forum where the property is
located; spoliation actions use that location as well. -/
def propertyActionForumValid (directRealAction spoliation atPropertyLocation : Bool) : Bool :=
  (directRealAction || spoliation) && atPropertyLocation

theorem canon1410_property_forum_requires_action_type_and_situs
    (real spoliation situs : Bool)
    (h : propertyActionForumValid real spoliation situs = true) :
    (real = true \/ spoliation = true) /\ situs = true := by
  cases real <;> cases spoliation <;> cases situs <;>
    simp [propertyActionForumValid] at h ⊢

theorem canon1410_wrong_situs_blocks_property_forum (real spoliation : Bool) :
    propertyActionForumValid real spoliation false = false := by
  cases real <;> cases spoliation <;> rfl

/-- c.1412: penal venue is the place of the delict. The accused's presence is
not a venue precondition in this rule. -/
def penalDelictForumValid (penalCase atDelictPlace accusedPresent : Bool) : Bool :=
  penalCase && atDelictPlace

theorem canon1412_absence_does_not_remove_delict_forum
    (penalCase atDelictPlace : Bool) :
    penalDelictForumValid penalCase atDelictPlace false =
      penalDelictForumValid penalCase atDelictPlace true := by
  cases penalCase <;> cases atDelictPlace <;> rfl

/-- c.1419: the diocesan bishop or a delegated judge exercises first instance
unless the law expressly provides otherwise. -/
def diocesanOrdinaryFirstInstance (expressException : Bool) : Bool := !expressException

theorem canon1419_express_exception_excludes_ordinary_route :
    diocesanOrdinaryFirstInstance true = false := by rfl

/-- c.1421: a lay judge can be appointed only where the episcopal conference
has permitted this. -/
def judgeAppointmentPermitted (isCleric conferencePermitsLayJudge : Bool) : Bool :=
  isCleric || conferencePermitsLayJudge

theorem canon1421_lay_judge_requires_conference_permission
    (permission : Bool)
    (h : judgeAppointmentPermitted false permission = true) : permission = true := by
  exact h

theorem canon1421_lay_judge_without_permission_is_excluded :
    judgeAppointmentPermitted false false = false := by rfl

/-- c.1425 §1, 1°: cases concerning the sacred bond of orders or marriage
are assigned to a three-judge panel. -/
inductive ReservedPanelCause where
  | sacredOrders | matrimonialBond | clericalDismissalOrExcommunication
  deriving DecidableEq, Repr

def reservedCauseRequiresThreeJudges (_ : ReservedPanelCause) : Bool := true

def reservedPanelValid (cause : ReservedPanelCause) (judgeCount : Nat) : Bool :=
  reservedCauseRequiresThreeJudges cause && decide (judgeCount = 3)

theorem canon1425_reserved_panel_requires_three_judges
    (cause : ReservedPanelCause) (count : Nat)
    (h : reservedPanelValid cause count = true) : count = 3 := by
  simp [reservedPanelValid, reservedCauseRequiresThreeJudges,
    Bool.and_eq_true] at h
  exact h

theorem canon1425_two_judge_reserved_panel_is_invalid (cause : ReservedPanelCause) :
    reservedPanelValid cause 2 = false := by
  cases cause <;> rfl

/-- c.1438, 1°: appeals from a suffragan tribunal ordinarily go to the
metropolitan tribunal, subject to a different arrangement under c.1439. -/
def suffraganAppealPermitted (fromSuffragan goesToMetropolitan alternateRoute1439 : Bool) : Bool :=
  !fromSuffragan || goesToMetropolitan || alternateRoute1439

theorem canon1438_suffragan_appeal_requires_metropolitan_or_1439_route
    (metropolitan alternate : Bool)
    (h : suffraganAppealPermitted true metropolitan alternate = true) :
    metropolitan = true \/ alternate = true := by
  cases metropolitan <;> cases alternate <;>
    simp [suffraganAppealPermitted] at h ⊢

/-- c.1444 §1, 1°: a legitimate appeal from an ordinary tribunal of first
instance can be heard by the Roman Rota in second instance. -/
def rotaSecondInstanceAllowed (legitimateAppeal ordinaryFirstInstance : Bool) : Bool :=
  legitimateAppeal && ordinaryFirstInstance

theorem canon1444_second_instance_requires_appeal_and_ordinary_first_instance
    (appeal ordinaryFirst : Bool)
    (h : rotaSecondInstanceAllowed appeal ordinaryFirst = true) :
    appeal = true /\ ordinaryFirst = true := by
  cases appeal <;> cases ordinaryFirst <;>
    simp [rotaSecondInstanceAllowed] at h ⊢

/-- c.1444 §1, 2°: a further instance at the Rota is excluded once the case
has become res judicata. -/
def rotaFurtherInstanceAllowed (caseFromRotaOrOtherTribunal resJudicata : Bool) : Bool :=
  caseFromRotaOrOtherTribunal && !resJudicata

theorem canon1444_further_instance_excludes_res_judicata
    (source : Bool) : rotaFurtherInstanceAllowed source true = false := by
  cases source <;> rfl

/-- c.1414: connected causes are heard together unless a legal provision
requires another treatment. -/
def connectedCausesShareProcess (connected legalException : Bool) : Bool :=
  connected && !legalException

theorem canon1414_connected_causes_are_joined_absent_exception
    (exception : Bool)
    (h : connectedCausesShareProcess true exception = true) : exception = false := by
  cases exception <;> simp [connectedCausesShareProcess] at h ⊢

/-- c.1415: where tribunals are equally competent, legitimate prior citation
determines which tribunal takes the case by prevention. -/
def preventionPriority (equallyCompetent firstTribunalCitedFirst : Bool) : Bool :=
  equallyCompetent && firstTribunalCitedFirst

theorem canon1415_prevention_requires_equal_competence_and_first_citation
    (equal firstCited : Bool)
    (h : preventionPriority equal firstCited = true) :
    equal = true /\ firstCited = true := by
  cases equal <;> cases firstCited <;> simp [preventionPriority] at h ⊢

/-- c.1417 §2: referral to the Apostolic See does not suspend a judge who has
already begun the cause, except for an appeal or a communicated avocation. -/
def ordinaryJudgeMayContinue (isAppeal apostolicAvocation : Bool) : Bool :=
  !isAppeal && !apostolicAvocation

theorem canon1417_referral_continues_without_appeal_or_avocation :
    ordinaryJudgeMayContinue false false = true := by rfl

theorem canon1417_appeal_or_avocation_suspends_ordinary_judge
    (appeal avocation : Bool)
    (h : appeal = true \/ avocation = true) :
    ordinaryJudgeMayContinue appeal avocation = false := by
  cases appeal <;> cases avocation <;> simp [ordinaryJudgeMayContinue] at h ⊢

/-- c.1422: a judge appointed for a fixed term cannot be removed absent a
legitimate and grave cause. -/
def judgeRemovalPermitted (legitimateCause graveCause : Bool) : Bool :=
  legitimateCause && graveCause

theorem canon1422_removal_requires_legitimate_and_grave_cause
    (legitimate grave : Bool)
    (h : judgeRemovalPermitted legitimate grave = true) :
    legitimate = true /\ grave = true := by
  cases legitimate <;> cases grave <;> simp [judgeRemovalPermitted] at h ⊢

/-- c.1426 §1: a collegial sentence requires a majority of the panel's votes.
The count and votes are explicit inputs rather than presumed outcomes. -/
def collegialVoteValid (panelSize favorableVotes : Nat) : Bool :=
  decide (favorableVotes > panelSize / 2) && decide (favorableVotes ≤ panelSize)

theorem canon1426_valid_vote_has_majority
    (panel favorable : Nat)
    (h : collegialVoteValid panel favorable = true) : favorable > panel / 2 := by
  simp [collegialVoteValid, Bool.and_eq_true] at h
  exact h.1

theorem canon1426_tie_is_not_majority (panel : Nat) :
    collegialVoteValid 4 2 = false := by decide

/-- cc.1430-1431: the promoter of justice is required in penal cases and,
for a contentious case, when public good is endangered or law requires it. -/
def promoterRequired (penalCase publicGoodAtRisk lawRequiresPromoter : Bool) : Bool :=
  penalCase || publicGoodAtRisk || lawRequiresPromoter

theorem canon1430_penal_case_requires_promoter :
    promoterRequired true false false = true := by rfl

theorem canon1431_prior_promoter_intervention_presumes_continuing_need
    (intervenedPreviously : Bool) :
    promoterRequired false intervenedPreviously false = intervenedPreviously := by
  cases intervenedPreviously <;> rfl

/-- c.1433: required participation by the promoter or bond defender makes
valid acts depend on citation or actual participation, or a chance to perform
the office after inspecting the acts and before sentence. -/
def requiredOfficerParticipationValid (citation actualParticipation opportunityBeforeSentence : Bool) : Bool :=
  citation || actualParticipation || opportunityBeforeSentence

theorem canon1433_uncited_required_officer_needs_actual_participation_or_opportunity
    (participated opportunity : Bool)
    (h : requiredOfficerParticipationValid false participated opportunity = true) :
    participated = true \/ opportunity = true := by
  cases participated <;> cases opportunity <;>
    simp [requiredOfficerParticipationValid] at h ⊢

/-- c.1437 §1: procedural acts without the notary's signature are not valid
acts of the process. -/
def proceduralRecordValid (notarySigned : Bool) : Bool := notarySigned

theorem canon1437_unsigned_process_record_is_invalid :
    proceduralRecordValid false = false := by rfl

/-- c.1440: violation of the prescribed instance level creates absolute
incompetence. -/
def judgeCompetentByInstance (prescribedInstance observedInstance : Nat) : Bool :=
  decide (prescribedInstance = observedInstance)

theorem canon1440_wrong_instance_is_absolute_incompetence
    (required actual : Nat) (h : Ne required actual) :
    judgeCompetentByInstance required actual = false := by
  simp [judgeCompetentByInstance, h]

/-- c.1446 §3: settlement or arbitration is considered as an alternative for
disputes about private rights. -/
def privateDisputeAlternativeAvailable (privateRightDispute : Bool) : Bool := privateRightDispute

theorem canon1446_private_right_dispute_may_be_considered_for_settlement :
    privateDisputeAlternativeAvailable true = true := by rfl

/-- c.1447: a person who participated in a cause in a listed role cannot
later judge or assess that same cause in another instance. -/
def sameCauseRoleCompatible (participatedPreviously sameCause : Bool) : Bool :=
  !participatedPreviously || !sameCause

theorem canon1447_prior_participant_cannot_judge_same_cause
    (previousParticipation : Bool)
    (h : sameCauseRoleCompatible previousParticipation true = true) :
    previousParticipation = false := by
  cases previousParticipation <;> simp [sameCauseRoleCompatible] at h ⊢

/-- c.1448: a judge must not take a cause when an enumerated conflict exists;
collateral consanguinity or affinity through degree four is included. -/
def judgeConflictByRelationship (linealRelation collateralDegree : Nat)
    (otherConflict : Bool) : Bool :=
  decide (linealRelation > 0) || decide (collateralDegree ≤ 4 && collateralDegree > 0) || otherConflict

theorem canon1448_fourth_degree_collateral_relation_is_conflict :
    judgeConflictByRelationship 0 4 false = true := by decide

theorem canon1448_fifth_degree_alone_is_not_collateral_conflict :
    judgeConflictByRelationship 0 5 false = false := by decide

/-- c.1450: an admitted recusal substitutes the person serving the office,
while preserving the instance level. -/
structure RecusalAssignment where
  judge : Nat
  instanceLevel : Nat
  deriving DecidableEq, Repr

def replaceRecusedJudge (oldAssignment : RecusalAssignment) (replacement : Nat) : RecusalAssignment :=
  { judge := replacement, instanceLevel := oldAssignment.instanceLevel }

theorem canon1450_accepted_recusal_preserves_instance
    (assignment : RecusalAssignment) (replacement : Nat) :
    (replaceRecusedJudge assignment replacement).instanceLevel = assignment.instanceLevel := by
  rfl

/-- c.1451 §2: acts before recusal remain valid; post-recusal acts may be
rescinded when a party requests rescission within ten days of admission. -/
def actBeforeRecusalValid : Bool := true

def postRecusalActRescindable (partyRequests : Bool) (daysAfterAdmission : Nat) : Bool :=
  partyRequests && decide (daysAfterAdmission ≤ 10)

theorem canon1451_pre_recusal_act_remains_valid : actBeforeRecusalValid = true := by rfl

theorem canon1451_tenth_day_request_can_rescind (requested : Bool) :
    postRecusalActRescindable requested 10 = requested := by
  cases requested <;> rfl

theorem canon1451_eleventh_day_request_is_out_of_time (requested : Bool) :
    postRecusalActRescindable requested 11 = false := by
  cases requested <;> rfl

/-- c.1452 §1: a dispute solely concerning private interests proceeds on a
party's application; penal and public-good cases are modeled separately. -/
def judgeMayInitiate (privateOnly partyApplication penalOrPublicGoodCase : Bool) : Bool :=
  !privateOnly || partyApplication || penalOrPublicGoodCase

theorem canon1452_private_only_case_requires_party_application
    (application : Bool)
    (h : judgeMayInitiate true application false = true) : application = true := by
  simpa [judgeMayInitiate] using h

/-- c.1453 expresses a one-year first-instance and six-month second-instance
target. Elapsed calendar months are explicit inputs. -/
def causeWithinResolutionTarget (firstInstance elapsedMonths : Nat) : Bool :=
  if firstInstance = 1 then decide (elapsedMonths ≤ 12) else decide (elapsedMonths ≤ 6)

theorem canon1453_first_instance_twelve_month_boundary :
    causeWithinResolutionTarget 1 12 = true := by decide

theorem canon1453_first_instance_thirteenth_month_exceeds_target :
    causeWithinResolutionTarget 1 13 = false := by decide

theorem canon1453_second_instance_six_month_boundary :
    causeWithinResolutionTarget 2 6 = true := by decide

theorem canon1453_second_instance_seventh_month_exceeds_target :
    causeWithinResolutionTarget 2 7 = false := by decide

/-- c.1455 §1: secrecy is always required in penal trials and in contentious
trials when disclosure of a procedural act could prejudice a party. -/
def officialSecrecyRequired (penalCase prejudicePossible : Bool) : Bool :=
  penalCase || prejudicePossible

theorem canon1455_penal_trial_always_requires_official_secrecy :
    officialSecrecyRequired true false = true := by rfl

theorem canon1455_contentious_trial_requires_prejudice_risk
    (prejudice : Bool) : officialSecrecyRequired false prejudice = prejudice := by
  cases prejudice <;> rfl

/-- c.1456 prohibits judges and tribunal administrators from accepting gifts
offered on the occasion of conducting a trial. -/
def tribunalOfficialMayAcceptTrialGift (giftOfferedOnTrialOccasion : Bool) : Bool :=
  !giftOfferedOnTrialOccasion

theorem canon1456_trial_occasion_gift_is_forbidden :
    tribunalOfficialMayAcceptTrialGift true = false := by rfl

/-- c.1458: causes follow their order of filing unless priority is assigned by
a reasoned special decree. -/
def laterCauseMayReceivePriority (specialReasonedDecree : Bool) : Bool :=
  specialReasonedDecree

theorem canon1458_priority_requires_reasoned_special_decree
    (decree : Bool)
    (h : laterCauseMayReceivePriority decree = true) : decree = true := h

/-- c.1460 §3: a party aggrieved by a declaration of incompetence may appeal
within fifteen usable days. -/
def incompetenceAppealInTime (usableDaysElapsed : Nat) : Bool :=
  decide (usableDaysElapsed ≤ 15)

theorem canon1460_fifteenth_usable_day_is_in_time : incompetenceAppealInTime 15 = true := by
  decide

theorem canon1460_sixteenth_usable_day_is_late : incompetenceAppealInTime 16 = false := by
  decide

/-- c.1461: a judge who recognizes absolute incompetence must declare it at
any stage of the cause. -/
def absoluteIncompetenceMustBeDeclared (recognizedAbsoluteIncompetence : Bool) : Bool :=
  recognizedAbsoluteIncompetence

theorem canon1461_recognized_absolute_incompetence_requires_declaration
    (recognized : Bool)
    (h : absoluteIncompetenceMustBeDeclared recognized = true) : recognized = true := h

/-- c.1462 §1: final exceptions such as res judicata or transaction are due
before joinder of issue, while a late non-malicious objection is not rejected
solely for lateness (costs are a separate consequence). -/
def finalExceptionTimely (beforeJoinderOfIssue : Bool) : Bool := beforeJoinderOfIssue

theorem canon1462_final_exception_requires_pre_joinder_presentation
    (beforeJoinder : Bool)
    (h : finalExceptionTimely beforeJoinder = true) : beforeJoinder = true := h

/-- c.1463 §1: a counterclaim must be proposed within thirty days after
joinder of issue. -/
def counterclaimValidlyProposed (elapsedDays : Nat) : Bool := decide (elapsedDays ≤ 30)

theorem canon1463_thirtieth_day_counterclaim_is_timely :
    counterclaimValidlyProposed 30 = true := by decide

theorem canon1463_thirty_first_day_counterclaim_is_late :
    counterclaimValidlyProposed 31 = false := by decide

/-- c.1464: a requested guarantee for judicial expenses or gratuitous legal
assistance is ordinarily resolved before joinder of issue. -/
def preliminaryCostQuestionReady (requestedAtBeginning beforeJoinderOfIssue : Bool) : Bool :=
  !requestedAtBeginning || beforeJoinderOfIssue

theorem canon1464_early_cost_request_precedes_joinder
    (beforeJoinder : Bool)
    (h : preliminaryCostQuestionReady true beforeJoinder = true) : beforeJoinder = true := h

/-- c.1465 §1: statutory peremptory terms cannot be extended. Judicial and
agreed terms may be extended only before expiry and for just cause. -/
def proceduralTermExtensionAllowed (peremptory expired justCause : Bool) : Bool :=
  !peremptory && !expired && justCause

theorem canon1465_peremptory_term_cannot_be_extended (expired cause : Bool) :
    proceduralTermExtensionAllowed true expired cause = false := by
  cases expired <;> cases cause <;> rfl

theorem canon1465_expired_term_cannot_be_extended (peremptory cause : Bool) :
    proceduralTermExtensionAllowed peremptory true cause = false := by
  cases peremptory <;> cases cause <;> rfl

/-- c.1466: where law sets no period for a procedural act, the judge fixes a
term after considering the nature of the act. -/
def judicialTermMustBeFixed (lawSetsTerm natureConsidered : Bool) : Bool :=
  !lawSetsTerm && natureConsidered

theorem canon1466_unspecified_term_requires_judicial_fixing
    (natureConsidered : Bool)
    (h : judicialTermMustBeFixed false natureConsidered = true) :
    natureConsidered = true := by simpa [judicialTermMustBeFixed] using h

/-- c.1467: a term expiring on a tribunal holiday rolls to the next
non-holiday day. -/
def termExpiresToday (todayIsHoliday : Bool) : Bool := !todayIsHoliday

theorem canon1467_holiday_does_not_expire_term : termExpiresToday true = false := by rfl

/-- c.1470 §1: access to a hearing is limited to persons authorized by law or
the judge. -/
def personMayAttendHearing (authorizedByLaw authorizedByJudge : Bool) : Bool :=
  authorizedByLaw || authorizedByJudge

theorem canon1470_hearing_attendance_requires_authority
    (law judge : Bool)
    (h : personMayAttendHearing law judge = true) : law = true \/ judge = true := by
  cases law <;> cases judge <;> simp [personMayAttendHearing] at h ⊢

/-- c.1471: an interpreter designated by the judge is required when an
interrogated person uses a language unknown to the judge or parties. -/
def interpreterRequired (languageUnknown : Bool) : Bool := languageUnknown

def interrogationLanguageValid (languageUnknown interpreterSwornAndAppointed : Bool) : Bool :=
  !languageUnknown || interpreterSwornAndAppointed

theorem canon1471_unknown_language_requires_designated_interpreter
    (interpreter : Bool)
    (h : interrogationLanguageValid true interpreter = true) : interpreter = true := by
  simpa [interrogationLanguageValid] using h

/-- c.1472 §2: each leaf of the acts must be both numbered and authenticated. -/
def actPageValid (numbered authenticated : Bool) : Bool := numbered && authenticated

theorem canon1472_act_page_requires_number_and_authentication
    (numbered authenticated : Bool)
    (h : actPageValid numbered authenticated = true) :
    numbered = true /\ authenticated = true := by
  cases numbered <;> cases authenticated <;> simp [actPageValid] at h ⊢

/-- c.1473: inability or refusal to sign is entered into the record by the
notary; the event is not silently represented as a signature. -/
def signatureStatusValid (canSign didSign refusalOrInabilityRecorded : Bool) : Bool :=
  if canSign then didSign else refusalOrInabilityRecorded

theorem canon1473_refusal_or_inability_must_be_recorded
    (recorded : Bool)
    (h : signatureStatusValid false false recorded = true) : recorded = true := by
  simpa [signatureStatusValid] using h

/-- c.1474 §1: an appeal transmits an authentic copy of the acts to the higher
tribunal. -/
def appealActsTransmissionValid (appeal : Bool) (notariallyAuthenticatedCopy : Bool) : Bool :=
  !appeal || notariallyAuthenticatedCopy

theorem canon1474_appeal_requires_authenticated_acts_copy
    (copyAuthenticated : Bool)
    (h : appealActsTransmissionValid true copyAuthenticated = true) :
    copyAuthenticated = true := by simpa [appealActsTransmissionValid] using h

/-- c.1475 §2: a notary or chancellor may not release acts or case documents
without a mandate from the judge. -/
def tribunalDocumentMayBeReleased (judgeMandate : Bool) : Bool := judgeMandate

theorem canon1475_document_release_requires_judge_mandate
    (mandate : Bool)
    (h : tribunalDocumentMayBeReleased mandate = true) : mandate = true := h

/-- c.1476: baptized and unbaptized persons may bring a judicial action; a
party legitimately cited is bound to answer. -/
inductive BaptismalStatus where
  | baptized | unbaptized
  deriving DecidableEq, Repr

def mayBringCanonicalAction (_ : BaptismalStatus) : Bool := true

theorem canon1476_unbaptized_person_may_act :
    mayBringCanonicalAction .unbaptized = true := by rfl

def citedRespondentMustAnswer (legitimatelyCited : Bool) : Bool := legitimatelyCited

theorem canon1476_legitimately_cited_respondent_must_answer
    (cited : Bool) (h : citedRespondentMustAnswer cited = true) : cited = true := h

/-- c.1477: constituting an advocate or procurator does not itself remove a
party's duty to appear personally when the law or judge requires it. -/
def representedPartyMustAppear (personallyRequired : Bool) : Bool := personallyRequired

theorem canon1477_representation_does_not_waive_required_personal_appearance
    (required : Bool) (h : representedPartyMustAppear required = true) : required = true := h

/-- c.1478 §1: minors and persons lacking reason act through their legal
representatives, subject to the canon's exceptions for spiritual causes. -/
def minorMayActIndependently (hasUseOfReason spiritualCause : Bool) : Bool :=
  hasUseOfReason && spiritualCause

theorem canon1478_minor_without_capacity_uses_representative
    (spiritualCause : Bool) : minorMayActIndependently false spiritualCause = false := by
  cases spiritualCause <;> rfl

/-- c.1480: a juridic person appears through its legitimate representative;
in a representative's default or negligence, the ordinary may appear for it. -/
def juridicPersonRepresentationValid (legitimateRepresentative ordinaryCuresDefault : Bool) : Bool :=
  legitimateRepresentative || ordinaryCuresDefault

theorem canon1480_default_requires_ordinary_substitution
    (ordinarySubstitution : Bool)
    (h : juridicPersonRepresentationValid false ordinarySubstitution = true) :
    ordinarySubstitution = true := by simpa [juridicPersonRepresentationValid] using h

/-- c.1481 §2: an accused in a penal trial must always have counsel, chosen
by the accused or appointed by the judge. -/
def penalAccusedHasAdvocate (accusedAppointedAdvocate judgeAppointedAdvocate : Bool) : Bool :=
  accusedAppointedAdvocate || judgeAppointedAdvocate

theorem canon1481_penal_accused_requires_advocate
    (chosen appointed : Bool)
    (h : penalAccusedHasAdvocate chosen appointed = true) :
    chosen = true \/ appointed = true := by
  cases chosen <;> cases appointed <;> simp [penalAccusedHasAdvocate] at h ⊢

/-- c.1482 §1: a procurator cannot substitute another without express
authority; the rule does not limit a party's ability to appoint advocates. -/
def procuratorMaySubstitute (expressAuthority : Bool) : Bool := expressAuthority

theorem canon1482_substitution_requires_express_authority
    (authority : Bool)
    (h : procuratorMaySubstitute authority = true) : authority = true := h

/-- c.1483: an advocate is Catholic unless the diocesan bishop permits an
exception. -/
def advocateEligible (isCatholic bishopPermitsException : Bool) : Bool :=
  isCatholic || bishopPermitsException

theorem canon1483_nonCatholic_advocate_requires_bishop_permission
    (permission : Bool)
    (h : advocateEligible false permission = true) : permission = true := by
  simpa [advocateEligible] using h

/-- c.1484 §1: advocate and procurator deposit an authentic mandate before
undertaking the office. -/
def representativeMayUndertakeOffice (authenticMandateDeposited : Bool) : Bool :=
  authenticMandateDeposited

theorem canon1484_office_requires_authentic_mandate
    (mandate : Bool)
    (h : representativeMayUndertakeOffice mandate = true) : mandate = true := h

/-- c.1485: specified waivers and settlements require a special mandate. -/
def procuratorMayWaiveOrSettle (specialMandate : Bool) : Bool := specialMandate

theorem canon1485_special_mandate_required_for_waiver_or_settlement
    (mandate : Bool)
    (h : procuratorMayWaiveOrSettle mandate = true) : mandate = true := h

/-- c.1486 §1: removal of counsel takes effect upon notification; after joinder
of issue, the judge and opposing party are also notified. -/
def counselRemovalEffective (counselNotified : Bool) (issueJoined judgeAndOpponentNotified : Bool) : Bool :=
  counselNotified && (!issueJoined || judgeAndOpponentNotified)

theorem canon1486_post_joinder_removal_requires_all_notices
    (counsel issueJoined judgeOpponent : Bool)
    (h : counselRemovalEffective counsel issueJoined judgeOpponent = true) :
    counsel = true /\ (issueJoined = false \/ judgeOpponent = true) := by
  cases counsel <;> cases issueJoined <;> cases judgeOpponent <;>
    simp [counselRemovalEffective] at h ⊢

/-- c.1487: the judge may dismiss an advocate or procurator by decree for a
grave cause. -/
def courtMayDismissRepresentative (decree graveCause : Bool) : Bool := decree && graveCause

theorem canon1487_dismissal_requires_decree_and_grave_cause
    (decree grave : Bool)
    (h : courtMayDismissRepresentative decree grave = true) :
    decree = true /\ grave = true := by
  cases decree <;> cases grave <;> simp [courtMayDismissRepresentative] at h ⊢

/-- c.1488 §1: advocates and procurators may not buy a suit or bargain for an
excessive benefit or a share of the contested property. -/
def representativeFinancialConductPermitted (boughtSuit excessiveShareAgreement : Bool) : Bool :=
  !boughtSuit && !excessiveShareAgreement

theorem canon1488_buying_suit_is_forbidden :
    representativeFinancialConductPermitted true false = false := by rfl

theorem canon1488_excessive_share_agreement_is_forbidden :
    representativeFinancialConductPermitted false true = false := by rfl

/-- c.1489: counsel who betray their office for gifts or promises can be
excluded from advocacy and, where appropriate, punished. -/
def counselMayBeExcludedForBetrayal (officeBetrayedForGiftOrPromise : Bool) : Bool :=
  officeBetrayedForGiftOrPromise

theorem canon1489_gift_induced_betrayal_permits_exclusion :
    counselMayBeExcludedForBetrayal true = true := by rfl

/-- c.1491: a right is protected by an action unless law expressly provides
otherwise, and an exception remains a procedural defense. -/
def rightHasJudicialAction (rightExists expresslyExcluded : Bool) : Bool :=
  rightExists && !expresslyExcluded

theorem canon1491_existing_nonexcluded_right_has_action
    (excluded : Bool)
    (h : rightHasJudicialAction true excluded = true) : excluded = false := by
  cases excluded <;> simp [rightHasJudicialAction] at h ⊢

/-- c.1492 §1: actions extinguish by prescription except actions concerning
the status of persons, which never do. -/
def actionExtinguishedByPrescription (statusOfPersons elapsedBeyondPrescription : Bool) : Bool :=
  !statusOfPersons && elapsedBeyondPrescription

theorem canon1492_statusActionNeverExtinguishedByPrescription (elapsed : Bool) :
    actionExtinguishedByPrescription true elapsed = false := by
  cases elapsed <;> rfl

/-- c.1493: multiple actions may be joined against a respondent when they do
not conflict with one another. -/
def multipleActionsMayBeJoined (actionsNonconflicting : Bool) : Bool := actionsNonconflicting

theorem canon1493_conflicting_actions_cannot_be_joined
    (nonconflicting : Bool)
    (h : multipleActionsMayBeJoined nonconflicting = true) : nonconflicting = true := h

/-- c.1494 §2: a counter-counterclaim is not admitted. -/
def counterCounterclaimAdmissible : Bool := false

theorem canon1494_counter_counterclaim_is_excluded :
    counterCounterclaimAdmissible = false := by rfl

/-- c.1495: a counterclaim is proposed before the judge who is hearing the
original action. -/
def counterclaimForumValid (sameJudgeAsOriginalAction : Bool) : Bool := sameJudgeAsOriginalAction

theorem canon1495_counterclaim_uses_original_action_judge
    (sameJudge : Bool)
    (h : counterclaimForumValid sameJudge = true) : sameJudge = true := h

/-- c.1496: precautionary seizure or an injunction requires probable evidence
of a right and imminent harm if relief is withheld. -/
def precautionaryReliefAvailable (probableRight imminentHarm : Bool) : Bool :=
  probableRight && imminentHarm

theorem canon1496_precautionary_relief_requires_right_and_imminent_harm
    (right harm : Bool)
    (h : precautionaryReliefAvailable right harm = true) :
    right = true /\ harm = true := by
  cases right <;> cases harm <;> simp [precautionaryReliefAvailable] at h ⊢

/-- c.1497 §1: seizure to secure a debt requires the creditor's right to be
sufficiently established. -/
def debtSeizureAvailable (creditorRightSufficientlyEstablished : Bool) : Bool :=
  creditorRightSufficientlyEstablished

theorem canon1497_debt_seizure_requires_established_creditor_right
    (established : Bool)
    (h : debtSeizureAvailable established = true) : established = true := h

/-- c.1498: precautionary seizure or inhibition is unavailable when the feared
damage can be repaired by another means and adequate security is available. -/
def precautionaryReliefNecessary (damageOtherwiseReparable adequateSecurity : Bool) : Bool :=
  !damageOtherwiseReparable || !adequateSecurity

theorem canon1498_reparable_damage_with_security_blocks_precautionary_relief :
    precautionaryReliefNecessary true true = false := by rfl

/-- c.1499: the judge may require prior security for damages from the person
receiving precautionary relief when that person's right is not established. -/
def securityMayBeRequired (rightEstablished : Bool) : Bool := !rightEstablished

theorem canon1499_unestablished_right_allows_security_requirement :
    securityMayBeRequired false = true := by rfl

/-- c.1500: the nature and force of possessory actions follow the civil law
of the place where the property is situated. -/
def possessoryRuleSourceIsSitusCivilLaw (propertySitusKnown : Bool) : Bool := propertySitusKnown

theorem canon1500_possessory_action_uses_law_of_property_situs
    (situsKnown : Bool)
    (h : possessoryRuleSourceIsSitusCivilLaw situsKnown = true) : situsKnown = true := h

/-- c.1502: an action is introduced by a libellus submitted to the competent
judge. -/
def writtenLibellusIntroducesAction (submittedToCompetentJudge : Bool) : Bool :=
  submittedToCompetentJudge

theorem canon1502_action_requires_libellus_at_competent_judge
    (submitted : Bool)
    (h : writtenLibellusIntroducesAction submitted = true) : submitted = true := h

/-- c.1503 §1: an oral petition is permitted only where the plaintiff is
prevented from filing in writing or the cause is easy to investigate. -/
def oralPetitionMayBeAdmitted (plaintiffPrevented causeEasyToInvestigate : Bool) : Bool :=
  plaintiffPrevented || causeEasyToInvestigate

theorem canon1503_oral_petition_requires_exceptional_circumstance
    (prevented easy : Bool)
    (h : oralPetitionMayBeAdmitted prevented easy = true) :
    prevented = true \/ easy = true := by
  cases prevented <;> cases easy <;> simp [oralPetitionMayBeAdmitted] at h ⊢

/-- c.1503 §2: the notary records an oral petition in writing, reads it to
the petitioner, and obtains approval. -/
def oralPetitionRecordValid (written readToPetitioner petitionerApproved : Bool) : Bool :=
  written && readToPetitioner && petitionerApproved

theorem canon1503_oral_petition_requires_record_reading_and_approval
    (written read approved : Bool)
    (h : oralPetitionRecordValid written read approved = true) :
    written = true /\ read = true /\ approved = true := by
  cases written <;> cases read <;> cases approved <;>
    simp [oralPetitionRecordValid] at h ⊢

/-- c.1504: each listed libellus element is an independent admissibility
condition: tribunal and parties, legal and factual basis, signature and date,
and respondent's domicile. -/
structure LibellusRequirements where
  tribunalAndRequestedReliefIdentified : Bool
  partiesIdentified : Bool
  legalAndFactualBasisStated : Bool
  signedDatedAndLocated : Bool
  respondentDomicileStated : Bool
  deriving DecidableEq, Repr

def libellusMeetsCanon1504 (r : LibellusRequirements) : Bool :=
  r.tribunalAndRequestedReliefIdentified && r.partiesIdentified &&
    r.legalAndFactualBasisStated && r.signedDatedAndLocated && r.respondentDomicileStated

theorem canon1504_admissible_libellus_contains_every_required_element
    (r : LibellusRequirements) (h : libellusMeetsCanon1504 r = true) :
    r.tribunalAndRequestedReliefIdentified = true /\ r.partiesIdentified = true /\
    r.legalAndFactualBasisStated = true /\ r.signedDatedAndLocated = true /\
    r.respondentDomicileStated = true := by
  cases r with
  | mk forum parties basis signature domicile =>
      cases forum <;> cases parties <;> cases basis <;> cases signature <;>
        cases domicile <;> simp [libellusMeetsCanon1504] at h ⊢

/-- c.1505 §1: the judge reviews both tribunal competence and the plaintiff's
legal standing before admitting the libellus. -/
def libellusMayBeAdmitted (competentTribunal plaintiffHasStanding : Bool) : Bool :=
  competentTribunal && plaintiffHasStanding

theorem canon1505_admission_requires_competence_and_standing
    (competent standing : Bool)
    (h : libellusMayBeAdmitted competent standing = true) :
    competent = true /\ standing = true := by
  cases competent <;> cases standing <;> simp [libellusMayBeAdmitted] at h ⊢

/-- c.1505 §2 gives four stated grounds for rejecting the libellus. -/
def libellusRejectionGround (incompetent noStanding missingRequiredForm noFoundation : Bool) : Bool :=
  incompetent || noStanding || missingRequiredForm || noFoundation

theorem canon1505_rejection_requires_a_stated_ground
    (incompetent noStanding missingForm noFoundation : Bool)
    (h : libellusRejectionGround incompetent noStanding missingForm noFoundation = true) :
    incompetent = true \/ noStanding = true \/ missingForm = true \/ noFoundation = true := by
  cases incompetent <;> cases noStanding <;> cases missingForm <;> cases noFoundation <;>
    simp [libellusRejectionGround] at h ⊢

theorem canon1505_incompetent_tribunal_is_rejection_ground :
    libellusRejectionGround true false false false = true := by rfl

theorem canon1505_missing_standing_is_rejection_ground :
    libellusRejectionGround false true false false = true := by rfl

theorem canon1505_missing_required_form_is_rejection_ground :
    libellusRejectionGround false false true false = true := by rfl

theorem canon1505_no_foundation_is_rejection_ground :
    libellusRejectionGround false false false true = true := by rfl

/-- c.1505 §4: rejection can be challenged by a reasoned recourse within ten
usable days. -/
def libellusRejectionRecourseInTime (usableDaysElapsed : Nat) : Bool :=
  decide (usableDaysElapsed ≤ 10)

theorem canon1505_tenth_day_recourse_is_timely :
    libellusRejectionRecourseInTime 10 = true := by decide

theorem canon1505_eleventh_day_recourse_is_late :
    libellusRejectionRecourseInTime 11 = false := by decide

/-- c.1506: if no admission or rejection decree is issued within one month,
the party may request that the cause be declared admitted. -/
def libellusDeemedAdmittedOnRequest (monthsWithoutDecree : Nat)
    (partyRequestsAdmission : Bool) : Bool :=
  decide (monthsWithoutDecree ≥ 1) && partyRequestsAdmission

theorem canon1506_one_month_without_decree_allows_admission_request :
    libellusDeemedAdmittedOnRequest 1 true = true := by decide

theorem canon1506_no_admission_request_means_not_deemed_admitted :
    libellusDeemedAdmittedOnRequest 1 false = false := by decide

/-- c.1507 §1: admission entails citation of the other parties to joinder of
issue, unless the law provides otherwise. -/
def citationRequiredAfterAdmission (libellusAdmitted lawException : Bool) : Bool :=
  libellusAdmitted && !lawException

theorem canon1507_admission_requires_citation_absent_exception :
    citationRequiredAfterAdmission true false = true := by rfl

/-- c.1507 §1: the citation decree specifies one response route for settling
   the issues: a written response or appearance before the judge. -/
def citationResponseMethodSelected (writtenResponseSelected appearsToSettleDoubts : Bool) : Bool :=
  writtenResponseSelected != appearsToSettleDoubts

theorem canon1507_written_response_is_a_selected_response_route :
    citationResponseMethodSelected true false = true := by rfl

theorem canon1507_appearance_to_settle_doubts_is_a_selected_response_route :
    citationResponseMethodSelected false true = true := by rfl

/-- c.1507 §1: written replies can be followed by a new decree ordering
   appearance when the judge finds a meeting necessary. This is a permission. -/
def furtherAppearanceDecreePermitted (writtenResponses judgeFindsMeetingNecessary : Bool) : Bool :=
  writtenResponses && judgeFindsMeetingNecessary

theorem canon1507_new_appearance_decree_is_permitted_after_written_replies_when_necessary :
    furtherAppearanceDecreePermitted true true = true := by rfl

theorem canon1507_new_appearance_decree_is_not_permitted_without_necessity :
    furtherAppearanceDecreePermitted true false = false := by rfl

/-- c.1507 §2: after deemed admission under c.1506, the citation decree is
issued within twenty days of the admission request. -/
def citationDecreeInTime (decreeIssued : Bool) (elapsedDays : Nat) : Bool :=
  decreeIssued && decide (elapsedDays ≤ 20)

theorem canon1507_twentieth_day_citation_is_timely :
    citationDecreeInTime true 20 = true := by decide

theorem canon1507_twenty_first_day_citation_exceeds_period :
    citationDecreeInTime true 21 = false := by decide

/-- c.1507 §3: parties who appear before the judge to conduct the cause need
not be separately cited; the appearance is recorded by the actuary. -/
def separateCitationRequired (partiesAppearedBeforeJudge : Bool) : Bool :=
  !partiesAppearedBeforeJudge

theorem canon1507_appearance_waives_separate_citation :
    separateCitationRequired true = false := by rfl

/-- c.1507 §3: the actuary records actual appearance in the acts. -/
def appearanceRecordDuty (partiesAppearedBeforeJudge actuaryRecordsAppearance : Bool) : Bool :=
  !partiesAppearedBeforeJudge || actuaryRecordsAppearance

theorem canon1507_appearance_requires_actuary_record
    (actuaryRecordsAppearance : Bool)
    (h : appearanceRecordDuty true actuaryRecordsAppearance = true) :
    actuaryRecordsAppearance = true := by
  simpa [appearanceRecordDuty] using h

/-- c.1508: citation is notified to the respondent and other persons who must
appear; the libellus accompanies it unless the judge states a grave reason. -/
def citationNoticeValid (respondentNotified otherRequiredPersonsNotified : Bool)
    (libellusAttached graveReasonForOmission : Bool) : Bool :=
  respondentNotified && otherRequiredPersonsNotified && (libellusAttached || graveReasonForOmission)

theorem canon1508_citation_requires_notice_and_petition_or_grave_reason
    (respondent others attached graveReason : Bool)
    (h : citationNoticeValid respondent others attached graveReason = true) :
    respondent = true /\ others = true /\ (attached = true \/ graveReason = true) := by
  cases respondent <;> cases others <;> cases attached <;> cases graveReason <;>
    simp [citationNoticeValid] at h ⊢

/-- c.1509: the fact and means of notification must be shown in the acts. -/
def notificationProvedInActs (factOfNoticeRecorded meansRecorded : Bool) : Bool :=
  factOfNoticeRecorded && meansRecorded

theorem canon1509_notification_requires_record_of_fact_and_means
    (fact means : Bool)
    (h : notificationProvedInActs fact means = true) :
    fact = true /\ means = true := by
  cases fact <;> cases means <;> simp [notificationProvedInActs] at h ⊢

/-- c.1510: a respondent who refuses or obstructs delivery is nevertheless
treated as lawfully cited. -/
def refusalCountsAsCitation (deliveryRefused orObstructed : Bool) : Bool :=
  deliveryRefused || orObstructed

theorem canon1510_refusal_to_receive_counts_as_citation :
    refusalCountsAsCitation true false = true := by rfl

theorem canon1510_obstructing_delivery_counts_as_citation :
    refusalCountsAsCitation false true = true := by rfl

/-- c.1511: citation not legitimately notified invalidates the process acts,
except when parties appeared under c.1507 §3. -/
def actsValidAfterCitation (legitimateNotice partiesAppeared : Bool) : Bool :=
  legitimateNotice || partiesAppeared

theorem canon1511_bad_notice_without_appearance_invalidates_acts :
    actsValidAfterCitation false false = false := by rfl

theorem canon1511_appearance_saves_notice_exception :
    actsValidAfterCitation false true = true := by rfl

/-- c.1512: legitimate citation or appearance begins the pending cause and
attaches jurisdiction to the otherwise competent court. -/
def causePending (legitimateCitation partiesAppeared : Bool) : Bool :=
  legitimateCitation || partiesAppeared

theorem canon1512_legitimate_citation_begins_pending_cause :
    causePending true false = true := by rfl

/-- c.1513: joinder of issue occurs by judicial decree defining the dispute
from the parties' petitions and responses. -/
def issueJoined (judgeDecree termsFromPetitionsAndResponses : Bool) : Bool :=
  judgeDecree && termsFromPetitionsAndResponses

theorem canon1513_issue_joining_requires_decree_and_party_pleadings
    (decree pleadings : Bool)
    (h : issueJoined decree pleadings = true) :
    decree = true /\ pleadings = true := by
  cases decree <;> cases pleadings <;> simp [issueJoined] at h ⊢

/-- c.1514: settled terms of the dispute change only by a new decree, for a
grave cause, on a party's request after hearing the parties. -/
def issueTermsMayChange (newDecree graveCause partyRequests partiesHeard : Bool) : Bool :=
  newDecree && graveCause && partyRequests && partiesHeard

theorem canon1514_changed_issue_terms_require_all_four_gates
    (decree grave request heard : Bool)
    (h : issueTermsMayChange decree grave request heard = true) :
    decree = true /\ grave = true /\ request = true /\ heard = true := by
  cases decree <;> cases grave <;> cases request <;> cases heard <;>
    simp [issueTermsMayChange] at h ⊢

/-- c.1516: after joinder of issue the judge fixes an appropriate period for
proposing and completing proof. -/
def judgeMustSetProofPeriod (issueJoined periodFixed : Bool) : Bool :=
  issueJoined && periodFixed

theorem canon1516_issue_joining_requires_proof_period
    (periodFixed : Bool)
    (h : judgeMustSetProofPeriod true periodFixed = true) : periodFixed = true := by
  simpa [judgeMustSetProofPeriod] using h

/-- c.1526 §1: the burden of proof falls on the party who asserts the fact. -/
inductive ProofBurden where
  | plaintiff | respondent | none
  deriving DecidableEq, Repr

def burdenForAssertion (assertedByPlaintiff : Bool) : ProofBurden :=
  if assertedByPlaintiff then .plaintiff else .respondent

theorem canon1526_plaintiff_asserting_fact_carries_its_proof_burden :
    burdenForAssertion true = .plaintiff := by rfl

theorem canon1526_respondent_asserting_fact_carries_its_proof_burden :
    burdenForAssertion false = .respondent := by rfl

/-- c.1526 §2: presumed and admitted facts need no proof unless law or the
judge requires proof nevertheless. -/
def proofIsRequired (factPresumed factAdmitted specialProofRequired : Bool) : Bool :=
  specialProofRequired || !(factPresumed || factAdmitted)

theorem canon1526_presumed_fact_needs_no_proof_absent_special_order :
    proofIsRequired true false false = false := by rfl

theorem canon1526_admitted_fact_needs_no_proof_absent_special_order :
    proofIsRequired false true false = false := by rfl

theorem canon1526_special_order_can_require_proof_of_admitted_fact :
    proofIsRequired false true true = true := by rfl

/-- c.1529: proof is not gathered before joinder of issue except for a grave
cause. -/
def proofMayBeGathered (issueJoined graveCause : Bool) : Bool := issueJoined || graveCause

theorem canon1529_no_pre_joinder_proof_without_grave_cause :
    proofMayBeGathered false false = false := by rfl

theorem canon1529_grave_cause_allows_pre_joinder_proof :
    proofMayBeGathered false true = true := by rfl

/-- c.1530: the judge may interrogate parties to discover truth and must do so
when requested or needed to prove a fact of public interest. -/
def judgeMayInterrogateParties : Bool := true

def judgeMustInterrogateParties (partyRequests publicFactNeedsProof : Bool) : Bool :=
  partyRequests || publicFactNeedsProof

theorem canon1530_judge_may_interrogate_to_find_truth :
    judgeMayInterrogateParties = true := by rfl

theorem canon1530_party_request_requires_interrogation :
    judgeMustInterrogateParties true false = true := by rfl

/-- c.1531 §1: a party lawfully interrogated must answer and state the truth
fully. -/
def partyAnswerDuty (lawfullyInterrogated answeredFullyAndTruthfully : Bool) : Bool :=
  !lawfullyInterrogated || answeredFullyAndTruthfully

theorem canon1531_lawful_interrogation_requires_full_truthful_answer
    (answer : Bool)
    (h : partyAnswerDuty true answer = true) : answer = true := by
  simpa [partyAnswerDuty] using h

/-- c.1535: a party's assertion before a competent judge concerning the matter
of the case is a judicial confession whether spontaneous or elicited. -/
def judicialConfession (competentJudge concernsCaseMatter madeInCourt : Bool) : Bool :=
  competentJudge && concernsCaseMatter && madeInCourt

theorem canon1535_judicial_confession_requires_jurisdictional_and_case_nexus
    (judge matter inCourt : Bool)
    (h : judicialConfession judge matter inCourt = true) :
    judge = true /\ matter = true /\ inCourt = true := by
  cases judge <;> cases matter <;> cases inCourt <;>
    simp [judicialConfession] at h ⊢

/-- c.1536 §1: in a private case with no public good at stake, one party's
judicial confession relieves the others from proof. -/
def judicialConfessionRelievesOpposingProof (privateMatter confession publicGoodAtStake : Bool) : Bool :=
  privateMatter && confession && !publicGoodAtStake

theorem canon1536_private_confession_without_public_good_relaxes_other_proof :
    judicialConfessionRelievesOpposingProof true true false = true := by rfl

theorem canon1536_public_good_prevents_automatic_proof_relief :
    judicialConfessionRelievesOpposingProof true true true = false := by rfl

/-- c.1538: a confession or other declaration has no force if made in factual
error, by force, or from grave fear. -/
def partyDeclarationHasForce (factError force graveFear : Bool) : Bool :=
  !factError && !force && !graveFear

theorem canon1538_fact_error_invalidates_declaration :
    partyDeclarationHasForce true false false = false := by rfl

theorem canon1538_force_invalidates_declaration :
    partyDeclarationHasForce false true false = false := by rfl

theorem canon1538_grave_fear_invalidates_declaration :
    partyDeclarationHasForce false false true = false := by rfl

/-- c.1539: proof by public or private documents is available in every kind
of trial. -/
inductive DocumentClass where
  | publicEcclesiastical | publicCivil | privateDocument
  deriving DecidableEq, Repr

def documentProofAdmissible (_ : DocumentClass) : Bool := true

theorem canon1539_each_document_class_can_be_proof (kind : DocumentClass) :
    documentProofAdmissible kind = true := by
  cases kind <;> rfl

/-- c.1540 §§1-3: public ecclesiastical documents are made by a public person
in ecclesiastical office following formalities; civil public status follows
the law of the place; remaining documents are private. -/
def ecclesiasticalDocumentPublic (publicPersonActingInOffice formalitiesObserved : Bool) : Bool :=
  publicPersonActingInOffice && formalitiesObserved

theorem canon1540_ecclesiastical_public_document_requires_official_form
    (publicPerson formalities : Bool)
    (h : ecclesiasticalDocumentPublic publicPerson formalities = true) :
    publicPerson = true /\ formalities = true := by
  cases publicPerson <;> cases formalities <;>
    simp [ecclesiasticalDocumentPublic] at h ⊢

/-- c.1541: a public document proves directly and principally the facts it
asserts unless contrary and evident evidence is produced. -/
def publicDocumentProvesAssertedFact (publicDocument contraryEvidentProof : Bool) : Bool :=
  publicDocument && !contraryEvidentProof

theorem canon1541_public_document_proves_asserted_fact_absent_rebuttal :
    publicDocumentProvesAssertedFact true false = true := by rfl

theorem canon1541_contrary_evident_proof_rebuts_public_document :
    publicDocumentProvesAssertedFact true true = false := by rfl

/-- c.1542: an acknowledged private document has probative force against its
author or subscriber. -/
def privateDocumentProvesAgainstAuthor (acknowledgedByAuthor : Bool) : Bool :=
  acknowledgedByAuthor

theorem canon1542_acknowledged_private_document_binds_author
    (acknowledged : Bool)
    (h : privateDocumentProvesAgainstAuthor acknowledged = true) : acknowledged = true := h

/-- c.1544: a document has judicial probative force only as an original or an
authenticated copy retained by the tribunal. -/
def documentHasJudicialProbativeForce (original authenticatedCopy : Bool) : Bool :=
  original || authenticatedCopy

theorem canon1544_document_requires_original_or_authenticated_copy
    (original copy : Bool)
    (h : documentHasJudicialProbativeForce original copy = true) :
    original = true \/ copy = true := by
  cases original <;> cases copy <;>
    simp [documentHasJudicialProbativeForce] at h ⊢

/-- c.1546 §1: a party need not produce a document whose disclosure risks
harm or violates protected secrecy. -/
def documentProductionRequired (disclosureRisksHarm orSecretProtected : Bool) : Bool :=
  !disclosureRisksHarm && !orSecretProtected

theorem canon1546_harmful_or_secret_document_need_not_be_disclosed
    (secret : Bool) : documentProductionRequired true secret = false := by
  cases secret <;> rfl

/-- c.1546 §2: when a safe excerpt can be produced, the judge may order only
that portion rather than the protected whole. -/
def safeDocumentExcerptMayBeOrdered (safePortionCanBeSeparated : Bool) : Bool :=
  safePortionCanBeSeparated

theorem canon1546_safe_excerpt_permits_limited_production :
    safeDocumentExcerptMayBeOrdered true = true := by rfl

/-- c.1547: witness proof is admissible in every cause under judicial
moderation. -/
def witnessProofAdmissible (judgeModerates : Bool) : Bool := judgeModerates

theorem canon1547_witness_proof_requires_judicial_moderation
    (moderated : Bool)
    (h : witnessProofAdmissible moderated = true) : moderated = true := h

/-- c.1548 §1: witnesses must tell the truth when lawfully interrogated. -/
def witnessTruthDuty (lawfullyInterrogated truthfulAnswer : Bool) : Bool :=
  !lawfullyInterrogated || truthfulAnswer

theorem canon1548_lawfully_interrogated_witness_must_answer_truthfully
    (truthful : Bool)
    (h : witnessTruthDuty true truthful = true) : truthful = true := by
  simpa [witnessTruthDuty] using h

/-- c.1549: anyone may be a witness unless expressly excluded in whole or in
part by law. -/
def personMayBeWitness (expresslyExcluded : Bool) : Bool := !expresslyExcluded

theorem canon1549_expressly_excluded_person_cannot_testify :
    personMayBeWitness true = false := by rfl

/-- c.1550 §1: a child under fourteen is not ordinarily admitted as a witness,
but may be heard if the judge finds it necessary. -/
def underFourteenWitnessMayBeHeard (necessaryToHear : Bool) : Bool := necessaryToHear

theorem canon1550_under_fourteen_witness_requires_necessity
    (necessary : Bool)
    (h : underFourteenWitnessMayBeHeard necessary = true) : necessary = true := h

/-- c.1552 §1: names and domiciles of proposed witnesses are supplied to the
tribunal. -/
def witnessListAdequate (namesSupplied domicilesSupplied : Bool) : Bool :=
  namesSupplied && domicilesSupplied

theorem canon1552_witness_offer_requires_names_and_domiciles
    (names domiciles : Bool)
    (h : witnessListAdequate names domiciles = true) :
    names = true /\ domiciles = true := by
  cases names <;> cases domiciles <;> simp [witnessListAdequate] at h ⊢

/-- c.1553: the judge controls excessive numbers of witnesses. -/
def witnessCountWithinJudicialLimit (withinJudicialLimit : Bool) : Bool :=
  withinJudicialLimit

theorem canon1553_excessive_witness_count_may_be_restrained :
    witnessCountWithinJudicialLimit false = false := by rfl

/-- c.1556: a witness is cited by a judicial decree that is legitimately
notified to that witness. -/
def witnessCitationValid (judicialDecree legitimatelyNotified : Bool) : Bool :=
  judicialDecree && legitimatelyNotified

theorem canon1556_witness_citation_requires_decree_and_notice
    (decree notice : Bool)
    (h : witnessCitationValid decree notice = true) :
    decree = true /\ notice = true := by
  cases decree <;> cases notice <;> simp [witnessCitationValid] at h ⊢

/-- c.1557: a duly cited witness appears or gives the judge a reason for
absence. -/
def citedWitnessDutySatisfied (appeared absenceExplained : Bool) : Bool :=
  appeared || absenceExplained

theorem canon1557_cited_witness_must_appear_or_explain_absence
    (appeared explained : Bool)
    (h : citedWitnessDutySatisfied appeared explained = true) :
    appeared = true \/ explained = true := by
  cases appeared <;> cases explained <;>
    simp [citedWitnessDutySatisfied] at h ⊢

/-- c.1559: the parties do not attend witness examination unless the judge
admits them, especially in a private-interest cause. -/
def partiesMayAttendWitnessExam (judgeAdmitsParties : Bool) : Bool := judgeAdmitsParties

theorem canon1559_party_attendance_requires_judicial_admission
    (admitted : Bool)
    (h : partiesMayAttendWitnessExam admitted = true) : admitted = true := h

/-- c.1560 §1: witnesses are examined one at a time. -/
def witnessExaminedIndividually (examinedAlone : Bool) : Bool := examinedAlone

theorem canon1560_witness_examination_is_individual :
    witnessExaminedIndividually true = true := by rfl

/-- c.1561: examination is conducted by the judge, delegate, or auditor with
the notary present. -/
def witnessExamValid (authorizedExaminer notaryPresent : Bool) : Bool :=
  authorizedExaminer && notaryPresent

theorem canon1561_witness_exam_requires_examiner_and_notary
    (examiner notary : Bool)
    (h : witnessExamValid examiner notary = true) :
    examiner = true /\ notary = true := by
  cases examiner <;> cases notary <;> simp [witnessExamValid] at h ⊢

/-- c.1562: the judge reminds the witness of the duty to tell the whole and
only the truth; the oath is administered unless the witness refuses. -/
def witnessOathStatusValid (truthDutyExplained oathAdministered oathRefused : Bool) : Bool :=
  truthDutyExplained && (oathAdministered || oathRefused)

theorem canon1562_truth_duty_and_oath_or_refusal_are_recorded
    (reminded sworn refused : Bool)
    (h : witnessOathStatusValid reminded sworn refused = true) :
    reminded = true /\ (sworn = true \/ refused = true) := by
  cases reminded <;> cases sworn <;> cases refused <;>
    simp [witnessOathStatusValid] at h ⊢

/-- c.1564: witness questions are brief, clear, age-appropriate, non-leading,
and address one matter at a time. -/
def witnessQuestionProper (brief clear appropriate nonLeading singleMatter : Bool) : Bool :=
  brief && clear && appropriate && nonLeading && singleMatter

theorem canon1564_proper_question_satisfies_all_form_constraints
    (brief clear appropriate nonLeading singleMatter : Bool)
    (h : witnessQuestionProper brief clear appropriate nonLeading singleMatter = true) :
    brief = true /\ clear = true /\ appropriate = true /\ nonLeading = true /\
      singleMatter = true := by
  cases brief <;> cases clear <;> cases appropriate <;> cases nonLeading <;>
    cases singleMatter <;> simp [witnessQuestionProper] at h ⊢

/-- c.1565: questions are not disclosed in advance unless a justified memory
exception is granted by the judge. -/
def advanceWitnessQuestionDisclosureAllowed (memoryExceptionGranted : Bool) : Bool :=
  memoryExceptionGranted

theorem canon1565_advance_question_disclosure_requires_exception
    (exception : Bool)
    (h : advanceWitnessQuestionDisclosureAllowed exception = true) : exception = true := h

/-- c.1567 §1: testimony is reduced to writing by the notary and records the
words given, at least as to the substance of the case. -/
def testimonyRecordValid (notaryRecorded substancePreserved : Bool) : Bool :=
  notaryRecorded && substancePreserved

theorem canon1567_testimony_record_requires_notary_and_substance
    (notary substance : Bool)
    (h : testimonyRecordValid notary substance = true) :
    notary = true /\ substance = true := by
  cases notary <;> cases substance <;> simp [testimonyRecordValid] at h ⊢

/-- c.1569 §1-2: the witness reviews or hears the recorded deposition, then
the witness, judge, and notary sign the act. -/
def depositionActValid (witnessReviewed witnessSigned judgeSigned notarySigned : Bool) : Bool :=
  witnessReviewed && witnessSigned && judgeSigned && notarySigned

theorem canon1569_deposition_act_requires_review_and_all_signatures
    (reviewed witness judge notary : Bool)
    (h : depositionActValid reviewed witness judge notary = true) :
    reviewed = true /\ witness = true /\ judge = true /\ notary = true := by
  cases reviewed <;> cases witness <;> cases judge <;> cases notary <;>
    simp [depositionActValid] at h ⊢

/-- c.1572: the judge assesses credibility by character, source of knowledge,
consistency, and corroboration. -/
structure WitnessCredibilityFactors where
  testimonialLettersNeeded : Bool
  testimonialLettersObtained : Bool
  characterConsidered : Bool
  personalKnowledgeConsidered : Bool
  consistencyConsidered : Bool
  corroborationConsidered : Bool
  deriving DecidableEq, Repr

def credibilityAssessmentComplete (f : WitnessCredibilityFactors) : Bool :=
  (!f.testimonialLettersNeeded || f.testimonialLettersObtained) &&
    f.characterConsidered && f.personalKnowledgeConsidered &&
    f.consistencyConsidered && f.corroborationConsidered

theorem canon1572_complete_credibility_review_checks_all_factors
    (f : WitnessCredibilityFactors) (h : credibilityAssessmentComplete f = true) :
    (f.testimonialLettersNeeded = true -> f.testimonialLettersObtained = true) /\
      (f.characterConsidered = true /\ f.personalKnowledgeConsidered = true /\
        f.consistencyConsidered = true /\ f.corroborationConsidered = true) := by
  cases f with
  | mk lettersNeeded lettersObtained character knowledge consistency corroboration =>
      cases lettersNeeded <;> cases lettersObtained <;> cases character <;>
        cases knowledge <;> cases consistency <;> cases corroboration <;>
        simp [credibilityAssessmentComplete] at h ⊢

/-- c.1573: one witness ordinarily cannot establish full proof unless the
witness is qualified and testifies to official acts or matters. -/
def singleWitnessFullProof (qualifiedWitness officialMatter : Bool) : Bool :=
  qualifiedWitness && officialMatter

theorem canon1573_single_witness_full_proof_requires_qualified_exception
    (qualified official : Bool)
    (h : singleWitnessFullProof qualified official = true) :
    qualified = true /\ official = true := by
  cases qualified <;> cases official <;> simp [singleWitnessFullProof] at h ⊢

/-- c.1574: experts are used when law or the judge requires technical
examination or opinion. -/
def expertRequired (lawRequires : Bool) (judgeOrdersTechnicalOpinion : Bool) : Bool :=
  lawRequires || judgeOrdersTechnicalOpinion

theorem canon1574_law_or_judicial_order_requires_expert
    (law judge : Bool)
    (h : expertRequired law judge = true) : law = true \/ judge = true := by
  cases law <;> cases judge <;> simp [expertRequired] at h ⊢

/-- c.1575: the judge appoints experts after hearing the parties or their
proposed experts. -/
def expertAppointmentProcedurallyValid (judgeAppoints partiesHeard : Bool) : Bool :=
  judgeAppoints && partiesHeard

theorem canon1575_expert_appointment_requires_judicial_selection_and_hearing
    (judge parties : Bool)
    (h : expertAppointmentProcedurallyValid judge parties = true) :
    judge = true /\ parties = true := by
  cases judge <;> cases parties <;> simp [expertAppointmentProcedurallyValid] at h ⊢

/-- c.1577: the judge defines the expert's questions, supplies needed acts,
and fixes a deadline for the report. -/
def expertMandateComplete (questionsDefined actsSupplied deadlineFixed : Bool) : Bool :=
  questionsDefined && actsSupplied && deadlineFixed

theorem canon1577_expert_mandate_requires_questions_material_and_deadline
    (questions acts deadline : Bool)
    (h : expertMandateComplete questions acts deadline = true) :
    questions = true /\ acts = true /\ deadline = true := by
  cases questions <;> cases acts <;> cases deadline <;>
    simp [expertMandateComplete] at h ⊢

/-- c.1578 §1-2: experts give distinct signed reports unless the judge orders
one joint report; each report identifies its sources and methods. -/
def expertReportValid (individualOrAuthorizedJoint reportsSourcesAndMethods : Bool) : Bool :=
  individualOrAuthorizedJoint && reportsSourcesAndMethods

theorem canon1578_expert_report_requires_separate_or_authorized_joint_report_and_basis
    (reportForm sources : Bool)
    (h : expertReportValid reportForm sources = true) :
    reportForm = true /\ sources = true := by
  cases reportForm <;> cases sources <;> simp [expertReportValid] at h ⊢

/-- c.1579: the judge weighs the expert's conclusions with all other case
circumstances and must give reasons for accepting or rejecting them. -/
def expertConclusionDecisionReasoned (allCircumstancesConsidered reasonGiven : Bool) : Bool :=
  allCircumstancesConsidered && reasonGiven

theorem canon1579_expert_conclusion_requires_whole_record_and_reasons
    (wholeRecord reason : Bool)
    (h : expertConclusionDecisionReasoned wholeRecord reason = true) :
    wholeRecord = true /\ reason = true := by
  cases wholeRecord <;> cases reason <;>
    simp [expertConclusionDecisionReasoned] at h ⊢

/-- c.1581: parties may appoint private experts if the judge approves them. -/
def partyExpertMayParticipate (partyAppoints judgeApproves : Bool) : Bool :=
  partyAppoints && judgeApproves

theorem canon1581_private_expert_requires_judicial_approval
    (partyAppoints approved : Bool)
    (h : partyExpertMayParticipate partyAppoints approved = true) :
    partyAppoints = true /\ approved = true := by
  cases partyAppoints <;> cases approved <;>
    simp [partyExpertMayParticipate] at h ⊢

/-- c.1584-1585: a legal presumption shifts the burden of proof to the party
opposing the presumed fact. -/
def presumptionShiftsBurden (presumptionEstablished : Bool) : Bool := presumptionEstablished

theorem canon1585_legal_presumption_shifts_opposing_burden :
    presumptionShiftsBurden true = true := by rfl

/-- c.1586: a judge may not infer a nonstatutory presumption without a certain
and determinate fact connected to the disputed proposition. -/
def humanPresumptionPermitted (certainDeterminateFact connectedToDisputedFact : Bool) : Bool :=
  certainDeterminateFact && connectedToDisputedFact

theorem canon1586_nonstatutory_presumption_requires_certain_connected_fact
    (certain connected : Bool)
    (h : humanPresumptionPermitted certain connected = true) :
    certain = true /\ connected = true := by
  cases certain <;> cases connected <;>
    simp [humanPresumptionPermitted] at h ⊢

/-- c.1587: an incidental cause arises after citation and concerns a question
that, while not contained in the original libellus, is connected to the cause. -/
def incidentalCauseExists (causeCited connectedQuestion omittedFromLibellus : Bool) : Bool :=
  causeCited && connectedQuestion && omittedFromLibellus

theorem canon1587_incidental_cause_requires_citation_and_connected_question
    (cited connected omitted : Bool)
    (h : incidentalCauseExists cited connected omitted = true) :
    cited = true /\ connected = true /\ omitted = true := by
  cases cited <;> cases connected <;> cases omitted <;>
    simp [incidentalCauseExists] at h ⊢

/-- c.1588: an incidental petition identifies its connection to the principal
cause and is presented to the competent judge. -/
def incidentalPetitionValid (connectionStated competentJudge : Bool) : Bool :=
  connectionStated && competentJudge

theorem canon1588_incidental_petition_requires_connection_and_competent_judge
    (connection competent : Bool)
    (h : incidentalPetitionValid connection competent = true) :
    connection = true /\ competent = true := by
  cases connection <;> cases competent <;> simp [incidentalPetitionValid] at h ⊢

/-- c.1589: the judge promptly tests whether an incidental question has a
basis and whether it must be resolved before the definitive sentence. -/
def incidentalQuestionRequiresPreliminaryDecision (someBasis mustPrecedeFinalSentence : Bool) : Bool :=
  someBasis && mustPrecedeFinalSentence

theorem canon1589_incidental_preliminary_decision_requires_basis_and_need
    (basis precedes : Bool)
    (h : incidentalQuestionRequiresPreliminaryDecision basis precedes = true) :
    basis = true /\ precedes = true := by
  cases basis <;> cases precedes <;>
    simp [incidentalQuestionRequiresPreliminaryDecision] at h ⊢

/-- c.1590: an incidental issue is resolved by the oral contentious process
unless its gravity or another law calls for a different form. -/
def incidentalIssueMayUseOralProcess (noSpecialProcedure graveRequiresOtherwise : Bool) : Bool :=
  noSpecialProcedure && !graveRequiresOtherwise

theorem canon1590_grave_issue_may_exclude_oral_incidental_process :
    incidentalIssueMayUseOralProcess true true = false := by rfl

/-- c.1591: an interlocutory decree or sentence may be corrected or revoked
for a just cause before the principal cause ends. -/
def interlocutoryDecisionMayChange (principalCauseOpen justCause : Bool) : Bool :=
  principalCauseOpen && justCause

theorem canon1591_interlocutory_change_requires_open_cause_and_just_cause
    (causeOpen justCause : Bool)
    (h : interlocutoryDecisionMayChange causeOpen justCause = true) :
    causeOpen = true ∧ justCause = true := by
  cases causeOpen <;> cases justCause <;>
    simp [interlocutoryDecisionMayChange] at h ⊢

/-- c.1592: a respondent who does not appear after valid citation may be
declared absent only after the judge verifies service and the absence lacks a
valid excuse. -/
def respondentAbsenceMayBeDeclared (validCitation lacksValidExcuse : Bool) : Bool :=
  validCitation && lacksValidExcuse

theorem canon1592_absence_declaration_requires_valid_service_and_no_excuse
    (cited noExcuse : Bool)
    (h : respondentAbsenceMayBeDeclared cited noExcuse = true) :
    cited = true /\ noExcuse = true := by
  cases cited <;> cases noExcuse <;> simp [respondentAbsenceMayBeDeclared] at h ⊢

/-- c.1593: a respondent who enters before cause definition may still make
submissions and offer proofs. -/
def lateRespondentMaySubmit (causeNotYetDefined : Bool) : Bool := causeNotYetDefined

theorem canon1593_late_entry_before_definition_preserves_submissions :
    lateRespondentMaySubmit true = true := by rfl

/-- c.1594: when the plaintiff fails without excuse to appear for joinder of
issue, a second citation is issued; failure to obey it is treated as waiver
of the instance. -/
def secondCitationRequired (plaintiffAbsentWithoutExcuse : Bool) : Bool :=
  plaintiffAbsentWithoutExcuse

def instanceWaivedAfterSecondFailure (secondCitationIgnored : Bool) : Bool :=
  secondCitationIgnored

theorem canon1594_unexcused_absence_requires_second_citation :
    secondCitationRequired true = true := by rfl

theorem canon1594_failure_to_obey_second_citation_waives_instance :
    instanceWaivedAfterSecondFailure true = true := by rfl

/-- c.1595: an absent party without a proven just impediment bears the
procedural expenses caused by the absence. -/
def absentPartyBearsAbsenceCosts (absent justImpedimentProven : Bool) : Bool :=
  absent && !justImpedimentProven

theorem canon1595_unexcused_absence_assigns_costs :
    absentPartyBearsAbsenceCosts true false = true := by rfl

/-- c.1596: an interested third party may intervene before conclusion by
showing a right to intervene; intervention is admitted at the cause's current
procedural state. -/
def thirdPartyInterventionValid (beforeConclusion hasInterventionRight : Bool) : Bool :=
  beforeConclusion && hasInterventionRight

theorem canon1596_intervention_requires_preconclusion_right
    (beforeConclusion right : Bool)
    (h : thirdPartyInterventionValid beforeConclusion right = true) :
    beforeConclusion = true /\ right = true := by
  cases beforeConclusion <;> cases right <;>
    simp [thirdPartyInterventionValid] at h ⊢

/-- c.1597: the judge calls in a third party when intervention is necessary,
after hearing the existing parties. -/
def thirdPartyMustBeCalled (interventionNecessary partiesHeard : Bool) : Bool :=
  interventionNecessary && partiesHeard

theorem canon1597_necessary_third_party_is_called_after_hearing_parties
    (necessary heard : Bool)
    (h : thirdPartyMustBeCalled necessary heard = true) :
    necessary = true /\ heard = true := by
  cases necessary <;> cases heard <;> simp [thirdPartyMustBeCalled] at h ⊢

/-- c.1598 §1: after collecting evidence the parties and counsel must be
allowed to inspect unpublished acts, on pain of nullity. -/
def unpublishedActsAccessValid (evidenceCollected partiesAndCounselGrantedAccess : Bool) : Bool :=
  !evidenceCollected || partiesAndCounselGrantedAccess

theorem canon1598_after_evidence_parties_get_access_to_acts
    (access : Bool)
    (h : unpublishedActsAccessValid true access = true) : access = true := by
  simpa [unpublishedActsAccessValid] using h

/-- c.1599: conclusion of the cause occurs only after proof-taking is complete
and the parties have no more proof to offer or their time expires. -/
def causeMayBeConcluded (proofTakingComplete partiesHaveNoMoreProof timeExpired : Bool) : Bool :=
  proofTakingComplete && (partiesHaveNoMoreProof || timeExpired)

theorem canon1599_cause_conclusion_requires_complete_proofs_and_end_of_offers
    (complete noMore expired : Bool)
    (h : causeMayBeConcluded complete noMore expired = true) :
    complete = true /\ (noMore = true \/ expired = true) := by
  cases complete <;> cases noMore <;> cases expired <;>
    simp [causeMayBeConcluded] at h ⊢

/-- c.1600 §1: after conclusion, new proof is admitted only through one of the
canonically stated exceptions. -/
def newProofAfterConclusionAllowed (privateAllConsent otherCaseGraveCauseNoFraud
    indispensableToAvoidUnjustSentence : Bool) : Bool :=
  privateAllConsent || otherCaseGraveCauseNoFraud || indispensableToAvoidUnjustSentence

theorem canon1600_postconclusion_new_proof_requires_listed_exception
    (consent graveNoFraud indispensable : Bool)
    (h : newProofAfterConclusionAllowed consent graveNoFraud indispensable = true) :
    consent = true \/ graveNoFraud = true \/ indispensable = true := by
  cases consent <;> cases graveNoFraud <;> cases indispensable <;>
    simp [newProofAfterConclusionAllowed] at h ⊢

/-- c.1601: after conclusion of the cause the judge sets time for written
defenses and observations. -/
def judgeSetsDefensePeriod (causeConcluded periodSet : Bool) : Bool :=
  causeConcluded && periodSet

theorem canon1601_concluded_cause_requires_defense_period
    (period : Bool)
    (h : judgeSetsDefensePeriod true period = true) : period = true := by
  simpa [judgeSetsDefensePeriod] using h

/-- c.1604 §1: information given to the judge outside the case acts is
prohibited. -/
def extraRecordInformationPermitted (includedInCaseActs : Bool) : Bool :=
  includedInCaseActs

theorem canon1604_out_of_record_information_is_prohibited :
    extraRecordInformationPermitted false = false := by rfl

/-- c.1606: when parties neglect defenses or remit the case to the judge's
conscience, judgment still requires moral certainty from acts and proofs. -/
def decisionWithoutPartyDefensePermitted (moralCertaintyFromActsAndProofs : Bool) : Bool :=
  moralCertaintyFromActsAndProofs

theorem canon1606_party_inaction_does_not_replace_moral_certainty
    (certainty : Bool)
    (h : decisionWithoutPartyDefensePermitted certainty = true) : certainty = true := h

/-- c.1607: principal causes end by definitive sentence; incidental causes by
interlocutory sentence or decree. -/
inductive CauseKind where
  | principal | incidental
  deriving DecidableEq, Repr

inductive DecisionForm where
  | definitiveSentence | interlocutorySentence | decree
  deriving DecidableEq, Repr

def decisionFormPermitted (cause : CauseKind) (decision : DecisionForm) : Bool :=
  match cause, decision with
  | .principal, .definitiveSentence => true
  | .incidental, .interlocutorySentence | .incidental, .decree => true
  | _, _ => false

theorem canon1607_principal_cause_requires_definitive_sentence :
    decisionFormPermitted .principal .definitiveSentence = true := by rfl

theorem canon1607_incidental_cause_cannot_end_by_definitive_sentence :
    decisionFormPermitted .incidental .definitiveSentence = false := by rfl

/-- A claim is not admitted by this ordinary path unless competence and the
petition threshold have both been established. -/
def ordinaryAdmissionGate (competent : Bool) (petitionAdequate : Bool) : Bool :=
  competent && petitionAdequate

theorem admission_requires_both_thresholds (competent adequate : Bool)
    (h : ordinaryAdmissionGate competent adequate = true) : competent = true ∧ adequate = true := by
  cases competent <;> cases adequate <;> simp [ordinaryAdmissionGate] at h ⊢

/-- Timeliness is an explicit judgment input: this model does not derive the
applicable period from a calendar or silently treat an unknown deadline as met. -/
def appealGate (appealAvailable deadlineSatisfied : Bool) : Bool :=
  appealAvailable && deadlineSatisfied

theorem appeal_gate_rejects_expired_action (available : Bool) :
    appealGate available false = false := by
  cases available <;> rfl

inductive CauseInitiator where
  | interestedParty | promoterOfJustice | other
  deriving DecidableEq, Repr

/-- c.1501: a judge may take cognizance only on a petition by an interested
party or the promoter of justice. -/
def causeMayBeIntroduced (who : CauseInitiator) : Bool :=
  match who with | .interestedParty | .promoterOfJustice => true | .other => false

theorem canon1501_only_named_initiators_open_judicial_cause (who : CauseInitiator)
    (h : causeMayBeIntroduced who = true) :
    who = .interestedParty ∨ who = .promoterOfJustice := by
  cases who <;> simp [causeMayBeIntroduced] at h ⊢

/-- c.1527 §1: usefulness and lawfulness are independent cumulative gates. -/
def evidenceAdmissible (useful licit : Bool) : Bool := useful && licit

theorem canon1527_admitted_evidence_is_useful_and_licit (useful licit : Bool)
    (h : evidenceAdmissible useful licit = true) : useful = true ∧ licit = true := by
  cases useful <;> cases licit <;> simp [evidenceAdmissible] at h ⊢

/-- c.1608 §1 requires moral certainty to pronounce any sentence. -/
def sentenceMayBePronounced (moralCertainty : Bool) : Bool := moralCertainty

theorem canon1608_sentence_requires_moral_certainty (certainty : Bool)
    (h : sentenceMayBePronounced certainty = true) : certainty = true := by
  exact h

/-- c.1608 §§1-2: a sentence requires moral certainty, and certainty must
arise from the acts and proofs in the case. -/
def sentenceEvidenceGate (moralCertainty establishedFromActsAndProofs : Bool) : Bool :=
  moralCertainty && establishedFromActsAndProofs

theorem canon1608_sentence_requires_certainty_from_acts_and_proofs
    (certainty actsAndProofs : Bool)
    (h : sentenceEvidenceGate certainty actsAndProofs = true) :
    certainty = true ∧ actsAndProofs = true := by
  cases certainty <;> cases actsAndProofs <;> simp [sentenceEvidenceGate] at h ⊢

theorem canon1608_unproven_acts_block_sentence_despite_certainty
    (certainty : Bool) : sentenceEvidenceGate certainty false = false := by
  cases certainty <;> rfl

/-- A marriage-nullity case is excluded from the oral contentious process by
c.1691 §2 (the 2015 replacement witness has the same explicit exclusion). -/
def nullityCaseMayUseOralContentiousProcess (nullityCase : Bool) : Bool := !nullityCase

theorem canon1691_nullity_case_excludes_oral_contentious (h :
    nullityCaseMayUseOralContentiousProcess true = false) :
    nullityCaseMayUseOralContentiousProcess true = false := h

/-- c.1734 §2: ten usable days are modeled as an externally counted integer.
The theorem does not compute which days are usable under the time canons. -/
def administrativePetitionInTime (usableDaysElapsed : Nat) : Bool :=
  decide (usableDaysElapsed ≤ 10)

theorem canon1734_tenth_usable_day_is_in_time : administrativePetitionInTime 10 = true := by
  decide

theorem canon1734_eleventh_usable_day_is_late : administrativePetitionInTime 11 = false := by
  decide

/-- c.1630: an appeal must be proposed within the peremptory fifteen usable
days from legitimate notification. Usable-day computation remains external. -/
def judicialAppealInTime (usableDaysElapsed : Nat) : Bool :=
  decide (usableDaysElapsed ≤ 15)

theorem canon1630_fifteenth_usable_day_is_in_time : judicialAppealInTime 15 = true := by
  decide

theorem canon1630_sixteenth_usable_day_is_late : judicialAppealInTime 16 = false := by
  decide

/-- c.1628: a party who considers itself aggrieved may appeal; the promoter
of justice and defender of the bond may appeal in cases requiring their presence. -/
def appealActorAuthorized (partyAggrieved promoterOfJustice defenderOfBond : Bool)
    (defenderPresenceRequired : Bool) : Bool :=
  partyAggrieved || promoterOfJustice || (defenderOfBond && defenderPresenceRequired)

theorem canon1628_appeal_needs_named_actor_and_defender_requirement
    (aggrieved promoter defender required : Bool)
    (h : appealActorAuthorized aggrieved promoter defender required = true) :
    aggrieved = true ∨ promoter = true ∨ (defender = true ∧ required = true) := by
  cases aggrieved <;> cases promoter <;> cases defender <;> cases required <;>
    simp [appealActorAuthorized] at h ⊢

theorem canon1628_defender_cannot_appeal_when_presence_not_required
    (aggrieved promoter defender : Bool) :
    appealActorAuthorized aggrieved promoter defender false =
      (aggrieved || promoter) := by
  cases aggrieved <;> cases promoter <;> cases defender <;> rfl

/-- c.1683 (Mitis Iudex 2015): the diocesan bishop's briefer process requires
both joint/consenting petition and circumstances that make nullity manifest
without a more accurate inquiry. -/
def brieferNullityProcessEligible (jointOrConsentingPetition : Bool)
    (manifestWithoutFurtherInquiry : Bool) : Bool :=
  jointOrConsentingPetition && manifestWithoutFurtherInquiry

theorem canon1683_brief_process_requires_both_conditions (petition evidence : Bool)
    (h : brieferNullityProcessEligible petition evidence = true) :
    petition = true ∧ evidence = true := by
  cases petition <;> cases evidence <;> simp [brieferNullityProcessEligible] at h ⊢

theorem canon1683_one_condition_alone_is_insufficient (petition : Bool) :
    brieferNullityProcessEligible petition false = false := by
  cases petition <;> rfl

/-- c.1673 §5 (2015 witness): the second-instance marriage tribunal must be
collegial for validity. -/
def secondInstanceMarriagePanelValid (collegial : Bool) : Bool := collegial

theorem canon1673_second_instance_requires_collegial_panel (panel : Bool)
    (h : secondInstanceMarriagePanelValid panel = true) : panel = true := by
  cases panel <;> simp [secondInstanceMarriagePanelValid] at h ⊢

theorem canon1673_noncollegial_second_instance_fails_validity :
    secondInstanceMarriagePanelValid false = false := by
  rfl

/-- c.1742 §1 removal procedure gate. The substantive ground and the
consultation/advice sequence remain separate inputs. -/
def pastorRemovalProcedureReady (instructionComplete : Bool) (causeEstablished : Bool)
    (twoPastorsConsulted : Bool) (reasonsDisclosed : Bool) : Bool :=
  instructionComplete && causeEstablished && twoPastorsConsulted && reasonsDisclosed

theorem canon1742_removal_procedure_requires_each_gate
    (instruction cause consultation disclosed : Bool)
    (h : pastorRemovalProcedureReady instruction cause consultation disclosed = true) :
    instruction = true ∧ cause = true ∧ consultation = true ∧ disclosed = true := by
  cases instruction <;> cases cause <;> cases consultation <;> cases disclosed <;>
    simp [pastorRemovalProcedureReady] at h ⊢

theorem canon1742_unfinished_instruction_blocks_procedure
    (cause consultation disclosed : Bool) :
    pastorRemovalProcedureReady false cause consultation disclosed = false := by
  cases cause <;> cases consultation <;> cases disclosed <;> rfl

/-- c.1740: a pastor's ministry being harmful or at least ineffective can be a
removal ground even where grave personal fault is absent. -/
def pastorRemovalGroundByCanon1740 (ministryHarmful ministryIneffective : Bool) : Bool :=
  ministryHarmful || ministryIneffective

theorem canon1740_grave_fault_not_required_for_harmful_ministry_ground :
    pastorRemovalGroundByCanon1740 true false = true := by rfl

theorem canon1740_effective_ministry_without_harm_is_not_this_ground :
    pastorRemovalGroundByCanon1740 false false = false := by rfl

/-- c.1675 (2015 replacement): irreparable marital breakdown is a procedural
condition to the judge's acceptance of a nullity cause, not a finding of nullity. -/
def mayAcceptNullityCause (irreparableBreakdownEstablished : Bool) : Bool :=
  irreparableBreakdownEstablished

theorem canon1675_acceptance_requires_irreparable_breakdown
    (breakdown : Bool) (h : mayAcceptNullityCause breakdown = true) : breakdown = true := h

theorem canon1675_restorable_cohabitation_blocks_acceptance :
    mayAcceptNullityCause false = false := rfl

/-- c.1673 §3 (2015 replacement): a first-instance nullity panel has three
judges and a clerical presiding judge; the other judges may be lay. -/
def firstInstanceNullityPanelValid (judgeCount : Nat) (presiderIsCleric : Bool) : Bool :=
  decide (judgeCount = 3) && presiderIsCleric

theorem canon1673_panel_requires_three_judges_and_clerical_presider
    (count : Nat) (presider : Bool)
    (h : firstInstanceNullityPanelValid count presider = true) :
    count = 3 ∧ presider = true := by
  simp [firstInstanceNullityPanelValid, Bool.and_eq_true] at h
  exact h

theorem canon1673_two_judge_panel_is_invalid :
    firstInstanceNullityPanelValid 2 true = false := by decide

theorem canon1673_nonclerical_presider_is_invalid :
    firstInstanceNullityPanelValid 3 false = false := by decide

/-- c.1673 §6 (2015 replacement): the ordinary first-instance appeal route is
to the metropolitan second-instance tribunal, subject to the cited exceptions. -/
def nullityAppealForumAllowed (isFirstInstance : Bool) (forumIsMetropolitan : Bool)
    (specialRouteApplies : Bool) : Bool :=
  !isFirstInstance || forumIsMetropolitan || specialRouteApplies

theorem canon1673_ordinary_appeal_route_requires_metropolitan_forum
    (forum special : Bool)
    (h : nullityAppealForumAllowed true forum special = true) : forum = true ∨ special = true := by
  cases forum <;> cases special <;> simp [nullityAppealForumAllowed] at h ⊢

/-- c.1687 (2015 replacement): in the briefer process the bishop may pronounce
a sentence of nullity only upon moral certitude after considering the required
process materials. -/
def brieferSentenceMayDeclareNullity (moralCertitude : Bool)
    (instructorConsulted assessorConsulted defenderObservationsConsidered : Bool) : Bool :=
  moralCertitude && instructorConsulted && assessorConsulted && defenderObservationsConsidered

theorem canon1687_brief_nullity_sentence_requires_all_review_gates
    (certainty instructor assessor defender : Bool)
    (h : brieferSentenceMayDeclareNullity certainty instructor assessor defender = true) :
    certainty = true ∧ instructor = true ∧ assessor = true ∧ defender = true := by
  cases certainty <;> cases instructor <;> cases assessor <;> cases defender <;>
    simp [brieferSentenceMayDeclareNullity] at h ⊢

/-- Separate Book IV merits input from Book VII process validity. Passing a
procedural gate alone cannot set the substantive marriage assessment. -/
structure NullityAssessment where
  procedureValid : Bool
  substantiveNullityGroundEstablished : Bool
  sentenceActuallyRendered : Bool
  deriving DecidableEq, Repr

def completeNullityAssessment (assessment : NullityAssessment) : Bool :=
  assessment.procedureValid && assessment.substantiveNullityGroundEstablished &&
    assessment.sentenceActuallyRendered

theorem validProcedureDoesNotEntailSubstantiveNullity :
    ∃ assessment : NullityAssessment,
      assessment.procedureValid = true ∧ assessment.substantiveNullityGroundEstablished = false := by
  exact ⟨⟨true, false, false⟩, rfl, rfl⟩

theorem nullitySentenceNeedsBothProcedureAndGround (assessment : NullityAssessment)
    (h : completeNullityAssessment assessment = true) :
    assessment.procedureValid = true ∧ assessment.substantiveNullityGroundEstablished = true ∧
      assessment.sentenceActuallyRendered = true := by
  simp [completeNullityAssessment, Bool.and_eq_true, and_assoc] at h
  exact h

/-- c.1717: the ordinary investigates when information is not entirely
improbable and investigation is not entirely superfluous. -/
def penalInvestigationWarranted (informationAtLeastProbable entirelySuperfluous : Bool) : Bool :=
  informationAtLeastProbable && !entirelySuperfluous

theorem canon1717_unlikely_or_superfluous_report_blocks_investigation
    (superfluous : Bool) : penalInvestigationWarranted false superfluous = false ∧
      penalInvestigationWarranted true true = false := by
  cases superfluous <;> simp [penalInvestigationWarranted]

/-- c.1721: judicial penal process opens only after the ordinary chooses the
judicial route; the promoter receives the acts and presents the accusation. -/
def mayReferPenalActsToPromoter (judicialProcessChosen : Bool)
    (actsTransferred : Bool) (promoterPresentsAccusation : Bool) : Bool :=
  judicialProcessChosen && actsTransferred && promoterPresentsAccusation

theorem canon1721_judicial_process_requires_referral_and_accusation
    (chosen transferred accusation : Bool)
    (h : mayReferPenalActsToPromoter chosen transferred accusation = true) :
    chosen = true ∧ transferred = true ∧ accusation = true := by
  cases chosen <;> cases transferred <;> cases accusation <;>
    simp [mayReferPenalActsToPromoter] at h ⊢

theorem canon1721_no_judicial_choice_no_promoter_referral
    (transferred accusation : Bool) :
    mayReferPenalActsToPromoter false transferred accusation = false := by
  cases transferred <;> cases accusation <;> rfl

/-- Integration record: Book IV matrimonial facts and substantive nullity
grounds remain explicit alongside Book VII procedure and the actual judgment. -/
structure IntegratedNullityAssessment where
  bookIVFacts : MarriagePreparation
  procedureValid : Bool
  evidenceSufficient : Bool
  substantiveNullityGroundEstablished : Prop
  actualJudgmentRendered : Bool

def ValidNullityJudgment (c : IntegratedNullityAssessment) : Prop :=
  c.procedureValid = true ∧ c.evidenceSufficient = true ∧
    c.substantiveNullityGroundEstablished ∧ c.actualJudgmentRendered = true

theorem valid_nullity_judgment_retains_book_iv_merits_requirement
    (c : IntegratedNullityAssessment) (h : ValidNullityJudgment c) :
    c.substantiveNullityGroundEstablished := h.2.2.1

theorem valid_nullity_procedure_does_not_itself_establish_nullity
    (facts : MarriagePreparation) :
    ∃ c : IntegratedNullityAssessment, c.procedureValid = true ∧
      ¬ c.substantiveNullityGroundEstablished := by
  exact ⟨⟨facts, true, true, False, false⟩, rfl, id⟩

/-- Integration record uses Book VI's canon 1321 assessment directly. The
existence of a valid process is separate from proof of a punishable offense. -/
structure IntegratedPenalAssessment where
  bookVIOffense : OffenseAssessment
  procedureValid : Bool
  evidenceSufficient : Bool
  actualDecisionRecorded : Bool

def ValidPenalJudgment (c : IntegratedPenalAssessment) : Prop :=
  c.procedureValid = true ∧ c.evidenceSufficient = true ∧
    AdjudicativePunishmentScreenByCanon1321p2 c.bookVIOffense ∧ c.actualDecisionRecorded = true

theorem valid_penal_judgment_requires_book_vi_liability
    (c : IntegratedPenalAssessment) (h : ValidPenalJudgment c) :
    AdjudicativePunishmentScreenByCanon1321p2 c.bookVIOffense := h.2.2.1

theorem penal_procedure_alone_cannot_create_book_vi_liability
    (offense : OffenseAssessment) (notLiable : ¬ AdjudicativePunishmentScreenByCanon1321p2 offense) :
    ∃ c : IntegratedPenalAssessment, c.procedureValid = true ∧
      ¬ ValidPenalJudgment c := by
  refine ⟨⟨offense, true, true, true⟩, rfl, ?_⟩
  intro h
  exact notLiable h.2.2.1

/-! Source-scoped witness and expert procedure. Each fact describes the same
examination, report, person or case indicated by the respective record.
Permission or duty is independent of the separate fact of its exercise or
fulfilment. These models refine the earlier aggregate projection predicates. -/

structure WitnessTruthReminderByCanon1562p1 where
  judgeExaminesWitness : Bool
  judgeRemindedGraveWholeAndOnlyTruthDuty : Bool
  deriving DecidableEq, Repr

def truthReminderRequiredByCanon1562p1 (c : WitnessTruthReminderByCanon1562p1) : Bool :=
  c.judgeExaminesWitness

def truthReminderCompliesByCanon1562p1 (c : WitnessTruthReminderByCanon1562p1) : Bool :=
  !truthReminderRequiredByCanon1562p1 c || c.judgeRemindedGraveWholeAndOnlyTruthDuty

theorem canon1562p1_actual_examination_requires_truth_reminder
    (c : WitnessTruthReminderByCanon1562p1) (examining : c.judgeExaminesWitness = true) :
    truthReminderCompliesByCanon1562p1 c = c.judgeRemindedGraveWholeAndOnlyTruthDuty := by
  simp [truthReminderCompliesByCanon1562p1, truthReminderRequiredByCanon1562p1, examining]

structure WitnessOathReviewByCanon1562p2 where
  oathRequiredAccordingToCanon1532 : Bool
  judgeOfferedOath : Bool
  witnessRefusedOath : Bool
  witnessHeardWithoutOath : Bool
  deriving DecidableEq, Repr

def oathProcedureCompliesByCanon1562p2 (c : WitnessOathReviewByCanon1562p2) : Prop :=
  (c.oathRequiredAccordingToCanon1532 = true → c.judgeOfferedOath = true) ∧
  (c.witnessRefusedOath = true → c.witnessHeardWithoutOath = true)

theorem canon1562p2_refusing_witness_must_be_heard_without_oath
    (c : WitnessOathReviewByCanon1562p2) (complies : oathProcedureCompliesByCanon1562p2 c)
    (refuses : c.witnessRefusedOath = true) : c.witnessHeardWithoutOath = true :=
  complies.2 refuses

structure WitnessQuestionFormByCanon1564 where
  brief : Bool
  adaptedToWitnessCapacity : Bool
  coversNoMultipleMatters : Bool
  notCaptious : Bool
  notDeceptive : Bool
  notSuggestingAnswer : Bool
  notOffensive : Bool
  relevantToPendingCause : Bool
  deriving DecidableEq, Repr

def witnessQuestionCompliesByCanon1564 (q : WitnessQuestionFormByCanon1564) : Prop :=
  q.brief = true ∧ q.adaptedToWitnessCapacity = true ∧ q.coversNoMultipleMatters = true ∧
  q.notCaptious = true ∧ q.notDeceptive = true ∧ q.notSuggestingAnswer = true ∧
  q.notOffensive = true ∧ q.relevantToPendingCause = true

theorem canon1564_question_requires_nondeceptive_nonoffensive_relevant_form
    (q : WitnessQuestionFormByCanon1564) (complies : witnessQuestionCompliesByCanon1564 q) :
    q.notCaptious = true ∧ q.notDeceptive = true ∧ q.notOffensive = true ∧
      q.relevantToPendingCause = true :=
  ⟨complies.2.2.2.1, complies.2.2.2.2.1, complies.2.2.2.2.2.2.1, complies.2.2.2.2.2.2.2⟩

/-- Source-bounded conditional permission, with prospective facts about later
transcription and signature if possible supplied by the caller. No actual
recording or subsequent fulfillment is inferred from this availability. -/
def tapeRecordingMayBeAdmittedOnConditionsByCanon1567p2
    (laterTranscriptionProvided signaturePossible signatureIfPossibleProvided : Bool) : Bool :=
  laterTranscriptionProvided && (!signaturePossible || signatureIfPossibleProvided)

theorem canon1567p2_permission_is_conditional_on_later_writing_and_possible_signature
    (laterWritten canSign signatureProvided : Bool) :
    tapeRecordingMayBeAdmittedOnConditionsByCanon1567p2 laterWritten canSign signatureProvided = true ↔
    laterWritten = true ∧ (canSign = false ∨ signatureProvided = true) := by
  cases laterWritten <;> cases canSign <;> cases signatureProvided <;> decide

structure TapeRecordingReviewByCanon1567p2 where
  tapeRecordingActuallyUsed : Bool
  tapeRecordingAdmitted : Bool
  responsesLaterTranscribed : Bool
  deponentSignaturePossible : Bool
  deponentSignedTranscription : Bool
  deriving DecidableEq, Repr

/-- Completed exceptional route, scoped to the same response; permission to
record alone is not actual later transcription or possible signature. -/
def completedTapeRecordingRouteByCanon1567p2 (c : TapeRecordingReviewByCanon1567p2) : Prop :=
  c.tapeRecordingActuallyUsed = true ∧ c.tapeRecordingAdmitted = true ∧
  c.responsesLaterTranscribed = true ∧
  (c.deponentSignaturePossible = true → c.deponentSignedTranscription = true)

theorem canon1567p2_admitted_recording_requires_later_transcription_and_possible_signature
    (c : TapeRecordingReviewByCanon1567p2) (h : completedTapeRecordingRouteByCanon1567p2 c) :
    c.responsesLaterTranscribed = true ∧
    (c.deponentSignaturePossible = true → c.deponentSignedTranscription = true) := h.2.2

/-- The actual-use gate is separate from permission and from complying by
ordinary immediate writing under p1. An unadmitted or unfulfilled recording
cannot be certified even when p1's ordinary writing was completed. -/
def actualTapeRecordingUseCompliesByCanon1567p2 (c : TapeRecordingReviewByCanon1567p2) : Prop :=
  c.tapeRecordingActuallyUsed = true → completedTapeRecordingRouteByCanon1567p2 c

theorem canon1567p2_actual_recording_use_requires_completed_admitted_route
    (c : TapeRecordingReviewByCanon1567p2) (h : actualTapeRecordingUseCompliesByCanon1567p2 c)
    (used : c.tapeRecordingActuallyUsed = true) : completedTapeRecordingRouteByCanon1567p2 c := h used

structure WitnessResponseRecordByCanon1567p1 where
  actualWitnessResponse : Bool
  notaryReducedResponseToWriting : Bool
  immediatelyRecorded : Bool
  directlyTouchesTrialMatter : Bool
  exactTestimonyWordsRecorded : Bool
  tapeRecordingReview : TapeRecordingReviewByCanon1567p2
  deriving DecidableEq, Repr

def notaryResponseRecordRequiredByCanon1567p1 (c : WitnessResponseRecordByCanon1567p1) : Bool :=
  c.actualWitnessResponse

def notaryResponseRecordCompliesByCanon1567p1 (c : WitnessResponseRecordByCanon1567p1) : Prop :=
  c.actualWitnessResponse = true →
    c.notaryReducedResponseToWriting = true ∧
      (c.immediatelyRecorded = true ∨ completedTapeRecordingRouteByCanon1567p2 c.tapeRecordingReview) ∧
      (c.directlyTouchesTrialMatter = true → c.exactTestimonyWordsRecorded = true)

theorem canon1567p1_directly_relevant_response_requires_exact_notary_record_with_tape_exception
    (c : WitnessResponseRecordByCanon1567p1) (complies : notaryResponseRecordCompliesByCanon1567p1 c)
    (response : c.actualWitnessResponse = true) (direct : c.directlyTouchesTrialMatter = true) :
    c.notaryReducedResponseToWriting = true ∧
    (c.immediatelyRecorded = true ∨ completedTapeRecordingRouteByCanon1567p2 c.tapeRecordingReview) ∧
    c.exactTestimonyWordsRecorded = true :=
  ⟨(complies response).1, (complies response).2.1, (complies response).2.2 direct⟩

/-- Ordinary immediate-writing route when the exceptional recording route is absent. -/
theorem canon1567p1_directly_relevant_response_requires_immediate_exact_notary_record
    (c : WitnessResponseRecordByCanon1567p1) (complies : notaryResponseRecordCompliesByCanon1567p1 c)
    (response : c.actualWitnessResponse = true) (direct : c.directlyTouchesTrialMatter = true)
    (noTapeRoute : ¬ completedTapeRecordingRouteByCanon1567p2 c.tapeRecordingReview) :
    c.notaryReducedResponseToWriting = true ∧ c.immediatelyRecorded = true ∧ c.exactTestimonyWordsRecorded = true :=
  ⟨(complies response).1, Or.resolve_right (complies response).2.1 noTapeRoute, (complies response).2.2 direct⟩

structure DepositionReviewByCanon1569p1 where
  examinationConcluded : Bool
  reviewPerformedAtEndOfExamination : Bool
  writtenDepositionReadToWitness : Bool
  recordedDepositionPlayedToWitness : Bool
  opportunityToAdd : Bool
  opportunityToDelete : Bool
  opportunityToCorrect : Bool
  opportunityToVary : Bool
  deriving DecidableEq, Repr

def depositionReviewCompliesByCanon1569p1 (c : DepositionReviewByCanon1569p1) : Prop :=
  c.examinationConcluded = true →
    c.reviewPerformedAtEndOfExamination = true ∧
    (c.writtenDepositionReadToWitness = true ∨ c.recordedDepositionPlayedToWitness = true) ∧
      c.opportunityToAdd = true ∧ c.opportunityToDelete = true ∧
      c.opportunityToCorrect = true ∧ c.opportunityToVary = true

theorem canon1569p1_review_requires_read_or_play_and_all_revision_opportunities
    (c : DepositionReviewByCanon1569p1) (complies : depositionReviewCompliesByCanon1569p1 c)
    (concluded : c.examinationConcluded = true) :
    c.reviewPerformedAtEndOfExamination = true ∧
    (c.writtenDepositionReadToWitness = true ∨ c.recordedDepositionPlayedToWitness = true) ∧
      c.opportunityToAdd = true ∧ c.opportunityToDelete = true ∧
      c.opportunityToCorrect = true ∧ c.opportunityToVary = true := complies concluded

inductive WitnessSignatureStatusByCanon1473 where
  | signed | unable | unwilling | missingWithoutReason
  deriving DecidableEq, Repr

structure DepositionSignaturesByCanon1569p2 where
  examinationCompleted : Bool
  witnessSignatureStatus : WitnessSignatureStatusByCanon1473
  judgeSigned : Bool
  notarySigned : Bool
  inabilityOrUnwillingnessNotedInActs : Bool
  actReadVerbatimToWitness : Bool
  judgeAttestedVerbatimReadingAndMissingSignatureReason : Bool
  notaryAttestedVerbatimReadingAndMissingSignatureReason : Bool
  deriving DecidableEq, Repr

/-- The c.1473 substitute applies only to a witness unable or unwilling to
sign. It does not dispense the judge and notary from their own signatures. -/
def witnessSignatureCompliesByCanon1473 (c : DepositionSignaturesByCanon1569p2) : Prop :=
  match c.witnessSignatureStatus with
  | .signed => True
  | .unable | .unwilling => c.inabilityOrUnwillingnessNotedInActs = true ∧
      c.actReadVerbatimToWitness = true ∧ c.judgeAttestedVerbatimReadingAndMissingSignatureReason = true ∧
      c.notaryAttestedVerbatimReadingAndMissingSignatureReason = true
  | .missingWithoutReason => False

def depositionSignaturesComplyByCanon1569p2 (c : DepositionSignaturesByCanon1569p2) : Prop :=
  c.examinationCompleted = true →
    witnessSignatureCompliesByCanon1473 c ∧ c.judgeSigned = true ∧ c.notarySigned = true

theorem canon1569p2_completed_examination_requires_signatures_or_witness_exception
    (c : DepositionSignaturesByCanon1569p2) (complies : depositionSignaturesComplyByCanon1569p2 c)
    (complete : c.examinationCompleted = true) :
    witnessSignatureCompliesByCanon1473 c ∧ c.judgeSigned = true ∧ c.notarySigned = true := complies complete

theorem canon1569p2_completed_examination_requires_three_signatures
    (c : DepositionSignaturesByCanon1569p2) (complies : depositionSignaturesComplyByCanon1569p2 c)
    (complete : c.examinationCompleted = true)
    (ordinary : c.witnessSignatureStatus = .signed) :
    c.witnessSignatureStatus = .signed ∧ c.judgeSigned = true ∧ c.notarySigned = true :=
  ⟨ordinary, (complies complete).2⟩

theorem canon1569p2_inability_or_unwillingness_requires_1473_notation_and_attestation
    (c : DepositionSignaturesByCanon1569p2) (complies : depositionSignaturesComplyByCanon1569p2 c)
    (complete : c.examinationCompleted = true)
    (exception : c.witnessSignatureStatus = .unable ∨ c.witnessSignatureStatus = .unwilling) :
    c.inabilityOrUnwillingnessNotedInActs = true ∧ c.actReadVerbatimToWitness = true ∧
    c.judgeAttestedVerbatimReadingAndMissingSignatureReason = true ∧
    c.notaryAttestedVerbatimReadingAndMissingSignatureReason = true := by
  rcases exception with unable | unwilling
  · simpa [witnessSignatureCompliesByCanon1473, unable] using (complies complete).1
  · simpa [witnessSignatureCompliesByCanon1473, unwilling] using (complies complete).1

structure WitnessCredibilityReviewByCanon1572 where
  judgeEvaluatesTestimony : Bool
  testimonialLettersNeeded : Bool
  testimonialLettersRequested : Bool
  testimonialLettersRequestedBeforeConsideration : Bool
  conditionAndHonestyConsidered : Bool
  personalKnowledgeOpinionRumorHearsayConsidered : Bool
  consistencyAndVariabilityConsidered : Bool
  coWitnessesAndOtherProofConsidered : Bool
  deriving DecidableEq, Repr

def credibilityLettersComplyByCanon1572 (c : WitnessCredibilityReviewByCanon1572) : Prop :=
  c.judgeEvaluatesTestimony = true → c.testimonialLettersNeeded = true →
    c.testimonialLettersRequested = true ∧ c.testimonialLettersRequestedBeforeConsideration = true

def credibilityConditionCompliesByCanon1572i1 (c : WitnessCredibilityReviewByCanon1572) : Prop :=
  c.judgeEvaluatesTestimony = true → c.conditionAndHonestyConsidered = true

def credibilityKnowledgeCompliesByCanon1572i2 (c : WitnessCredibilityReviewByCanon1572) : Prop :=
  c.judgeEvaluatesTestimony = true → c.personalKnowledgeOpinionRumorHearsayConsidered = true

def credibilityConsistencyCompliesByCanon1572i3 (c : WitnessCredibilityReviewByCanon1572) : Prop :=
  c.judgeEvaluatesTestimony = true → c.consistencyAndVariabilityConsidered = true

def credibilityCorroborationCompliesByCanon1572i4 (c : WitnessCredibilityReviewByCanon1572) : Prop :=
  c.judgeEvaluatesTestimony = true → c.coWitnessesAndOtherProofConsidered = true

def credibilityReviewCompliesByCanon1572 (c : WitnessCredibilityReviewByCanon1572) : Prop :=
  credibilityLettersComplyByCanon1572 c ∧ credibilityConditionCompliesByCanon1572i1 c ∧
  credibilityKnowledgeCompliesByCanon1572i2 c ∧ credibilityConsistencyCompliesByCanon1572i3 c ∧
  credibilityCorroborationCompliesByCanon1572i4 c

theorem canon1572_review_requires_conditional_letters_and_four_factors
    (c : WitnessCredibilityReviewByCanon1572) (complies : credibilityReviewCompliesByCanon1572 c) :
    credibilityLettersComplyByCanon1572 c ∧ credibilityConditionCompliesByCanon1572i1 c ∧
    credibilityKnowledgeCompliesByCanon1572i2 c ∧ credibilityConsistencyCompliesByCanon1572i3 c ∧
    credibilityCorroborationCompliesByCanon1572i4 c := complies

theorem canon1572i1_evaluation_requires_condition_and_honesty
    (c : WitnessCredibilityReviewByCanon1572) (h : credibilityConditionCompliesByCanon1572i1 c)
    (evaluating : c.judgeEvaluatesTestimony = true) : c.conditionAndHonestyConsidered = true := h evaluating

theorem canon1572i2_evaluation_requires_knowledge_source_distinctions
    (c : WitnessCredibilityReviewByCanon1572) (h : credibilityKnowledgeCompliesByCanon1572i2 c)
    (evaluating : c.judgeEvaluatesTestimony = true) : c.personalKnowledgeOpinionRumorHearsayConsidered = true := h evaluating

theorem canon1572i3_evaluation_requires_consistency_or_variability_review
    (c : WitnessCredibilityReviewByCanon1572) (h : credibilityConsistencyCompliesByCanon1572i3 c)
    (evaluating : c.judgeEvaluatesTestimony = true) : c.consistencyAndVariabilityConsidered = true := h evaluating

theorem canon1572i4_evaluation_requires_cowitness_and_other_proof_review
    (c : WitnessCredibilityReviewByCanon1572) (h : credibilityCorroborationCompliesByCanon1572i4 c)
    (evaluating : c.judgeEvaluatesTestimony = true) : c.coWitnessesAndOtherProofConsidered = true := h evaluating

/-- Gate only: the alternative circumstances are reviewed facts; neither
route proves that the testimony actually merits full proof. -/
def singleWitnessFullProofAvailableByCanon1573
    (qualifiedWitness officialMatter circumstancesSuggestOtherwise : Bool) : Bool :=
  (qualifiedWitness && officialMatter) || circumstancesSuggestOtherwise

theorem canon1573_full_proof_gate_includes_separate_circumstances_route
    (qualified official circumstances : Bool) :
    singleWitnessFullProofAvailableByCanon1573 qualified official circumstances = true ↔
      (qualified = true ∧ official = true) ∨ circumstances = true := by
  cases qualified <;> cases official <;> cases circumstances <;> decide


inductive ExpertSelectionRouteByCanon1575 where
  | newAppointment | adoptionOfExistingReport
  deriving DecidableEq, Repr

structure ExpertSelectionReviewByCanon1575 where
  route : ExpertSelectionRouteByCanon1575
  judgeMakesSelection : Bool
  partiesHeardBeforeAppointment : Bool
  partiesProposedExpertsForAppointment : Bool
  caseWarrantsExistingReport : Bool
  reportAlreadyMadeByOtherExpert : Bool
  deriving DecidableEq, Repr

def expertSelectionCompliesByCanon1575 (c : ExpertSelectionReviewByCanon1575) : Prop :=
  c.judgeMakesSelection = true ∧
  match c.route with
  | .newAppointment => c.partiesHeardBeforeAppointment = true ∨ c.partiesProposedExpertsForAppointment = true
  | .adoptionOfExistingReport => c.caseWarrantsExistingReport = true ∧ c.reportAlreadyMadeByOtherExpert = true

theorem canon1575_expert_selection_retains_appointment_and_existing_report_routes
    (c : ExpertSelectionReviewByCanon1575) (h : expertSelectionCompliesByCanon1575 c) :
    c.judgeMakesSelection = true ∧
    (match c.route with
    | .newAppointment => c.partiesHeardBeforeAppointment = true ∨ c.partiesProposedExpertsForAppointment = true
    | .adoptionOfExistingReport => c.caseWarrantsExistingReport = true ∧ c.reportAlreadyMadeByOtherExpert = true) := h

structure ExpertMandateReviewByCanon1577 where
  expertAppointed : Bool
  litigantsMadeSubmissions : Bool
  judgeConsideredSubmissionsWhenDefiningTasks : Bool
  judgeDefinedIndividualTasksByDecree : Bool
  actsOfCauseProvided : Bool
  allNeededDocumentsAndAidsProvided : Bool
  judgeHeardExpertBeforeSettingTime : Bool
  examinationDeadlineFixed : Bool
  reportDeadlineFixed : Bool
  deriving DecidableEq, Repr

def expertTaskDecreeCompliesByCanon1577p1 (c : ExpertMandateReviewByCanon1577) : Prop :=
  c.expertAppointed = true →
    (c.litigantsMadeSubmissions = true → c.judgeConsideredSubmissionsWhenDefiningTasks = true) ∧
    c.judgeDefinedIndividualTasksByDecree = true

def expertMaterialsComplyByCanon1577p2 (c : ExpertMandateReviewByCanon1577) : Prop :=
  c.expertAppointed = true → c.actsOfCauseProvided = true ∧ c.allNeededDocumentsAndAidsProvided = true

def expertDeadlineCompliesByCanon1577p3 (c : ExpertMandateReviewByCanon1577) : Prop :=
  c.expertAppointed = true →
    c.judgeHeardExpertBeforeSettingTime = true ∧ c.examinationDeadlineFixed = true ∧ c.reportDeadlineFixed = true

theorem canon1577p1_task_decree_requires_considering_submissions_when_made
    (c : ExpertMandateReviewByCanon1577) (h : expertTaskDecreeCompliesByCanon1577p1 c)
    (appointed : c.expertAppointed = true) :
    (c.litigantsMadeSubmissions = true → c.judgeConsideredSubmissionsWhenDefiningTasks = true) ∧
    c.judgeDefinedIndividualTasksByDecree = true := h appointed

theorem canon1577p2_appointed_expert_requires_acts_and_needed_aids
    (c : ExpertMandateReviewByCanon1577) (h : expertMaterialsComplyByCanon1577p2 c)
    (appointed : c.expertAppointed = true) :
    c.actsOfCauseProvided = true ∧ c.allNeededDocumentsAndAidsProvided = true := h appointed

theorem canon1577p3_deadlines_follow_hearing_the_expert
    (c : ExpertMandateReviewByCanon1577) (h : expertDeadlineCompliesByCanon1577p3 c)
    (appointed : c.expertAppointed = true) :
    c.judgeHeardExpertBeforeSettingTime = true ∧ c.examinationDeadlineFixed = true ∧
    c.reportDeadlineFixed = true := h appointed

inductive ExpertReportFormByCanon1578p1 where
  | separateReports | jointReport
  deriving DecidableEq, Repr

structure ExpertReportFormReviewByCanon1578p1 where
  form : ExpertReportFormByCanon1578p1
  eachExpertPreparedDistinctReport : Bool
  judgeOrderedJointReport : Bool
  jointReportPrepared : Bool
  everyExpertSignedJointReport : Bool
  differencesOfOpinionExist : Bool
  differencesCarefullyNoted : Bool
  deriving DecidableEq, Repr

def expertReportFormCompliesByCanon1578p1 (c : ExpertReportFormReviewByCanon1578p1) : Prop :=
  match c.form with
  | .separateReports => c.eachExpertPreparedDistinctReport = true ∧ c.judgeOrderedJointReport = false
  | .jointReport => c.judgeOrderedJointReport = true ∧ c.jointReportPrepared = true ∧
      c.everyExpertSignedJointReport = true ∧
      (c.differencesOfOpinionExist = true → c.differencesCarefullyNoted = true)

theorem canon1578p1_joint_report_needs_judicial_order_each_signature_and_noted_differences
    (c : ExpertReportFormReviewByCanon1578p1) (h : expertReportFormCompliesByCanon1578p1 c)
    (joint : c.form = .jointReport) :
    c.judgeOrderedJointReport = true ∧ c.jointReportPrepared = true ∧
    c.everyExpertSignedJointReport = true ∧
    (c.differencesOfOpinionExist = true → c.differencesCarefullyNoted = true) := by
  simpa [expertReportFormCompliesByCanon1578p1, joint] using h

structure ExpertReportContentsByCanon1578p2 where
  identityEvidenceClearlyDisclosed : Bool
  mannerAndMethodClearlyDisclosed : Bool
  principalArgumentsForConclusionsClearlyDisclosed : Bool
  deriving DecidableEq, Repr

def expertReportContentsComplyByCanon1578p2 (c : ExpertReportContentsByCanon1578p2) : Prop :=
  c.identityEvidenceClearlyDisclosed = true ∧ c.mannerAndMethodClearlyDisclosed = true ∧
    c.principalArgumentsForConclusionsClearlyDisclosed = true

theorem canon1578p2_report_requires_identity_method_and_conclusion_arguments
    (c : ExpertReportContentsByCanon1578p2) (h : expertReportContentsComplyByCanon1578p2 c) :
    c.identityEvidenceClearlyDisclosed = true ∧ c.mannerAndMethodClearlyDisclosed = true ∧
    c.principalArgumentsForConclusionsClearlyDisclosed = true := h

structure ExpertConclusionReviewByCanon1579 where
  judgeEvaluatesExpertConclusions : Bool
  conclusionsCarefullyWeighed : Bool
  otherCauseCircumstancesCarefullyWeighed : Bool
  judgeGivingDecisionReasons : Bool
  judgeExpressedArgumentsForAcceptanceOrRejection : Bool
  deriving DecidableEq, Repr

def expertConclusionsComplyByCanon1579p1 (c : ExpertConclusionReviewByCanon1579) : Prop :=
  c.judgeEvaluatesExpertConclusions = true →
    c.conclusionsCarefullyWeighed = true ∧ c.otherCauseCircumstancesCarefullyWeighed = true

def expertDecisionReasonsComplyByCanon1579p2 (c : ExpertConclusionReviewByCanon1579) : Prop :=
  c.judgeGivingDecisionReasons = true → c.judgeExpressedArgumentsForAcceptanceOrRejection = true

theorem canon1579p1_expert_conclusions_and_other_circumstances_both_weighed
    (c : ExpertConclusionReviewByCanon1579) (h : expertConclusionsComplyByCanon1579p1 c)
    (evaluates : c.judgeEvaluatesExpertConclusions = true) :
    c.conclusionsCarefullyWeighed = true ∧ c.otherCauseCircumstancesCarefullyWeighed = true := h evaluates

theorem canon1579p2_decision_reasons_express_arguments_for_acceptance_or_rejection
    (c : ExpertConclusionReviewByCanon1579) (h : expertDecisionReasonsComplyByCanon1579p2 c)
    (reasons : c.judgeGivingDecisionReasons = true) :
    c.judgeExpressedArgumentsForAcceptanceOrRejection = true := h reasons

structure PrivateExpertDesignationByCanon1581p1 where
  designatorIsParty : Bool
  partyActuallyDesignatedExpert : Bool
  judgeApprovedDesignatedExpert : Bool
  deriving DecidableEq, Repr

def privateExpertDesignationAvailableByCanon1581p1 (c : PrivateExpertDesignationByCanon1581p1) : Bool :=
  c.designatorIsParty

def privateExpertApprovalRequiredByCanon1581p1 (c : PrivateExpertDesignationByCanon1581p1) : Bool :=
  c.designatorIsParty && c.partyActuallyDesignatedExpert

def approvedPrivateExpertByCanon1581p1 (c : PrivateExpertDesignationByCanon1581p1) : Bool :=
  privateExpertApprovalRequiredByCanon1581p1 c && c.judgeApprovedDesignatedExpert

theorem canon1581p1_designating_right_and_approval_are_distinct
    (c : PrivateExpertDesignationByCanon1581p1) : privateExpertDesignationAvailableByCanon1581p1 c = c.designatorIsParty ∧
    approvedPrivateExpertByCanon1581p1 c =
      (c.designatorIsParty && c.partyActuallyDesignatedExpert && c.judgeApprovedDesignatedExpert) := ⟨rfl, rfl⟩

structure LegalPresumptionReviewByCanon1585 where
  favourableParty : String
  opposingParty : String
  partiesActuallyOpposedInCase : Bool
  presumptionEstablishedByLaw : Bool
  inFavourOfNamedParty : Bool
  deriving DecidableEq, Repr

def legalPresumptionShiftsBurdenByCanon1585 (c : LegalPresumptionReviewByCanon1585) : Bool :=
  (c.favourableParty != c.opposingParty) && c.partiesActuallyOpposedInCase &&
  c.presumptionEstablishedByLaw && c.inFavourOfNamedParty

def freedFromProofBurdenByCanon1585 (c : LegalPresumptionReviewByCanon1585) : Option String :=
  if legalPresumptionShiftsBurdenByCanon1585 c then some c.favourableParty else none

def receivingProofBurdenByCanon1585 (c : LegalPresumptionReviewByCanon1585) : Option String :=
  if legalPresumptionShiftsBurdenByCanon1585 c then some c.opposingParty else none

theorem canon1585_legal_favourable_presumption_shifts_proof_to_opponent
    (c : LegalPresumptionReviewByCanon1585) (h : legalPresumptionShiftsBurdenByCanon1585 c = true) :
    freedFromProofBurdenByCanon1585 c = some c.favourableParty ∧
    receivingProofBurdenByCanon1585 c = some c.opposingParty := by
  simp [freedFromProofBurdenByCanon1585, receivingProofBurdenByCanon1585, h]

def humanPresumptionAvailableByCanon1586 (certain determinate directlyConnectedToDisputedMatter : Bool) : Bool :=
  certain && determinate && directlyConnectedToDisputedMatter

theorem canon1586_nonstatutory_presumption_requires_certain_determinate_direct_connection
    (certain determinate direct : Bool) :
    humanPresumptionAvailableByCanon1586 certain determinate direct = true ↔
    certain = true ∧ determinate = true ∧ direct = true := by
  cases certain <;> cases determinate <;> cases direct <;> decide


structure IncidentalCauseReviewByCanon1587 where
  trialBegunByCitation : Bool
  questionSubsequentlyProposed : Bool
  relatedInWayNormallyRequiringResolutionBeforePrincipalQuestion : Bool
  expresslyIncludedInOriginalLibellus : Bool
  deriving DecidableEq, Repr

/-- The original libellus's omission is not a necessary condition. The
qualified relation to the principal cause does not assert that every
incidental question in fact must first be resolved. -/
def incidentalCauseClassifiedByCanon1587 (c : IncidentalCauseReviewByCanon1587) : Bool :=
  c.trialBegunByCitation && c.questionSubsequentlyProposed &&
    c.relatedInWayNormallyRequiringResolutionBeforePrincipalQuestion

theorem canon1587_incidental_classification_is_independent_of_libellus_omission
    (c : IncidentalCauseReviewByCanon1587) :
    incidentalCauseClassifiedByCanon1587 { c with expresslyIncludedInOriginalLibellus := true } =
      incidentalCauseClassifiedByCanon1587 { c with expresslyIncludedInOriginalLibellus := false } := rfl

inductive IncidentalSubmissionModeByCanon1588 where
  | written | oral | neither
  deriving DecidableEq, Repr

structure IncidentalPetitionReviewByCanon1588 where
  mode : IncidentalSubmissionModeByCanon1588
  connectionToPrincipalCauseIndicated : Bool
  beforeJudgeCompetentForPrincipalCause : Bool
  deriving DecidableEq, Repr

def incidentalPetitionCompliesByCanon1588 (c : IncidentalPetitionReviewByCanon1588) : Prop :=
  (c.mode = .written ∨ c.mode = .oral) ∧
  c.connectionToPrincipalCauseIndicated = true ∧ c.beforeJudgeCompetentForPrincipalCause = true

theorem canon1588_incidental_petition_requires_written_or_oral_submission
    (c : IncidentalPetitionReviewByCanon1588) (h : incidentalPetitionCompliesByCanon1588 c) :
    c.mode = .written ∨ c.mode = .oral := h.1

inductive IncidentalDispositionByCanon1589p1 where
  | rejectAtThreshold | admitByInterlocutorySentence | admitByDecree
  deriving DecidableEq, Repr

structure IncidentalPreliminaryReviewByCanon1589p1 where
  petitionReceived : Bool
  partiesHeard : Bool
  partiesHeardBeforeDisposition : Bool
  judgeFoundQuestionApparentlyFounded : Bool
  judgeFoundPrincipalCauseConnection : Bool
  judgeFoundGravityRequiresInterlocutorySentence : Bool
  judgeDecidedAsPromptlyAsPossible : Bool
  disposition : Option IncidentalDispositionByCanon1589p1
  deriving DecidableEq, Repr

def incidentalHearingRequiredByCanon1589p1 (c : IncidentalPreliminaryReviewByCanon1589p1) : Bool :=
  c.petitionReceived

def incidentalPromptDecisionRequiredByCanon1589p1 (c : IncidentalPreliminaryReviewByCanon1589p1) : Bool :=
  c.petitionReceived && c.partiesHeard

def incidentalDispositionFromReviewedFindingsByCanon1589p1 (c : IncidentalPreliminaryReviewByCanon1589p1) :
    IncidentalDispositionByCanon1589p1 :=
  if c.judgeFoundQuestionApparentlyFounded && c.judgeFoundPrincipalCauseConnection then
    if c.judgeFoundGravityRequiresInterlocutorySentence then .admitByInterlocutorySentence else .admitByDecree
  else .rejectAtThreshold

/-- No disposition is demanded before the source's petition/hearing trigger. -/
def incidentalDispositionRequiredByCanon1589p1 (c : IncidentalPreliminaryReviewByCanon1589p1) :
    Option IncidentalDispositionByCanon1589p1 :=
  if incidentalPromptDecisionRequiredByCanon1589p1 c then some (incidentalDispositionFromReviewedFindingsByCanon1589p1 c)
  else none

def incidentalPreliminaryDecisionCompliesByCanon1589p1 (c : IncidentalPreliminaryReviewByCanon1589p1) : Prop :=
  (incidentalHearingRequiredByCanon1589p1 c = true → c.partiesHeard = true) ∧
  (c.disposition.isSome = true → incidentalPromptDecisionRequiredByCanon1589p1 c = true ∧
    c.partiesHeardBeforeDisposition = true) ∧
  (incidentalPromptDecisionRequiredByCanon1589p1 c = true →
    c.judgeDecidedAsPromptlyAsPossible = true ∧ c.disposition = incidentalDispositionRequiredByCanon1589p1 c)

theorem canon1589p1_received_petition_and_hearing_require_prompt_scoped_disposition
    (c : IncidentalPreliminaryReviewByCanon1589p1) (h : incidentalPreliminaryDecisionCompliesByCanon1589p1 c)
    (received : c.petitionReceived = true) (heard : c.partiesHeard = true) :
    c.judgeDecidedAsPromptlyAsPossible = true ∧
    c.disposition = some (incidentalDispositionFromReviewedFindingsByCanon1589p1 c) := by
  have required : incidentalPromptDecisionRequiredByCanon1589p1 c = true := by
    simp [incidentalPromptDecisionRequiredByCanon1589p1, received, heard]
  simpa [incidentalDispositionRequiredByCanon1589p1, required] using h.2.2 required

theorem canon1589p1_receipt_requires_hearing_and_disposition_requires_prior_hearing
    (c : IncidentalPreliminaryReviewByCanon1589p1) (h : incidentalPreliminaryDecisionCompliesByCanon1589p1 c) :
    (c.petitionReceived = true → c.partiesHeard = true) ∧
    (c.disposition.isSome = true → incidentalPromptDecisionRequiredByCanon1589p1 c = true ∧
      c.partiesHeardBeforeDisposition = true) := ⟨h.1, h.2.1⟩

structure IncidentalSentenceProcessReviewByCanon1590p1 where
  incidentalQuestionMustBeResolvedBySentence : Bool
  judgeChoseOtherwiseBecauseOfGravity : Bool
  oralContentiousProcessNormsObserved : Bool
  deriving DecidableEq, Repr

def oralIncidentalProcessRequiredByCanon1590p1 (c : IncidentalSentenceProcessReviewByCanon1590p1) : Bool :=
  c.incidentalQuestionMustBeResolvedBySentence && !c.judgeChoseOtherwiseBecauseOfGravity

def oralIncidentalProcessCompliesByCanon1590p1 (c : IncidentalSentenceProcessReviewByCanon1590p1) : Prop :=
  oralIncidentalProcessRequiredByCanon1590p1 c = true → c.oralContentiousProcessNormsObserved = true

theorem canon1590p1_sentence_route_requires_oral_process_absent_gravity_exception
    (c : IncidentalSentenceProcessReviewByCanon1590p1) (sentence : c.incidentalQuestionMustBeResolvedBySentence = true)
    (ordinary : c.judgeChoseOtherwiseBecauseOfGravity = false) :
    oralIncidentalProcessRequiredByCanon1590p1 c = true := by
  simp [oralIncidentalProcessRequiredByCanon1590p1, sentence, ordinary]

inductive InterlocutoryChangeDecisionByCanon1591 where
  | decree | interlocutorySentence | otherDecision
  deriving DecidableEq, Repr

inductive InterlocutoryChangeActionByCanon1591 where
  | revoke | reform
  deriving DecidableEq, Repr

inductive InterlocutoryChangeActorByCanon1591 where
  | judge | tribunal | other
  deriving DecidableEq, Repr

inductive InterlocutoryChangeOriginByCanon1591 where
  | partyRequest | exOfficio | other
  deriving DecidableEq, Repr

structure InterlocutoryChangeReviewByCanon1591 where
  principalCauseNotFinished : Bool
  decision : InterlocutoryChangeDecisionByCanon1591
  action : InterlocutoryChangeActionByCanon1591
  actor : InterlocutoryChangeActorByCanon1591
  origin : InterlocutoryChangeOriginByCanon1591
  justReason : Bool
  partiesPreviouslyHeard : Bool
  deriving DecidableEq, Repr

def interlocutoryChangeAvailableByCanon1591 (c : InterlocutoryChangeReviewByCanon1591) : Prop :=
  c.principalCauseNotFinished = true ∧
  (c.decision = .decree ∨ c.decision = .interlocutorySentence) ∧
  (c.actor = .judge ∨ c.actor = .tribunal) ∧ (c.origin = .partyRequest ∨ c.origin = .exOfficio) ∧
  c.justReason = true ∧ c.partiesPreviouslyHeard = true

theorem canon1591_interlocutory_change_requires_qualified_actor_origin_and_prior_hearing
    (c : InterlocutoryChangeReviewByCanon1591) (h : interlocutoryChangeAvailableByCanon1591 c) :
    (c.actor = .judge ∨ c.actor = .tribunal) ∧
    (c.origin = .partyRequest ∨ c.origin = .exOfficio) ∧ c.partiesPreviouslyHeard = true :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

structure RespondentAbsenceReviewByCanon1592p1 where
  respondentCited : Bool
  respondentDidNotAppear : Bool
  noSuitableAbsenceExcuse : Bool
  reviewedNonresponseUnderCanon1507p1 : Bool
  applicableProceduralPrerequisitesSatisfied : Bool
  judgeDeclaredRespondentAbsent : Bool
  judgeOrderedProceedThroughDefinitiveSentenceAndExecution : Bool
  deriving DecidableEq, Repr

/-- The nonresponse route is supplied as a reviewed c.1507 §1 fact.
The gate does not adjudicate applicability of c.1507 or other safeguards. -/
def absenceDeclarationRequiredByCanon1592p1 (c : RespondentAbsenceReviewByCanon1592p1) : Prop :=
  c.respondentCited = true ∧
    ((c.respondentDidNotAppear = true ∧ c.noSuitableAbsenceExcuse = true) ∨
      c.reviewedNonresponseUnderCanon1507p1 = true) ∧
      c.applicableProceduralPrerequisitesSatisfied = true

def absenceDeclarationCompliesByCanon1592p1 (c : RespondentAbsenceReviewByCanon1592p1) : Prop :=
  absenceDeclarationRequiredByCanon1592p1 c →
    c.judgeDeclaredRespondentAbsent = true ∧
    c.judgeOrderedProceedThroughDefinitiveSentenceAndExecution = true

theorem canon1592p1_qualified_absence_requires_declaration_and_continuation_order
    (c : RespondentAbsenceReviewByCanon1592p1) (h : absenceDeclarationCompliesByCanon1592p1 c)
    (ground : absenceDeclarationRequiredByCanon1592p1 c) :
    c.judgeDeclaredRespondentAbsent = true ∧
    c.judgeOrderedProceedThroughDefinitiveSentenceAndExecution = true := h ground

/-- A reviewed c.1600 classification for the same proposed proof. Being
outside that canon's scope and satisfying its applicable requirements are
separate positive routes; an unreviewed or inadmissible proof cannot pass. -/
inductive LateProofReviewByCanon1600 where
  | reviewedOutsideScope | reviewedAdmissible | reviewedInadmissible | notReviewed
  deriving DecidableEq, Repr

def lateProofGateSatisfiedByCanon1600 : LateProofReviewByCanon1600 → Bool
  | .reviewedOutsideScope | .reviewedAdmissible => true
  | .reviewedInadmissible | .notReviewed => false

structure LateRespondentReviewByCanon1593p1 where
  respondentSubsequentlyAppeared : Bool
  respondentSubsequentlyResponded : Bool
  beforeCauseDefinition : Bool
  proofReviewUnderCanon1600 : LateProofReviewByCanon1600
  proofActuallyAdmittedThroughLateRespondentRoute : Bool
  judgeActedToPreventIntentionalProlongedUnnecessaryDelay : Bool
  deriving DecidableEq, Repr

def lateResponseScopeByCanon1593p1 (c : LateRespondentReviewByCanon1593p1) : Bool :=
  (c.respondentSubsequentlyAppeared || c.respondentSubsequentlyResponded) && c.beforeCauseDefinition

def lateRespondentConclusionsAvailableByCanon1593p1 (c : LateRespondentReviewByCanon1593p1) : Bool :=
  lateResponseScopeByCanon1593p1 c

def lateRespondentProofAvailableByCanon1593p1 (c : LateRespondentReviewByCanon1593p1) : Bool :=
  lateResponseScopeByCanon1593p1 c && lateProofGateSatisfiedByCanon1600 c.proofReviewUnderCanon1600

def lateRespondentProofAdmissionCompliesByCanon1593p1 (c : LateRespondentReviewByCanon1593p1) : Prop :=
  c.proofActuallyAdmittedThroughLateRespondentRoute = true → lateRespondentProofAvailableByCanon1593p1 c = true

def lateRespondentDelayGuardCompliesByCanon1593p1 (c : LateRespondentReviewByCanon1593p1) : Prop :=
  lateResponseScopeByCanon1593p1 c = true → c.judgeActedToPreventIntentionalProlongedUnnecessaryDelay = true

theorem canon1593p1_late_response_preserves_conclusions_and_qualified_proof
    (c : LateRespondentReviewByCanon1593p1) (scope : lateResponseScopeByCanon1593p1 c = true) :
    lateRespondentConclusionsAvailableByCanon1593p1 c = true ∧
    lateRespondentProofAvailableByCanon1593p1 c = lateProofGateSatisfiedByCanon1600 c.proofReviewUnderCanon1600 := by
  simp [lateRespondentConclusionsAvailableByCanon1593p1, lateRespondentProofAvailableByCanon1593p1, scope]

theorem canon1593p1_actual_late_proof_admission_requires_positive_canon1600_review
    (c : LateRespondentReviewByCanon1593p1) (h : lateRespondentProofAdmissionCompliesByCanon1593p1 c)
    (admitted : c.proofActuallyAdmittedThroughLateRespondentRoute = true) :
    lateProofGateSatisfiedByCanon1600 c.proofReviewUnderCanon1600 = true := by
  have available := h admitted
  have gate : lateResponseScopeByCanon1593p1 c = true ∧ lateProofGateSatisfiedByCanon1600 c.proofReviewUnderCanon1600 = true := by
    simpa [lateRespondentProofAvailableByCanon1593p1, Bool.and_eq_true] using available
  exact gate.2

end CanonLaw.BookVII.ProceduralRules
