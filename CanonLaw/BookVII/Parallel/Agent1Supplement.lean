import CanonLaw.BookVII.Canon1572
import CanonLaw.BookVII.Canon1622

namespace CanonLaw.BookVII.Parallel.Agent1Supplement

/-- c. 1572, item 4: a testimony evaluation must account for both co-witnesses
and corroboration by other elements of proof. These are classified case facts,
not a verdict on credibility or evidentiary sufficiency. -/
structure CorroborationReview where
  testimonyIsBeingEvaluated : Bool
  coWitnessesExist : Bool
  otherProofConfirms : Bool
  corroborationFactorsConsidered : Bool
  deriving DecidableEq, Repr

def canon1572Item4ReviewComplies (r : CorroborationReview) : Bool :=
  (!r.testimonyIsBeingEvaluated) || r.corroborationFactorsConsidered

def canon1572Item4EvaluationOmission (r : CorroborationReview) : Bool :=
  r.testimonyIsBeingEvaluated && !r.corroborationFactorsConsidered

theorem canon1572Item4_compliance_iff_no_evaluation_or_factor_considered
    (r : CorroborationReview) :
    Iff (canon1572Item4ReviewComplies r = true)
      (Or (r.testimonyIsBeingEvaluated = false) (r.corroborationFactorsConsidered = true)) := by
  cases r with
  | mk evaluating coWitnessesExist otherProofConfirms considered =>
      cases evaluating <;> cases coWitnessesExist <;> cases otherProofConfirms <;> cases considered <;> decide

theorem canon1572Item4_omitted_factors_fail_review (r : CorroborationReview)
    (evaluated : r.testimonyIsBeingEvaluated = true)
    (omitted : r.corroborationFactorsConsidered = false) :
    canon1572Item4ReviewComplies r = false := by
  cases r <;> simp_all [canon1572Item4ReviewComplies]

theorem canon1572Item4_no_evaluation_has_no_omission (r : CorroborationReview)
    (notEvaluated : r.testimonyIsBeingEvaluated = false) :
    canon1572Item4EvaluationOmission r = false := by
  cases r <;> simp_all [canon1572Item4EvaluationOmission]

/-- c. 1622, item 6: only the conjunction of a judgment against a party and
that party's classified legitimate absence under c. 1593 §2 establishes this
listed remediable nullity ground. -/
def canon1622Item6NullityGround
    (sentenceAgainstParty : Bool)
    (partyLegitimatelyAbsent1593p2 : Bool) : Bool :=
  sentenceAgainstParty && partyLegitimatelyAbsent1593p2

theorem canon1622Item6_ground_requires_both_facts
    (sentenceAgainstParty partyLegitimatelyAbsent1593p2 : Bool)
    (ground : canon1622Item6NullityGround sentenceAgainstParty partyLegitimatelyAbsent1593p2 = true) :
    sentenceAgainstParty = true ∧ partyLegitimatelyAbsent1593p2 = true := by
  cases sentenceAgainstParty <;> cases partyLegitimatelyAbsent1593p2 <;> simp [canon1622Item6NullityGround] at ground ⊢

theorem canon1622Item6_no_sentence_against_party_no_ground
    (partyLegitimatelyAbsent1593p2 : Bool) :
    canon1622Item6NullityGround false partyLegitimatelyAbsent1593p2 = false := by
  cases partyLegitimatelyAbsent1593p2 <;> rfl

theorem canon1622Item6_no_legitimate_absence_no_ground
    (sentenceAgainstParty : Bool) :
    canon1622Item6NullityGround sentenceAgainstParty false = false := by
  cases sentenceAgainstParty <;> rfl

end CanonLaw.BookVII.Parallel.Agent1Supplement


/-- c. 1732: the decree rules extend to external-forum singular administrative
acts outside judicial proceedings, with the two express supreme-authority
exceptions classified separately. -/
def canon1732DecreeRulesApply (singularAdministrativeAct outsideJudicialForum
    issuedByRomanPontiff issuedByEcumenicalCouncil : Bool) : Bool :=
  singularAdministrativeAct && outsideJudicialForum && !issuedByRomanPontiff && !issuedByEcumenicalCouncil

theorem canon1732_scope_requires_singular_external_act
    (outside issuedByPontiff issuedByCouncil : Bool)
    (h : canon1732DecreeRulesApply true outside issuedByPontiff issuedByCouncil = true) :
    outside = true /\ issuedByPontiff = false /\ issuedByCouncil = false := by
  simp [canon1732DecreeRulesApply] at h
  exact And.intro h.1.1 (And.intro h.1.2 h.2)

theorem canon1732_pontifical_act_excluded (outside council : Bool) :
    canon1732DecreeRulesApply true outside true council = false := by cases outside <;> cases council <;> rfl

theorem canon1732_ecumenical_council_act_excluded (outside pontiff : Bool) :
    canon1732DecreeRulesApply true outside pontiff true = false := by cases outside <;> cases pontiff <;> rfl

/-- c. 1733 section 1 gives a preferred conciliatory process, not a condition
of admissibility or a duty whose breach decides the administrative dispute. -/
def canon1733p1SettlementPath (claimsAggrievement jointConsultation fairSolutionSought _mediationUsed : Bool) : Bool :=
  claimsAggrievement && jointConsultation && fairSolutionSought

theorem canon1733p1_mediation_is_not_a_precondition (aggrieved consultation equitable : Bool) :
    canon1733p1SettlementPath aggrieved consultation equitable true =
      canon1733p1SettlementPath aggrieved consultation equitable false := by
  cases aggrieved <;> cases consultation <;> cases equitable <;> rfl

/-- c. 1733 section 2: conference authority can direct stable offices; absent
such direction, the diocesan bishop retains the stated permission. -/
def canon1733p2BishopMayEstablishOffice (conferenceHasDirectedOffice : Bool) : Bool :=
  !conferenceHasDirectedOffice

theorem canon1733p2_conference_direction_removes_only_fallback_permission :
    canon1733p2BishopMayEstablishOffice true = false := rfl

theorem canon1733p2_no_conference_direction_allows_bishop_establishment :
    canon1733p2BishopMayEstablishOffice false = true := rfl

/-- c. 1733 section 3: distinguish the especially timely mediation-office
trigger from the superior's discretionary encouragement after recourse. -/
def canon1733p3OfficePriority (revocationRequested termsStillOpen : Bool) : Bool :=
  revocationRequested && termsStillOpen

def canon1733p3SuperiorEncouragement (recoursePending hopeOfGoodOutcome : Bool) : Bool :=
  recoursePending && hopeOfGoodOutcome

theorem canon1733p3_expired_term_removes_priority (revocationRequested : Bool) :
    canon1733p3OfficePriority revocationRequested false = false := by cases revocationRequested <;> rfl

theorem canon1733p3_no_hope_no_encouragement (recoursePending : Bool) :
    canon1733p3SuperiorEncouragement recoursePending false = false := by cases recoursePending <;> rfl

/-- c. 1734 section 1: written prior request to the decree's author is a
precondition to recourse; submitting it also counts as requesting suspension,
not as a grant of suspension. -/
def canon1734p1RecoursePrecondition (writtenRevocationOrAmendmentRequestToAuthor : Bool) : Bool :=
  writtenRevocationOrAmendmentRequestToAuthor

inductive Canon1734PetitionSuspensionStatus where
  | noPetition
  | suspensionRequested
  deriving DecidableEq, Repr

def canon1734p1SuspensionRequestStatus (petitionSubmitted : Bool) : Canon1734PetitionSuspensionStatus :=
  if petitionSubmitted then .suspensionRequested else .noPetition

theorem canon1734p1_absent_written_request_precludes_precondition :
    canon1734p1RecoursePrecondition false = false := rfl

theorem canon1734p1_petition_also_requests_suspension :
    canon1734p1SuspensionRequestStatus true = .suspensionRequested := rfl

theorem canon1734p1_no_petition_no_suspension_request :
    canon1734p1SuspensionRequestStatus false = .noPetition := rfl

inductive Canon1734RequestSituation where
  | ordinaryCase
  | appealToBishopFromSubordinateAuthority
  | appealFromHierarchicalRecourseDecisionNotByBishop
  | recourseUnderCanon57Or1735
  deriving DecidableEq, Repr

def canon1734p3OrdinaryPriorRequestRulesApply (situation : Canon1734RequestSituation) : Bool :=
  match situation with
  | .ordinaryCase => true
  | _ => false

theorem canon1734p3_each_enumerated_exception_exempts_prior_request (e : Canon1734RequestSituation)
    (exception : e != .ordinaryCase) :
    canon1734p3OrdinaryPriorRequestRulesApply e = false := by
  cases e <;> simp_all [canon1734p3OrdinaryPriorRequestRulesApply]

theorem canon1734p3_ordinary_case_uses_prior_request_rule :
    canon1734p3OrdinaryPriorRequestRulesApply .ordinaryCase = true := rfl

theorem canon1734p3_episcopal_appeal_exception :
    canon1734p3OrdinaryPriorRequestRulesApply .appealToBishopFromSubordinateAuthority = false := rfl

theorem canon1734p3_hierarchical_decision_exception :
    canon1734p3OrdinaryPriorRequestRulesApply .appealFromHierarchicalRecourseDecisionNotByBishop = false := rfl

theorem canon1734p3_canon57_or_1735_exception :
    canon1734p3OrdinaryPriorRequestRulesApply .recourseUnderCanon57Or1735 = false := rfl

inductive Canon1735ClockStart where
  | newDecreeNotification
  | thirtiethDayAfterNoDecision
  deriving DecidableEq, Repr

def canon1735ClockStart (daysToNewDecreeNotification : Nat) (newDecreeIssuedAndNotifiedWithinThirtyDays : Bool) : Canon1735ClockStart :=
  if newDecreeIssuedAndNotifiedWithinThirtyDays && daysToNewDecreeNotification <= 30 then .newDecreeNotification else .thirtiethDayAfterNoDecision

theorem canon1735_timely_new_decree_starts_from_its_notification (day : Nat) (h : day <= 30) :
    canon1735ClockStart day true = .newDecreeNotification := by simp [canon1735ClockStart, h]

theorem canon1735_no_decision_by_day_thirty_uses_day_thirty (day : Nat) (_h : 30 < day) :
    canon1735ClockStart day false = .thirtiethDayAfterNoDecision := by simp [canon1735ClockStart]

theorem canon1735_day_thirty_is_in_timely_notification_window :
    canon1735ClockStart 30 true = .newDecreeNotification := by decide

/-- c. 1736 section 1: petition suspension follows only where hierarchical
recourse itself suspends by law. -/
def canon1736p1PetitionSuspends (hierarchicalRecourseSuspendsByLaw petitionUnder1734 : Bool) : Bool :=
  hierarchicalRecourseSuspendsByLaw && petitionUnder1734

theorem canon1736p1_no_legal_suspensive_effect_no_petition_effect (petition : Bool) :
    canon1736p1PetitionSuspends false petition = false := by cases petition <;> rfl

/-- c. 1736 section 2: residual interim request route, after ten days without
author suspension, bounded by grave cause and protection of souls. -/
def canon1736p2InterimRequestAvailable (otherMatter : Bool) (petitionReceived : Bool)
    (tenDaysElapsed : Bool) (authorDidNotSuspend : Bool) : Bool :=
  otherMatter && petitionReceived && tenDaysElapsed && authorDidNotSuspend

def canon1736p2SuperiorMayGrant (competentSuperior graveCause safeguardsSouls : Bool) : Bool :=
  competentSuperior && graveCause && safeguardsSouls

theorem canon1736p2_before_ten_days_no_interim_route (otherMatter received authorDidNotSuspend : Bool) :
    canon1736p2InterimRequestAvailable otherMatter received false authorDidNotSuspend = false := by cases otherMatter <;> cases received <;> cases authorDidNotSuspend <;> rfl

theorem canon1736p2_no_grave_cause_no_grant (superior safeguards : Bool) :
    canon1736p2SuperiorMayGrant superior false safeguards = false := by cases superior <;> cases safeguards <;> rfl

theorem canon1736p2_safeguard_of_souls_is_required (superior grave : Bool) :
    canon1736p2SuperiorMayGrant superior grave false = false := by cases superior <;> cases grave <;> rfl

def canon1736p3RequiresReview (suspensionUnderParagraph2 recourseLaterFiled : Bool) : Bool :=
  suspensionUnderParagraph2 && recourseLaterFiled

theorem canon1736p3_later_recourse_requires_review_when_suspension_under_p2 :
    canon1736p3RequiresReview true true = true := rfl

theorem canon1736p3_no_later_recourse_no_trigger (suspended : Bool) :
    canon1736p3RequiresReview suspended false = false := by cases suspended <;> rfl

def canon1736p4SuspensionCeases (interimSuspension : Bool) (noRecourseWithinTerm : Bool) : Bool :=
  interimSuspension && noRecourseWithinTerm

theorem canon1736p4_timely_recourse_preserves_interim_suspension (suspended : Bool) :
    canon1736p4SuspensionCeases suspended false = false := by cases suspended <;> rfl

/-- c. 1737 section 1: any just motive permits recourse by a person claiming
grievance; filing with the author creates the immediate transmission duty. -/
def canon1737p1RecoursePermitted (claimsAggrievement justMotive : Bool) : Bool :=
  claimsAggrievement && justMotive

def canon1737p1TransmissionDuty (filedWithDecreeAuthor : Bool) : Bool := filedWithDecreeAuthor

theorem canon1737p1_no_just_motive_no_permission (aggrieved : Bool) :
    canon1737p1RecoursePermitted aggrieved false = false := by cases aggrieved <;> rfl

theorem canon1737p1_filing_with_author_requires_transmission :
    canon1737p1TransmissionDuty true = true := rfl

inductive Canon1737DeadlineAnchor where
  | notificationInCanon1734ExceptionCase
  | canon1735OrdinaryAnchor
  deriving DecidableEq, Repr

def canon1737p2Timely (usefulDays : Nat) : Bool := decide (usefulDays <= 15)

def canon1737p2Anchor (canon1734p3Case : Bool) : Canon1737DeadlineAnchor :=
  if canon1734p3Case then .notificationInCanon1734ExceptionCase else .canon1735OrdinaryAnchor

theorem canon1737p2_day_fifteen_in_time : canon1737p2Timely 15 = true := by decide
theorem canon1737p2_day_sixteen_late : canon1737p2Timely 16 = false := by decide
theorem canon1737p2_exception_case_uses_notification_anchor :
    canon1737p2Anchor true = .notificationInCanon1734ExceptionCase := rfl
theorem canon1737p2_other_case_uses_canon1735_anchor :
    canon1737p2Anchor false = .canon1735OrdinaryAnchor := rfl

def canon1737p3DiscretionarySuspension (notSuspensiveByLaw notSuspendedUnder1736 graveCause safeguardsSouls : Bool) : Bool :=
  notSuspensiveByLaw && notSuspendedUnder1736 && graveCause && safeguardsSouls

theorem canon1737p3_no_grave_cause_blocks_suspension (a b souls : Bool) :
    canon1737p3DiscretionarySuspension a b false souls = false := by cases a <;> cases b <;> cases souls <;> rfl
theorem canon1737p3_soul_safeguard_required (a b grave : Bool) :
    canon1737p3DiscretionarySuspension a b grave false = false := by cases a <;> cases b <;> cases grave <;> rfl

/-- c. 1738: representation is a right; appointment becomes a duty only if
representation is absent and the superior judges it necessary. -/
def canon1738CounselRight (recourseFiled : Bool) : Bool := recourseFiled
def canon1738ExOfficioPatronDuty (recourseFiled lacksPatron superiorDeemsNecessary : Bool) : Bool :=
  recourseFiled && lacksPatron && superiorDeemsNecessary
def canon1738PersonalAppearanceOrder (competentSuperior recourseFiled : Bool) : Bool :=
  competentSuperior && recourseFiled

theorem canon1738_no_patron_deficit_no_appointment (filed necessary : Bool) :
    canon1738ExOfficioPatronDuty filed false necessary = false := by cases filed <;> cases necessary <;> rfl
theorem canon1738_no_necessity_no_appointment (filed lacks : Bool) :
    canon1738ExOfficioPatronDuty filed lacks false = false := by cases filed <;> cases lacks <;> rfl
theorem canon1738_superior_may_order_personal_appearance (filed : Bool) :
    canon1738PersonalAppearanceOrder true filed = filed := rfl

inductive Canon1739Remedy where
  | confirm
  | declareInvalid
  | rescind
  | revoke
  | amend
  | substitute
  | obrogate
  deriving DecidableEq, Repr

def canon1739RemedyWithinAuthority (competentSuperior caseWarrantsRemedy moreExpedient : Bool)
    (remedy : Canon1739Remedy) : Bool :=
  competentSuperior && caseWarrantsRemedy && (match remedy with
    | .amend | .substitute | .obrogate => moreExpedient
    | _ => true)

theorem canon1739_incompetent_superior_cannot_use_listed_remedy (remedy : Canon1739Remedy) :
    canon1739RemedyWithinAuthority false true true remedy = false := by cases remedy <;> rfl

theorem canon1739_case_must_warrant_listed_remedy (competent expedient : Bool) (remedy : Canon1739Remedy) :
    canon1739RemedyWithinAuthority competent false expedient remedy = false := by cases remedy <;> cases competent <;> cases expedient <;> rfl

theorem canon1739_conditional_remedies_require_expediency (competent caseWarrants : Bool) :
    canon1739RemedyWithinAuthority competent caseWarrants false .amend = false /\
    canon1739RemedyWithinAuthority competent caseWarrants false .substitute = false /\
    canon1739RemedyWithinAuthority competent caseWarrants false .obrogate = false := by
  cases competent <;> cases caseWarrants <;> decide

theorem canon1739_each_remedy_is_represented (competent caseWarrants moreExpedient : Bool) (remedy : Canon1739Remedy) :
    canon1739RemedyWithinAuthority competent caseWarrants moreExpedient remedy =
      (competent && caseWarrants && (match remedy with | .amend | .substitute | .obrogate => moreExpedient | _ => true)) := by
  cases remedy <;> cases competent <;> cases caseWarrants <;> cases moreExpedient <;> rfl
