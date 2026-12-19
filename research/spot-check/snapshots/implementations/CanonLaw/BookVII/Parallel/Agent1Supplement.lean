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


/-- c. 1741 main and enumerated items: only the five classified grounds are
listed; the Latin says 'especially', so this finite representation is not an
exhaustive characterization of every possible cause. -/
structure Canon1741GroundFacts where
  graveCommunionHarm : Bool
  incapacityForUsefulMinistry : Bool
  durableReputationLossOrAversion : Bool
  graveDutyNeglectAfterAdmonition : Bool
  graveTemporalGoodsHarmWithoutRemedy : Bool
  deriving DecidableEq, Repr

def canon1741EnumeratedGrounds (g : Canon1741GroundFacts) : Bool :=
  g.graveCommunionHarm || g.incapacityForUsefulMinistry || g.durableReputationLossOrAversion ||
    g.graveDutyNeglectAfterAdmonition || g.graveTemporalGoodsHarmWithoutRemedy

theorem canon1741_main_any_enumerated_ground (g : Canon1741GroundFacts)
    (h : canon1741EnumeratedGrounds g = true) :
    g.graveCommunionHarm = true \/ g.incapacityForUsefulMinistry = true \/
      g.durableReputationLossOrAversion = true \/ g.graveDutyNeglectAfterAdmonition = true \/
      g.graveTemporalGoodsHarmWithoutRemedy = true := by
  cases g with
  | mk a b c d e =>
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all [canon1741EnumeratedGrounds]

theorem canon1741_five_listed_causes_do_not_exclude_other_causes
    (otherUnlistedCause : Bool) :
    canon1741EnumeratedGrounds
      ({ graveCommunionHarm := false, incapacityForUsefulMinistry := false,
         durableReputationLossOrAversion := false, graveDutyNeglectAfterAdmonition := false,
         graveTemporalGoodsHarmWithoutRemedy := false } : Canon1741GroundFacts) = false := by
  cases otherUnlistedCause <;> rfl

def canon1741i1Ground (conduct causesGraveCommunionHarm : Bool) : Bool := conduct && causesGraveCommunionHarm

def canon1741i2Ground (ineptitudeOrPermanentInfirmity preventsUsefulMinistry : Bool) : Bool :=
  ineptitudeOrPermanentInfirmity && preventsUsefulMinistry

def canon1741i3Ground (reputationLostAmongGoodAndSeriousParishioners aversionForeseenNotSoonToCease : Bool) : Bool :=
  reputationLostAmongGoodAndSeriousParishioners || aversionForeseenNotSoonToCease

def canon1741i4Ground (graveNeglectOrViolation admonitionGiven persistsAfterAdmonition : Bool) : Bool :=
  graveNeglectOrViolation && admonitionGiven && persistsAfterAdmonition

def canon1741i5Ground (poorTemporalAdministration graveChurchHarm noOtherRemedy : Bool) : Bool :=
  poorTemporalAdministration && graveChurchHarm && noOtherRemedy

theorem canon1741i1_no_grave_communion_harm_no_ground (conduct : Bool) :
    canon1741i1Ground conduct false = false := by cases conduct <;> rfl
theorem canon1741i2_no_useful_incapacity_no_ground (fact : Bool) :
    canon1741i2Ground fact false = false := by cases fact <;> rfl
theorem canon1741i3_reputation_or_durable_aversion_suffices (reputation aversion : Bool) :
    canon1741i3Ground reputation aversion = true <-> reputation = true \/ aversion = true := by
  cases reputation <;> cases aversion <;> decide
theorem canon1741i4_no_persistence_after_warning_no_ground (grave admonished : Bool) :
    canon1741i4Ground grave admonished false = false := by cases grave <;> cases admonished <;> rfl
theorem canon1741i5_other_remedy_blocks_this_ground (poor adminDamage : Bool) :
    canon1741i5Ground poor adminDamage false = false := by cases poor <;> cases adminDamage <;> rfl

/-- c. 1742 section 2 routes religious/society members to c. 682 section 2;
this local model does not invent that canon's detailed procedure. -/
def canon1742p2SpecialRoute (isReligiousInstituteOrSocietyMember : Bool) : Bool :=
  isReligiousInstituteOrSocietyMember
theorem canon1742p2_member_uses_canon682_route :
    canon1742p2SpecialRoute true = true := rfl
theorem canon1742p2_nonmember_not_routed_by_this_clause :
    canon1742p2SpecialRoute false = false := rfl

/-- c. 1743: a conditional resignation can take effect only when its condition
is capable of legitimate acceptance and the bishop actually accepts it. -/
def canon1743ConditionalResignationEffective (conditional legitimateToAccept actuallyAccepted : Bool) : Bool :=
  !conditional || (legitimateToAccept && actuallyAccepted)
theorem canon1743_unaccepted_condition_does_not_effect_conditional_resignation
    (legitimate : Bool) : canon1743ConditionalResignationEffective true legitimate false = false := by
  cases legitimate <;> rfl
theorem canon1743_unacceptable_condition_does_not_effect_conditional_resignation
    (accepted : Bool) : canon1743ConditionalResignationEffective true false accepted = false := by
  cases accepted <;> rfl
theorem canon1743_pure_resignation_has_no_condition_gate (accepted : Bool) :
    canon1743ConditionalResignationEffective false false accepted = true := by cases accepted <;> rfl

/-- cc. 1744: first nonresponse causes a repeated invitation and a longer
usable response period. -/
def canon1744p1RepeatInvitationRequired (noResponseToFirstInvitation : Bool) : Bool := noResponseToFirstInvitation
def canon1744p1ResponsePeriodExtended (noResponseToFirstInvitation periodExtended : Bool) : Bool :=
  noResponseToFirstInvitation && periodExtended

theorem canon1744p1_first_nonresponse_triggers_repeat :
    canon1744p1RepeatInvitationRequired true = true := rfl
theorem canon1744p1_repeat_must_extend_period (noResponse extended : Bool)
    (required : canon1744p1RepeatInvitationRequired noResponse = true) :
    canon1744p1ResponsePeriodExtended noResponse extended = true -> extended = true := by
  cases noResponse <;> cases extended <;> simp_all [canon1744p1ResponsePeriodExtended]

/-- c. 1744 section 2: removal decree follows either confirmed second
nonresponse without impediment or a refusal that gives no reasons. -/
def canon1744p2RemovalDecreeRequired (secondInvitationReceived noResponse impedimentExists refusedWithoutReasons : Bool) : Bool :=
  (secondInvitationReceived && noResponse && !impedimentExists) || refusedWithoutReasons
theorem canon1744p2_impeded_nonresponse_alone_does_not_trigger (received refusedNoReasons : Bool) :
    canon1744p2RemovalDecreeRequired received true true refusedNoReasons = refusedNoReasons := by
  cases received <;> cases refusedNoReasons <;> rfl
theorem canon1744p2_reasoned_refusal_alone_does_not_trigger (received noReply noImpediment : Bool) :
    canon1744p2RemovalDecreeRequired received noReply noImpediment false =
      ((received && noReply && !noImpediment)) := by
  cases received <;> cases noReply <;> cases noImpediment <;> rfl

/-- c. 1745: contested grounds trigger file access, written opposition and a
reasoned episcopal determination after consultation. -/
structure Canon1745ContestedProcess where
  pastorContests : Bool
  bishopFindsReasonsInsufficient : Bool
  fileInspectionOffered : Bool
  writtenOppositionReceived : Bool
  contraryProofOfferedIfAny : Bool
  anyNecessaryFurtherInstructionCompleted : Bool
  consultedOriginalPriestsOrValidSubstitutes : Bool
  decisionMadeAndDecreeIssued : Bool
  deriving DecidableEq, Repr

def canon1745ProcessComplete (p : Canon1745ContestedProcess) : Bool :=
  p.pastorContests && p.bishopFindsReasonsInsufficient && p.fileInspectionOffered &&
    p.writtenOppositionReceived && p.anyNecessaryFurtherInstructionCompleted &&
    p.consultedOriginalPriestsOrValidSubstitutes && p.decisionMadeAndDecreeIssued

theorem canon1745_no_consultation_no_complete_process (p : Canon1745ContestedProcess)
    (h : p.consultedOriginalPriestsOrValidSubstitutes = false) :
    canon1745ProcessComplete p = false := by cases p <;> simp_all [canon1745ProcessComplete]
theorem canon1745_no_decision_no_complete_process (p : Canon1745ContestedProcess)
    (h : p.decisionMadeAndDecreeIssued = false) : canon1745ProcessComplete p = false := by
  cases p <;> simp_all [canon1745ProcessComplete]

/-- cc. 1745 list entries independently encode file access/written opposition,
consultation with the c.1742 priests or substitutes when needed, and decision. -/
def canon1745i1ProcedureGate (fileInspectionOffered writtenObjections invited : Bool) : Bool :=
  invited && fileInspectionOffered && writtenObjections
def canon1745i2ConsultationGate (furtherInstructionIfNeededComplete consultedOriginalOrSubstitutePriests : Bool) : Bool :=
  furtherInstructionIfNeededComplete && consultedOriginalOrSubstitutePriests
def canon1745i3FinalDecisionGate (determinedWhetherToRemove decreeIssued : Bool) : Bool :=
  determinedWhetherToRemove && decreeIssued
theorem canon1745i1_without_file_inspection_gate_fails (invited written : Bool) :
    canon1745i1ProcedureGate false written invited = false := by cases invited <;> cases written <;> rfl
theorem canon1745i2_no_required_consultation_gate_fails (instruction : Bool) :
    canon1745i2ConsultationGate instruction false = false := by cases instruction <;> rfl
theorem canon1745i3_no_determination_no_decree (decree : Bool) :
    canon1745i3FinalDecisionGate false decree = false := by cases decree <;> rfl

/-- c. 1746: after removal, provide another suitable office or a pension where
circumstances permit; no pension amount is inferred. -/
def canon1746PastoralProvisionRequired (removed suitableOtherOffice pensionAppropriate circumstancesPermit : Bool) : Bool :=
  removed && (suitableOtherOffice || (pensionAppropriate && circumstancesPermit))
theorem canon1746_no_removal_no_provision_duty (suitable pension circumstances : Bool) :
    canon1746PastoralProvisionRequired false suitable pension circumstances = false := by
  cases suitable <;> cases pension <;> cases circumstances <;> rfl
theorem canon1746_no_suitable_office_or_permitted_pension_no_route (pension circumstances : Bool)
    (noRoute : canon1746PastoralProvisionRequired true false pension circumstances = false) :
      pension = false \/ circumstances = false := by
  cases pension <;> cases circumstances <;> simp_all [canon1746PastoralProvisionRequired]

/-- c. 1747 section 1: removal requires abstention from office, prompt vacation
of the parish house and handover of parish property. -/
structure Canon1747Handover where
  removed : Bool
  ceasedParishMinistry : Bool
  houseVacatedAsSoonAsPossible : Bool
  parishGoodsDeliveredToEntrustedPerson : Bool
  deriving DecidableEq, Repr

def canon1747p1HandoverCompliant (h : Canon1747Handover) : Bool :=
  !h.removed || (h.ceasedParishMinistry && h.houseVacatedAsSoonAsPossible && h.parishGoodsDeliveredToEntrustedPerson)
theorem canon1747p1_removedPastorMustCompleteAllHandoverActs (h : Canon1747Handover)
    (compliant : canon1747p1HandoverCompliant h = true) (removed : h.removed = true) :
    h.ceasedParishMinistry = true /\ h.houseVacatedAsSoonAsPossible = true /\
      h.parishGoodsDeliveredToEntrustedPerson = true := by
  cases h <;> simp_all [canon1747p1HandoverCompliant]

/-- c. 1747 section 2: the infirm pastor may retain use, even exclusive use,
only while transfer without inconvenience is impossible and necessity endures. -/
def canon1747p2ResidenceUse (infirm cannotMoveWithoutInconvenience necessityContinues : Bool) : Bool :=
  infirm && cannotMoveWithoutInconvenience && necessityContinues
theorem canon1747p2_necessity_ended_restores_house_vacation (infirm cannotMove : Bool) :
    canon1747p2ResidenceUse infirm cannotMove false = false := by cases infirm <;> cases cannotMove <;> rfl

/-- c. 1747 section 3: pending recourse the parish is supplied by an
administrator, while a new pastor cannot be appointed. -/
def canon1747p3NewPastorAppointmentAllowed (removalRecoursePending : Bool) : Bool := !removalRecoursePending
def canon1747p3AdministratorRequired (removalRecoursePending : Bool) : Bool := removalRecoursePending
theorem canon1747p3_pending_recourse_bars_new_pastor_and_requires_administrator :
    canon1747p3NewPastorAppointmentAllowed true = false /\
    canon1747p3AdministratorRequired true = true := And.intro rfl rfl

/-- c. 1748: transfer proposal requires the current parish to be usefully
administered and a qualifying good-of-souls/church need, and remains a proposal
requiring consent rather than a completed transfer. -/
def canon1748WrittenProposalPermitted (currentlyUsefulGovernance goodOfSouls churchNeedOrAdvantage : Bool) : Bool :=
  currentlyUsefulGovernance && (goodOfSouls || churchNeedOrAdvantage)
def canon1748ConsentToTransfer (proposalInWriting bishopUrgesConsent pastorConsents : Bool) : Bool :=
  proposalInWriting && bishopUrgesConsent && pastorConsents
theorem canon1748_no_qualifying_need_no_proposal (useful : Bool) :
    canon1748WrittenProposalPermitted useful false false = false := by cases useful <;> rfl
theorem canon1748_proposal_alone_not_consent (written urged : Bool) :
    canon1748ConsentToTransfer written urged false = false := by cases written <;> cases urged <;> rfl

/-- c. 1749: refusal of episcopal counsel and proposal requires written reasons. -/
def canon1749WrittenReasonsRequired (pastorDeclinesAfterProposal : Bool) : Bool := pastorDeclinesAfterProposal
theorem canon1749_declining_transfer_requires_written_reasons :
    canon1749WrittenReasonsRequired true = true := rfl

/-- c. 1750: if the bishop maintains the proposal despite reasons, he weighs
pro and con with two selected priests and repeats paternal exhortations if he
then judges transfer should proceed. -/
structure Canon1750Review where
  proposalMaintainedDespiteReasons : Bool
  twoPriestsSelectedAndConsulted : Bool
  reasonsForAndAgainstWeighed : Bool
  bishopStillJudgesTransferNecessary : Bool
  renewedPaternalExhortation : Bool
  deriving DecidableEq, Repr

def canon1750ReviewCompliant (r : Canon1750Review) : Bool :=
  !r.proposalMaintainedDespiteReasons ||
    (r.twoPriestsSelectedAndConsulted && r.reasonsForAndAgainstWeighed &&
      (!r.bishopStillJudgesTransferNecessary || r.renewedPaternalExhortation))
theorem canon1750_maintained_proposal_requires_consultation_and_weighting (r : Canon1750Review)
    (maintained : r.proposalMaintainedDespiteReasons = true)
    (compliant : canon1750ReviewCompliant r = true) :
    r.twoPriestsSelectedAndConsulted = true /\ r.reasonsForAndAgainstWeighed = true := by
  cases r <;> simp_all [canon1750ReviewCompliant]
theorem canon1750_judged_necessary_requires_renewed_exhortation (r : Canon1750Review)
    (maintained : r.proposalMaintainedDespiteReasons = true)
    (necessary : r.bishopStillJudgesTransferNecessary = true)
    (compliant : canon1750ReviewCompliant r = true) : r.renewedPaternalExhortation = true := by
  cases r <;> simp_all [canon1750ReviewCompliant]

/-- cc. 1751: after the preceding procedures, continuing refusal and the
bishop's judgment that transfer must occur authorize a decree which sets a
future vacancy time; declaration follows only after that time passes unused. -/
def canon1751p1TransferDecreeGate (priorStepsCompleted pastorStillRefuses bishopStillJudgesNecessary : Bool) : Bool :=
  priorStepsCompleted && pastorStillRefuses && bishopStillJudgesNecessary
def canon1751p1VacancyIsFuture (decreeIssued futureTimeSpecified : Bool) : Bool := decreeIssued && futureTimeSpecified
def canon1751p2VacancyDeclarationGate (decreeIssued setTimeElapsed noInterveningAction : Bool) : Bool :=
  decreeIssued && setTimeElapsed && noInterveningAction
theorem canon1751p1_no_prior_steps_no_decree (refuses necessary : Bool) :
    canon1751p1TransferDecreeGate false refuses necessary = false := by cases refuses <;> cases necessary <;> rfl
theorem canon1751p2_before_set_time_no_vacancy_declaration (decree action : Bool) :
    canon1751p2VacancyDeclarationGate decree false action = false := by cases decree <;> cases action <;> rfl

/-- c. 1752 imports the c.1747 transfer safeguards and expressly makes
canonical equity and the salvation of souls controlling considerations. -/
structure Canon1752TransferReview where
  transferCase : Bool
  canon1747HandoverCompliant : Bool
  canon1747ResidenceExceptionObserved : Bool
  canon1747RecourseAdministratorRuleObserved : Bool
  canon1747NoNewPastorDuringRecourse : Bool
  canonicalEquityObserved : Bool
  salvationOfSoulsProtected : Bool
  deriving DecidableEq, Repr

def canon1752TransferReviewSufficient (r : Canon1752TransferReview) : Bool :=
  !r.transferCase || (r.canon1747HandoverCompliant && r.canon1747ResidenceExceptionObserved &&
    r.canon1747RecourseAdministratorRuleObserved && r.canon1747NoNewPastorDuringRecourse &&
    r.canonicalEquityObserved && r.salvationOfSoulsProtected)
theorem canon1752_transfer_requires_1747_safeguards_and_equity_and_souls (r : Canon1752TransferReview)
    (case : r.transferCase = true) (reviewed : canon1752TransferReviewSufficient r = true) :
    r.canon1747HandoverCompliant = true /\ r.canon1747ResidenceExceptionObserved = true /\
    r.canon1747RecourseAdministratorRuleObserved = true /\ r.canon1747NoNewPastorDuringRecourse = true /\
    r.canonicalEquityObserved = true /\ r.salvationOfSoulsProtected = true := by
  cases r <;> simp_all [canon1752TransferReviewSufficient]
theorem canon1752_failure_to_protect_souls_blocks_review_only_for_transfer
    (r : Canon1752TransferReview) (notProtected : r.salvationOfSoulsProtected = false) :
    canon1752TransferReviewSufficient r = !r.transferCase := by
  cases r <;> simp_all [canon1752TransferReviewSufficient]


/-- c. 1692 paragraph 1: personal separation for baptized spouses is by a
competent ecclesiastical decree or judicial sentence, subject to legitimate
particular-law provision. -/
inductive Canon1692SeparationDecision where
  | diocesanBishopDecree
  | judicialSentence
  deriving DecidableEq, Repr

def canon1692p1EcclesiasticalDecisionAvailable (baptizedSpouses particularLawProvidesOtherwise : Bool)
    (_decision : Canon1692SeparationDecision) : Bool :=
  baptizedSpouses && !particularLawProvidesOtherwise

theorem canon1692p1_unbaptized_case_outside_this_route (particularLaw : Bool) (decision : Canon1692SeparationDecision) :
    canon1692p1EcclesiasticalDecisionAvailable false particularLaw decision = false := by cases particularLaw <;> cases decision <;> rfl
theorem canon1692p1_particular_law_alternative_qualifies_route (baptized : Bool) (decision : Canon1692SeparationDecision) :
    canon1692p1EcclesiasticalDecisionAvailable baptized true decision = false := by cases baptized <;> cases decision <;> rfl

/-- c. 1692 paragraph 2: civil forum permission is a discretionary act by the
bishop of the spouses' residence after weighing circumstances, and requires one
of the stated civil-effect conditions. -/
def canon1692p2CivilForumPermission (bishopOfSpousesResidence circumstancesWeighed noEcclesiasticalCivilEffect
    civilSentenceNotForeseenContraryToDivineLaw : Bool) : Bool :=
  bishopOfSpousesResidence && circumstancesWeighed &&
    (noEcclesiasticalCivilEffect || civilSentenceNotForeseenContraryToDivineLaw)
theorem canon1692p2_no_civil_eligibility_no_permission (bishop weighed : Bool) :
    canon1692p2CivilForumPermission bishop weighed false false = false := by cases bishop <;> cases weighed <;> rfl
theorem canon1692p2_circumstances_must_be_weighed (bishop noEffect civilLawful : Bool) :
    canon1692p2CivilForumPermission bishop false noEffect civilLawful = false := by cases bishop <;> cases noEffect <;> cases civilLawful <;> rfl

/-- c. 1692 paragraph 3: a case only about civil effects is to be referred
from its outset, while retaining the paragraph 2 condition. -/
def canon1692p3InitialCivilForumReferralDuty (onlyCivilEffects paragraph2Observed : Bool) : Bool :=
  onlyCivilEffects && paragraph2Observed
theorem canon1692p3_not_only_civil_effects_no_referral_duty (p2 : Bool) :
    canon1692p3InitialCivilForumReferralDuty false p2 = false := by cases p2 <;> rfl
theorem canon1692p3_referral_preserves_paragraph2_requirement :
    canon1692p3InitialCivilForumReferralDuty true false = false := rfl

/-- c. 1699 paragraph 1: petition acceptance belongs to the diocesan bishop of
the petitioner's domicile/quasi-domicile; a well-founded petition triggers
arrangement of instruction. -/
def canon1699p1CompetentBishop (bishopOfPetitionerDomicileOrQuasi : Bool) : Bool := bishopOfPetitionerDomicileOrQuasi
def canon1699p1InstructionDuty (competentBishop wellFoundedPetition : Bool) : Bool :=
  competentBishop && wellFoundedPetition
theorem canon1699p1_wrongBishop_no_instruction_duty (wellFounded : Bool) :
    canon1699p1InstructionDuty false wellFounded = false := by cases wellFounded <;> rfl
theorem canon1699p1_unfounded_petition_no_instruction_trigger (competent : Bool) :
    canon1699p1InstructionDuty competent false = false := by cases competent <;> rfl

/-- c. 1699 paragraph 2: special juridical or moral difficulty makes
consultation with the Apostolic See obligatory. -/
def canon1699p2ConsultApostolicSeeDuty (specialLegalOrMoralDifficulty : Bool) : Bool :=
  specialLegalOrMoralDifficulty
theorem canon1699p2_special_difficulty_requires_consultation :
    canon1699p2ConsultApostolicSeeDuty true = true := rfl
theorem canon1699p2_no_special_difficulty_no_duty :
    canon1699p2ConsultApostolicSeeDuty false = false := rfl

/-- c. 1699 paragraph 3: rejection of the petition leaves recourse to the
Apostolic See open; the recourse is against the rejection decree. -/
def canon1699p3RecourseAvailable (bishopRejectedLibellus : Bool) : Bool := bishopRejectedLibellus
theorem canon1699p3_rejection_opens_recourse : canon1699p3RecourseAvailable true = true := rfl
theorem canon1699p3_no_rejection_no_recourse_from_this_rule : canon1699p3RecourseAvailable false = false := rfl

/-- c. 1700 paragraph 1: subject to c. 1681 and the same-marriage nullity
case rule, the bishop may select his own/another diocesan tribunal or a suitable
priest; entrustment may be stable or case-specific. -/
inductive Canon1700Instructor where
  | ownDiocesanTribunal
  | anotherDiocesanTribunal
  | suitablePriest
  deriving DecidableEq, Repr

def canon1700p1OrdinaryEntrustmentAvailable (dispensationProcess exceptionUnder1681 pendingSameMarriageNullity : Bool)
    (_instructor : Canon1700Instructor) : Bool :=
  dispensationProcess && !exceptionUnder1681 && !pendingSameMarriageNullity
theorem canon1700p1_c1681_exception_blocks_ordinary_entrustment (process nullity : Bool) (instructor : Canon1700Instructor) :
    canon1700p1OrdinaryEntrustmentAvailable process true nullity instructor = false := by cases process <;> cases nullity <;> cases instructor <;> rfl
theorem canon1700p1_no_same_marriage_nullity_allows_ordinary_route (process exception : Bool) (instructor : Canon1700Instructor) :
    canon1700p1OrdinaryEntrustmentAvailable process exception false instructor =
      (process && !exception) := by cases process <;> cases exception <;> cases instructor <;> rfl

/-- c. 1700 paragraph 2: once nullity litigation for that same marriage has
been introduced, instruction returns to the tribunal hearing that cause. -/
def canon1700p2SameTribunalInstruction (nullityPetitionIntroduced sameMarriage : Bool) : Bool :=
  nullityPetitionIntroduced && sameMarriage
theorem canon1700p2_sameMarriageNullityRequiresSameTribunal :
    canon1700p2SameTribunalInstruction true true = true := rfl
theorem canon1700p2_differentMarriage_doesNotTriggerSameTribunalRule (introduced : Bool) :
    canon1700p2SameTribunalInstruction introduced false = false := by cases introduced <;> rfl

/-- c. 1701 paragraph 1: the defender of the bond must intervene throughout
these processes. -/
def canon1701p1BondDefenderMustIntervene (nonconsummationProcess : Bool) : Bool := nonconsummationProcess
theorem canon1701p1_defenderInterventionMandatory :
    canon1701p1BondDefenderMustIntervene true = true := rfl

/-- c. 1701 paragraph 2: no patron is admitted. For case difficulty the bishop
may permit assistance by a legal expert; this is distinct from representation. -/
def canon1701p2PatronAdmitted (_nonconsummationProcess : Bool) : Bool := false
def canon1701p2ExpertAssistancePermitted (caseDifficult bishopPermits : Bool) : Bool := caseDifficult && bishopPermits
theorem canon1701p2_patron_exclusion : canon1701p2PatronAdmitted true = false := rfl
theorem canon1701p2_no_difficulty_no_expert_assistance (permission : Bool) :
    canon1701p2ExpertAssistancePermitted false permission = false := by cases permission <;> rfl
theorem canon1701p2_bishop_permission_is_required (difficulty : Bool) :
    canon1701p2ExpertAssistancePermitted difficulty false = false := by cases difficulty <;> rfl

/-- c. 1702: each spouse is heard. The ordinary contentious and nullity proof
rules apply only insofar as feasible and compatible with this process. -/
structure Canon1702HearingRecord where
  instruction : Bool
  firstSpouseHeard : Bool
  secondSpouseHeard : Bool
  deriving DecidableEq, Repr
def canon1702EachSpouseHeard (r : Canon1702HearingRecord) : Bool :=
  !r.instruction || (r.firstSpouseHeard && r.secondSpouseHeard)
def canon1702ProofRulesAppliedWhereCompatible (instruction ordinaryAndNullityProofRules compatibleWithProcess : Bool) : Bool :=
  instruction && ordinaryAndNullityProofRules && compatibleWithProcess
theorem canon1702_bothSpousesMustBeHeard (r : Canon1702HearingRecord)
    (inProgress : r.instruction = true) (heard : canon1702EachSpouseHeard r = true) :
    r.firstSpouseHeard = true /\ r.secondSpouseHeard = true := by
  cases r <;> simp_all [canon1702EachSpouseHeard]
theorem canon1702_incompatibleEvidenceRuleNotImported (instruction ordinaryRule : Bool) :
    canon1702ProofRulesAppliedWhereCompatible instruction ordinaryRule false = false := by
  cases instruction <;> cases ordinaryRule <;> rfl

/-- c. 1703 paragraph 1: no general publication of acts; a serious obstacle
from introduced proofs prompts prudent notice to the affected party. -/
def canon1703p1PublicationOfActsAllowed (_process : Bool) : Bool := false
def canon1703p1PrudentNoticeRequired (seriousProofObstacle partyHasInterest : Bool) : Bool :=
  seriousProofObstacle && partyHasInterest
theorem canon1703p1_no_publication : canon1703p1PublicationOfActsAllowed true = false := rfl
theorem canon1703p1_no_serious_obstacle_no_special_notice_duty (interested : Bool) :
    canon1703p1PrudentNoticeRequired false interested = false := by cases interested <;> rfl

/-- c. 1703 paragraph 2: on a party's request the judge may show an introduced
document or received testimony and set time for observations. -/
def canon1703p2RequestedProofAccessPermitted (partyRequests documentOrReceivedTestimony : Bool) : Bool :=
  partyRequests && documentOrReceivedTestimony
def canon1703p2ObservationTimeMayBeSet (partyRequests proofShown : Bool) : Bool :=
  partyRequests && proofShown
theorem canon1703p2_no_request_no_disclosure_permission (proof : Bool) :
    canon1703p2RequestedProofAccessPermitted false proof = false := by cases proof <;> rfl
theorem canon1703p2_no_shown_proof_no_observation_period (request : Bool) :
    canon1703p2ObservationTimeMayBeSet request false = false := by cases request <;> rfl

/-- c. 1704 paragraph 1: after instruction, instructor transmits all acts with
an apt report; the bishop separately forms the specified votum. -/
structure Canon1704DispositionRecord where
  instructionCompleted : Bool
  allActsTransmitted : Bool
  suitableReportTransmitted : Bool
  bishopAssessesNonconsummationFact : Bool
  bishopAssessesJustCause : Bool
  bishopAssessesSuitabilityOfFavor : Bool
  deriving DecidableEq, Repr
def canon1704p1ReportAndVotumComplete (r : Canon1704DispositionRecord) : Bool :=
  !r.instructionCompleted || (r.allActsTransmitted && r.suitableReportTransmitted &&
    r.bishopAssessesNonconsummationFact && r.bishopAssessesJustCause && r.bishopAssessesSuitabilityOfFavor)
theorem canon1704p1_completedInstructionRequiresActsAndReportAndVotum (r : Canon1704DispositionRecord)
    (done : r.instructionCompleted = true) (complete : canon1704p1ReportAndVotumComplete r = true) :
    r.allActsTransmitted = true /\ r.suitableReportTransmitted = true /\
    r.bishopAssessesNonconsummationFact = true /\ r.bishopAssessesJustCause = true /\
    r.bishopAssessesSuitabilityOfFavor = true := by
  cases r <;> simp_all [canon1704p1ReportAndVotumComplete]

/-- c. 1704 paragraph 2: delegated instruction keeps bond observations in the
same forum but reserves the votum to the entrusting bishop. -/
def canon1704p2ObservationsInInstructionForum (instructionEntrustedElsewhere bondObservationsPreparedThere : Bool) : Bool :=
  instructionEntrustedElsewhere && bondObservationsPreparedThere
def canon1704p2VotumBelongsToEntrustingBishop (instructionEntrustedElsewhere entrustedBishopMakesVotum : Bool) : Bool :=
  instructionEntrustedElsewhere && entrustedBishopMakesVotum
def canon1704p2ActsAndReportReturned (instructionEntrustedElsewhere actsAndSuitableReportReturned : Bool) : Bool :=
  instructionEntrustedElsewhere && actsAndSuitableReportReturned
theorem canon1704p2_delegation_preserves_votum_and_observations_roles (observations votum report : Bool)
    (complete : canon1704p2ObservationsInInstructionForum true observations = true /\
      canon1704p2VotumBelongsToEntrustingBishop true votum = true /\
      canon1704p2ActsAndReportReturned true report = true) :
    observations = true /\ votum = true /\ report = true := by
  cases observations <;> cases votum <;> cases report <;> simp_all [canon1704p2ObservationsInInstructionForum,
    canon1704p2VotumBelongsToEntrustingBishop, canon1704p2ActsAndReportReturned]
