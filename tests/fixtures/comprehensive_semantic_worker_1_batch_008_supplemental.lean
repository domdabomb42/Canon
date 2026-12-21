import CanonLaw.Stage4.PrescriptionSubjects
import CanonLaw.Stage4.TimeComputation

open CanonLaw.Stage4.PrescriptionSubjects in
theorem worker1_c199n7_remediation_unknown_direct_visitation_scope
    (c : PrescriptionSubjectCase) right person effect
    (same : c.object = .visitationRight right)
    (affected : c.faithfulAffectedByPrescription (.visitationRight right) c.claimedEffect person c.interval)
    (missing : Not (c.ecclesiasticalAuthorityScopeReviewed (.visitationRight right) c.claimedEffect person c.interval))
    (_survey : c.exceptionSurveyComplete) (_notExcluded : Not (ExcludedByCanon199 c)) :
    Not (ReceivesCivilPrescriptionByCanon197 c effect) := by
  apply unknown_n7_scope_blocks_civil_reception
  intro reviewed
  exact missing ((reviewed.1 right (Or.inl same)).2 person affected)
#print axioms worker1_c199n7_remediation_unknown_direct_visitation_scope

open CanonLaw.Stage4.PrescriptionSubjects in
theorem worker1_c199n7_remediation_unknown_aliased_obedience_scope
    (c : PrescriptionSubjectCase) duty person effect
    (alias : c.sameLegalPrescriptionObject c.object (.obedienceDuty duty) c.claimant c.interval)
    (affected : c.faithfulAffectedByPrescription (.obedienceDuty duty) c.claimedEffect person c.interval)
    (missing : Not (c.ecclesiasticalAuthorityScopeReviewed (.obedienceDuty duty) c.claimedEffect person c.interval))
    (_survey : c.exceptionSurveyComplete) (_notExcluded : Not (ExcludedByCanon199 c)) :
    Not (ReceivesCivilPrescriptionByCanon197 c effect) := by
  apply unknown_n7_scope_blocks_civil_reception
  intro reviewed
  exact missing ((reviewed.2 duty (Or.inr alias)).2 person affected)
#print axioms worker1_c199n7_remediation_unknown_aliased_obedience_scope

open CanonLaw.Stage4.PrescriptionSubjects in
theorem worker1_c199n7_remediation_incomplete_affected_person_survey
    (c : PrescriptionSubjectCase) right effect
    (identified : IdentifiedPrescriptionObjectByCanon199 c (.visitationRight right))
    (missing : Not (c.affectedFaithfulSurveyComplete (.visitationRight right) c.claimedEffect c.interval))
    (_noNamedPerson : forall person, Not (c.faithfulAffectedByPrescription (.visitationRight right) c.claimedEffect person c.interval)) :
    Not (ReceivesCivilPrescriptionByCanon197 c effect) := by
  apply unknown_n7_scope_blocks_civil_reception
  intro reviewed
  exact missing (reviewed.1 right identified).1
#print axioms worker1_c199n7_remediation_incomplete_affected_person_survey

open CanonLaw.Stage4.PrescriptionSubjects in
theorem worker1_c199n7_remediation_reviewed_scope_allows_clear_reception
    (c : PrescriptionSubjectCase) effect law
    (visitation : forall right, IdentifiedPrescriptionObjectByCanon199 c (.visitationRight right) ->
      And (c.affectedFaithfulSurveyComplete (.visitationRight right) c.claimedEffect c.interval)
        (forall person, c.faithfulAffectedByPrescription (.visitationRight right) c.claimedEffect person c.interval ->
          c.ecclesiasticalAuthorityScopeReviewed (.visitationRight right) c.claimedEffect person c.interval))
    (obedience : forall duty, IdentifiedPrescriptionObjectByCanon199 c (.obedienceDuty duty) ->
      And (c.affectedFaithfulSurveyComplete (.obedienceDuty duty) c.claimedEffect c.interval)
        (forall person, c.faithfulAffectedByPrescription (.obedienceDuty duty) c.claimedEffect person c.interval ->
          c.ecclesiasticalAuthorityScopeReviewed (.obedienceDuty duty) c.claimedEffect person c.interval))
    (applicable : ApplicableCivilPrescriptionRuleByCanon197 c law effect)
    (complete : c.exceptionSurveyComplete)
    (noOther : forall version, Not (c.canonicalException version c.object effect c.interval c.claimant))
    (noExclusion : Not (ExcludedByCanon199 c))
    (shape : CivilEffectMatchesObjectByCanon197 c effect) :
    ReceivesCivilPrescriptionByCanon197 c effect :=
  ⟨⟨law, applicable⟩, complete, noOther, noExclusion, shape, ⟨visitation, obedience⟩⟩
#print axioms worker1_c199n7_remediation_reviewed_scope_allows_clear_reception

open CanonLaw.Stage4.TimeComputation in
theorem worker1_c203p2_remediation_mismatched_week_amount
    (c : CalendarEndpointCase) (endpoint : FinalEndpoint)
    (legallyTwo : c.legalDuration = .weeks 2) (requestedOne : c.period = .weeks 1) :
    Not (Canon203p2FinalDay c endpoint) := by
  apply mismatched_prescribed_duration_blocks_calendar_endpoint
  intro same
  rw [legallyTwo, requestedOne] at same
  nomatch same
#print axioms worker1_c203p2_remediation_mismatched_week_amount

open CanonLaw.Stage4.TimeComputation in
theorem worker1_c203p2_remediation_matching_amount_missing_applicable_rule
    (c : CalendarEndpointCase) endpoint
    (_amount : c.legalDuration = c.period)
    (missing : Not (c.applicableDurationRule c.legalDurationLaw c.source.subject c.source.interval)) :
    Not (Canon203p2FinalDay c endpoint) := by
  intro h
  cases h with
  | byCalendar _ authorized _ _ => exact missing authorized.2.2.2.2.1
  | byWeek _ _ _ _ authorized _ _ => exact missing authorized.2.2.2.2.1
#print axioms worker1_c203p2_remediation_matching_amount_missing_applicable_rule

open CanonLaw.Stage4.TimeComputation in
theorem worker1_c203p2_remediation_one_week_seven_counted_days
    (c : CalendarEndpointCase) date
    (week : c.period = .weeks 1)
    (defaultRule : UsesDefaultComputation c.source)
    (authorized : CalendarPeriodAuthorizedByCanon203p2 c)
    (validDate : c.calendar.validDate date)
    (seven : c.calendar.ordinalDay date + 1 = c.calendar.ordinalDay c.firstCountedDate + 7) :
    Canon203p2FinalDay c ⟨date, true⟩ :=
  .byWeek 1 date week defaultRule authorized validDate (by simpa [WeeklyEndpointByCanon203p2] using seven)
#print axioms worker1_c203p2_remediation_one_week_seven_counted_days

open CanonLaw.Stage4.TimeComputation in
theorem worker1_c203p2_remediation_eight_counted_days_rejected
    (c : CalendarEndpointCase) endpoint
    (week : c.period = .weeks 1)
    (eight : c.calendar.ordinalDay endpoint.date = c.calendar.ordinalDay c.firstCountedDate + 7) :
    Not (Canon203p2FinalDay c endpoint) := by
  intro h
  have counted := week_endpoint_counts_exactly_seven_days_per_week c 1 week endpoint h
  unfold WeeklyEndpointByCanon203p2 at counted
  rw [eight] at counted
  exact (Nat.ne_of_gt (Nat.lt_succ_self (c.calendar.ordinalDay c.firstCountedDate + 7))) counted
#print axioms worker1_c203p2_remediation_eight_counted_days_rejected

open CanonLaw.Stage4.TimeComputation in
theorem worker1_c203p2_remediation_week_ignores_month_year_reading
    (c : CalendarEndpointCase) n (week : c.period = .weeks n) :
    CalendarAnchorDateByCanon203p2 c = c.firstCountedDate := by
  simp [CalendarAnchorDateByCanon203p2, week]
#print axioms worker1_c203p2_remediation_week_ignores_month_year_reading

open CanonLaw.Stage4.TimeComputation in
theorem worker1_c203p2_remediation_included_trigger_first_of_seven
    (c : CalendarEndpointCase) endpoint
    (week : c.period = .weeks 1)
    (included : countInitialDay c.initial c.initialDecision = true)
    (h : Canon203p2FinalDay c endpoint) :
    c.calendar.ordinalDay endpoint.date + 1 = c.calendar.ordinalDay c.triggerDate + 7 := by
  have counted := week_endpoint_counts_exactly_seven_days_per_week c 1 week endpoint h
  unfold WeeklyEndpointByCanon203p2 at counted
  rw [c.firstCountedDateRule, included] at counted
  simpa using counted
#print axioms worker1_c203p2_remediation_included_trigger_first_of_seven

open CanonLaw.Stage4.TimeComputation in
theorem worker1_c203p2_remediation_excluded_trigger_next_date_first_of_seven
    (c : CalendarEndpointCase) endpoint
    (week : c.period = .weeks 1)
    (excluded : countInitialDay c.initial c.initialDecision = false)
    (h : Canon203p2FinalDay c endpoint) :
    c.calendar.ordinalDay endpoint.date + 1 = c.calendar.ordinalDay c.triggerDate + 8 := by
  have counted := week_endpoint_counts_exactly_seven_days_per_week c 1 week endpoint h
  unfold WeeklyEndpointByCanon203p2 at counted
  rw [c.firstCountedDateRule, excluded] at counted
  simpa [Nat.add_assoc] using counted
#print axioms worker1_c203p2_remediation_excluded_trigger_next_date_first_of_seven
