import CanonLaw.Stage4.DecreeEffectAndNotice
import CanonLaw.Stage4.TimeComputation
import CanonLaw.Stage4.CollegialAndJuridicActs

/-! C.57 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. The default three-month
deadline is computed only from an identified received petition or recourse.
A law-ordered decree still creates a response duty, but c.57 does not state a
starting event for a law-only three-month computation. -/
namespace CanonLaw.Stage4.DecreeResponseTime

open CanonLaw.Ontology

inductive RequestKind where | petition | recourse

structure ReceivedRequest where
  identity : ActId
  kind : RequestKind
  party : SubjectId
  receivedAt : Instant

structure AlternativeResponsePeriod where
  source : WitnessId
  request : ActId
  due : CalendarDate
  prescribesThisPeriod : WitnessId → ActId → CalendarDate → Prop
  identifiedPrescription : prescribesThisPeriod source request due

structure ResponseCase where
  decree : DecreesAndPrecepts.DecreeCase
  authority : SubjectId
  authorityMatches : authority = decree.act.issuer
  authorityCompetentForDecree : Prop
  calendar : TimeComputation.CalendarCorrespondence
  dateAt : Instant → CalendarDate
  dateMonotone : ∀ a b, a.tick ≤ b.tick →
    calendar.ordinalDay (dateAt a) ≤ calendar.ordinalDay (dateAt b)
  threeMonthsAdvance : ∀ date,
    calendar.ordinalDay date < calendar.ordinalDay
      (TimeComputation.defaultFinalEndpoint calendar.model date (.months 3)).date
  lawOrdersDecree : WitnessId → ActId → Prop
  request : Option ReceivedRequest
  interestedParty : SubjectId → ActId → Prop
  legitimatelyProposed : ActId → Prop
  seeksThisDecree : ActId → ActId → Prop
  receivedByAuthority : ActId → SubjectId → Instant → Prop
  applicableAlternative : AlternativeResponsePeriod → Prop
  alternativeSurveyComplete : ActId → Prop
  decreeGivenAt : ActId → Instant → Prop
  omissionAct : ActId

inductive DutyToProvideByCanon57p1 (c : ResponseCase) : Prop where
  | lawOrdered (source : WitnessId) :
      c.authorityCompetentForDecree →
      c.lawOrdersDecree source c.decree.act.identity →
      DutyToProvideByCanon57p1 c
  | requested (r : ReceivedRequest) :
      c.authorityCompetentForDecree →
      c.request = some r →
      c.seeksThisDecree r.identity c.decree.act.identity →
      c.interestedParty r.party r.identity →
      c.legitimatelyProposed r.identity →
      c.receivedByAuthority r.identity c.authority r.receivedAt →
      DutyToProvideByCanon57p1 c

def defaultThreeMonthDue (c : ResponseCase) (r : ReceivedRequest) :
    CalendarDate :=
  (TimeComputation.defaultFinalEndpoint c.calendar.model
    (c.dateAt r.receivedAt) (.months 3)).date

inductive Canon57Deadline (c : ResponseCase) (r : ReceivedRequest) :
    CalendarDate → Prop where
  | default :
      c.alternativeSurveyComplete r.identity →
      (∀ a, a.request = r.identity → ¬ c.applicableAlternative a) →
      Canon57Deadline c r (defaultThreeMonthDue c r)
  | alternative (a : AlternativeResponsePeriod) :
      c.applicableAlternative a → a.request = r.identity →
      Canon57Deadline c r a.due

def RequestQualifies (c : ResponseCase) (r : ReceivedRequest) : Prop :=
  c.authorityCompetentForDecree ∧ c.request = some r ∧
    c.seeksThisDecree r.identity c.decree.act.identity ∧
    c.interestedParty r.party r.identity ∧
    c.legitimatelyProposed r.identity ∧
    c.receivedByAuthority r.identity c.authority r.receivedAt

def RespondedBy (c : ResponseCase) (t : Instant) : Prop :=
  ∃ issueTime, issueTime.tick ≤ t.tick ∧
    c.decreeGivenAt c.decree.act.identity issueTime

/-- P.1's temporal duty is attached to receipt. For a law-only order,
`DutyToProvideByCanon57p1` holds, but no receipt deadline is invented. -/
def TimelyResponseByCanon57p1 (c : ResponseCase)
    (r : ReceivedRequest) (t : Instant) : Prop :=
  RequestQualifies c r ∧
    r.receivedAt.tick ≤ t.tick ∧
    ∃ due, Canon57Deadline c r due ∧
      c.calendar.ordinalDay (c.dateAt t) ≤ c.calendar.ordinalDay due ∧
      c.decreeGivenAt c.decree.act.identity t

theorem legitimate_received_request_creates_response_duty
    (c : ResponseCase) (r : ReceivedRequest)
    (qualifies : RequestQualifies c r) :
    DutyToProvideByCanon57p1 c :=
  .requested r qualifies.1 qualifies.2.1 qualifies.2.2.1
    qualifies.2.2.2.1 qualifies.2.2.2.2.1 qualifies.2.2.2.2.2

theorem default_three_month_deadline_without_other_law
    (c : ResponseCase) (r : ReceivedRequest)
    (complete : c.alternativeSurveyComplete r.identity)
    (none : ∀ a, a.request = r.identity → ¬ c.applicableAlternative a) :
    Canon57Deadline c r (defaultThreeMonthDue c r) :=
  .default complete none

theorem identified_alternative_selects_its_deadline
    (c : ResponseCase) (r : ReceivedRequest)
    (a : AlternativeResponsePeriod)
    (selected : c.applicableAlternative a)
    (sameRequest : a.request = r.identity) :
    Canon57Deadline c r a.due :=
  .alternative a selected sameRequest

theorem default_deadline_is_later_than_receipt_date
    (c : ResponseCase) (r : ReceivedRequest) :
    c.calendar.ordinalDay (c.dateAt r.receivedAt) <
      c.calendar.ordinalDay (defaultThreeMonthDue c r) :=
  c.threeMonthsAdvance (c.dateAt r.receivedAt)

def DeadlinePassedAt (c : ResponseCase)
    (r : ReceivedRequest) (t : Instant) : Prop :=
  r.receivedAt.tick ≤ t.tick ∧
    ∃ due, Canon57Deadline c r due ∧
      c.calendar.ordinalDay due < c.calendar.ordinalDay (c.dateAt t)

/-- Negative only for further recourse, not a substantive adverse decree. -/
def PresumedNegativeForFurtherRecourseByCanon57p2
    (c : ResponseCase) (r : ReceivedRequest) (t : Instant) : Prop :=
  RequestQualifies c r ∧ DeadlinePassedAt c r t ∧ ¬ RespondedBy c t

theorem elapsed_unanswered_request_is_presumed_negative_for_recourse
    (c : ResponseCase) (r : ReceivedRequest) (t : Instant)
    (request : RequestQualifies c r)
    (elapsed : DeadlinePassedAt c r t)
    (unanswered : ¬ RespondedBy c t) :
    PresumedNegativeForFurtherRecourseByCanon57p2 c r t :=
  ⟨request, elapsed, unanswered⟩

theorem actual_response_blocks_canon57_negative_presumption
    (c : ResponseCase) (r : ReceivedRequest) (t : Instant)
    (response : RespondedBy c t) :
    ¬ PresumedNegativeForFurtherRecourseByCanon57p2 c r t := by
  intro presumed
  exact presumed.2.2 response

theorem deadline_day_itself_is_not_after_deadline
    (c : ResponseCase) (r : ReceivedRequest) (t : Instant)
    (due : CalendarDate)
    (uniqueDeadline : ∀ d, Canon57Deadline c r d → d = due)
    (sameDate : c.calendar.ordinalDay (c.dateAt t) =
      c.calendar.ordinalDay due) :
    ¬ DeadlinePassedAt c r t := by
  intro passed
  rcases passed.2 with ⟨d, selected, later⟩
  rw [uniqueDeadline d selected, sameDate] at later
  exact (Nat.lt_irrefl _) later

/-- P.3 preserves the authority's underlying duty despite p.2's
procedural presumption. -/
theorem presumed_negative_response_does_not_end_issue_duty
    (c : ResponseCase) (r : ReceivedRequest) (t : Instant)
    (presumed : PresumedNegativeForFurtherRecourseByCanon57p2 c r t) :
    DutyToProvideByCanon57p1 c :=
  legitimate_received_request_creates_response_duty c r presumed.1

structure ResponseDamageCase where
  response : ResponseCase
  damage : CollegialAndJuridicActs.DamageCase
  sameOmissionAct : damage.act.id = response.omissionAct
  sameResponsibleAuthority : damage.actor = response.authority

theorem unlawful_damaging_omission_keeps_canon128_reparation_duty
    (c : ResponseDamageCase) (r : ReceivedRequest) (t : Instant)
    (presumed : PresumedNegativeForFurtherRecourseByCanon57p2
      c.response r t)
    (juridic : c.damage.kind = .juridic)
    (reading : c.damage.reading = .unlawfulActSufficient)
    (unlawful : c.damage.illegitimate)
    (damage : c.damage.damageInflictedBy c.damage.act.id c.damage.victim) :
    DutyToProvideByCanon57p1 c.response ∧
      CollegialAndJuridicActs.ReparationDutyByCanon128 c.damage := by
  exact ⟨presumed_negative_response_does_not_end_issue_duty
    c.response r t presumed,
    CollegialAndJuridicActs.juridic_damage_requires_reparation_without_fault_premise
      c.damage juridic unlawful reading damage⟩

theorem culpable_juridic_omission_keeps_canon128_reparation_duty
    (c : ResponseDamageCase) (r : ReceivedRequest) (t : Instant)
    (presumed : PresumedNegativeForFurtherRecourseByCanon57p2 c.response r t)
    (juridic : c.damage.kind = .juridic)
    (_reading : c.damage.reading = .faultRequired)
    (unlawful : c.damage.illegitimate)
    (fault : c.damage.fraud ∨ c.damage.negligence)
    (damage : c.damage.damageInflictedBy c.damage.act.id c.damage.victim) :
    DutyToProvideByCanon57p1 c.response ∧
      CollegialAndJuridicActs.ReparationDutyByCanon128 c.damage :=
  ⟨presumed_negative_response_does_not_end_issue_duty c.response r t presumed,
    CollegialAndJuridicActs.juridic_damage_requires_reparation_with_fault
      c.damage juridic unlawful fault damage⟩

theorem issue_duty_remains_without_fault_required_reparation
    (c : ResponseDamageCase) (r : ReceivedRequest) (t : Instant)
    (presumed : PresumedNegativeForFurtherRecourseByCanon57p2 c.response r t)
    (reading : c.damage.reading = .faultRequired)
    (noDolus : ¬ c.damage.fraud) (noCulpa : ¬ c.damage.negligence) :
    DutyToProvideByCanon57p1 c.response ∧
      ¬ CollegialAndJuridicActs.ReparationDutyByCanon128 c.damage := by
  refine ⟨presumed_negative_response_does_not_end_issue_duty c.response r t presumed,?_⟩
  intro duty
  cases duty with
  | juridic _ _ scope _ =>
    rcases scope with alternate | fault
    · rw [reading] at alternate
      cases alternate
    · exact fault.elim noDolus noCulpa
  | otherFraud _ _ fraud _ => exact noDolus fraud
  | otherNegligence _ _ negligence _ => exact noCulpa negligence

theorem negligent_damaging_omission_keeps_canon128_reparation_duty
    (c : ResponseDamageCase) (r : ReceivedRequest) (t : Instant)
    (presumed : PresumedNegativeForFurtherRecourseByCanon57p2
      c.response r t)
    (other : c.damage.kind = .other)
    (unlawful : c.damage.illegitimate)
    (negligent : c.damage.negligence)
    (damage : c.damage.damageInflictedBy c.damage.act.id c.damage.victim) :
    DutyToProvideByCanon57p1 c.response ∧
      CollegialAndJuridicActs.ReparationDutyByCanon128 c.damage := by
  exact ⟨presumed_negative_response_does_not_end_issue_duty
    c.response r t presumed,
    CollegialAndJuridicActs.negligent_other_act_requires_reparation
      c.damage other unlawful negligent damage⟩

theorem fraudulent_damaging_omission_keeps_canon128_reparation_duty
    (c : ResponseDamageCase) (r : ReceivedRequest) (t : Instant)
    (presumed : PresumedNegativeForFurtherRecourseByCanon57p2
      c.response r t)
    (other : c.damage.kind = .other)
    (unlawful : c.damage.illegitimate)
    (fraud : c.damage.fraud)
    (damage : c.damage.damageInflictedBy c.damage.act.id c.damage.victim) :
    DutyToProvideByCanon57p1 c.response ∧
      CollegialAndJuridicActs.ReparationDutyByCanon128 c.damage := by
  exact ⟨presumed_negative_response_does_not_end_issue_duty
    c.response r t presumed,
    .otherFraud other unlawful fraud damage⟩

end CanonLaw.Stage4.DecreeResponseTime
