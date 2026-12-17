import CanonLaw.Stage4.AdministrativeActs
import CanonLaw.Stage4.TimeComputation

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
c.72. Three months uses a supplied calendar correspondence; no canonical
calendar convention or current validity of a rescript is inferred. -/
namespace CanonLaw.Stage4.RescriptExtensions

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs
open CanonLaw.Stage4.TimeComputation

structure ExtensionCase where
  facts : CoherentFacts
  rescript : SingularAct
  rescriptKind : rescript.kind = .rescript
  apostolicSeeIssuer : SubjectId → Prop
  apostolicRescript : apostolicSeeIssuer rescript.issuer
  expiredAt : Instant
  rescriptExpired : ActId → Instant → Prop
  actualExpiry : rescriptExpired rescript.identity expiredAt
  bishop : PhysicalPersonId
  bishopOffice : OfficeId
  diocesanBishopOffice : OfficeId → Prop
  bishopOfficeKind : diocesanBishopOffice bishopOffice
  extension : Act
  extensionEvent : Event
  extensionCoherent : actCoherent facts extension
  eventCoherentHere : eventCoherent facts extensionEvent
  extensionEventMatches : extension.event = extensionEvent.id
  bishopHeldOffice : facts.facts.officeHeld bishop bishopOffice
    extensionEvent.occurredAt
  bishopActor : facts.facts.participant extension.id (.physical bishop) .actor
  extendsRescript : ActId → ActId → Prop
  linked : extendsRescript extension.id rescript.identity
  afterExpiry : expiredAt.tick ≤ extensionEvent.occurredAt.tick
  justCause : Prop
  priorExtensions : List ActId
  priorExtensionOf : ActId → ActId → Prop
  rosterComplete : ∀ act, act ∈ priorExtensions ↔
    priorExtensionOf act rescript.identity
  calendar : CalendarCorrespondence
  dateOf : Instant → CalendarDate
  expiryDate : CalendarDate
  expiryDateMatches : dateOf expiredAt = expiryDate
  extensionEndsOn : CalendarDate

def ThreeMonthLimit (c : ExtensionCase) : CalendarDate :=
  (defaultFinalEndpoint c.calendar.model c.expiryDate (.months 3)).date

inductive MayExtendByCanon72 (c : ExtensionCase) : Prop where
  | oneTime : c.priorExtensions = [] →
      c.justCause →
      c.calendar.ordinalDay c.expiryDate ≤
        c.calendar.ordinalDay c.extensionEndsOn →
      c.calendar.ordinalDay c.extensionEndsOn ≤
        c.calendar.ordinalDay (ThreeMonthLimit c) →
      MayExtendByCanon72 c

theorem first_justified_extension_within_three_months_permitted
    (c : ExtensionCase)
    (first : c.priorExtensions = []) (cause : c.justCause)
    (afterExpiry : c.calendar.ordinalDay c.expiryDate ≤
      c.calendar.ordinalDay c.extensionEndsOn)
    (within : c.calendar.ordinalDay c.extensionEndsOn ≤
      c.calendar.ordinalDay (ThreeMonthLimit c)) :
    MayExtendByCanon72 c :=
  .oneTime first cause afterExpiry within

theorem second_extension_is_not_permitted_by_canon72
    (c : ExtensionCase) (prior : ActId)
    (existsPrior : prior ∈ c.priorExtensions) :
    ¬ MayExtendByCanon72 c := by
  intro permitted
  cases permitted with
  | oneTime none _ _ _ =>
    rw [none] at existsPrior
    cases existsPrior

theorem beyond_three_month_endpoint_is_not_permitted
    (c : ExtensionCase)
    (late : c.calendar.ordinalDay (ThreeMonthLimit c) <
      c.calendar.ordinalDay c.extensionEndsOn) :
    ¬ MayExtendByCanon72 c := by
  intro permitted
  cases permitted with
  | oneTime _ _ _ within => exact (Nat.not_le_of_gt late) within

theorem exactly_three_month_endpoint_is_within_limit
    (c : ExtensionCase)
    (first : c.priorExtensions = []) (cause : c.justCause)
    (startBeforeLimit : c.calendar.ordinalDay c.expiryDate ≤
      c.calendar.ordinalDay (ThreeMonthLimit c))
    (exact : c.extensionEndsOn = ThreeMonthLimit c) :
    MayExtendByCanon72 c := by
  refine MayExtendByCanon72.oneTime first cause ?_ ?_
  · rw [exact]
    exact startBeforeLimit
  · rw [exact]
    exact Nat.le_refl _

end CanonLaw.Stage4.RescriptExtensions
