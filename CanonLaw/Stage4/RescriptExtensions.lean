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
  proposedExtension : ActId
  proposedAt : Instant
  bishopHeldOffice : facts.facts.officeHeld bishop bishopOffice proposedAt
  competentBishopForRescript : PhysicalPersonId → ActId → Prop
  extendsRescript : ActId → ActId → Prop
  linked : extendsRescript proposedExtension rescript.identity
  afterExpiry : expiredAt.tick ≤ proposedAt.tick
  justCause : Prop
  priorExtensions : List ActId
  priorExtensionOf : ActId → ActId → Instant → Prop
  rosterComplete : ∀ act, act ∈ priorExtensions ↔
    priorExtensionOf act rescript.identity proposedAt
  calendar : CalendarCorrespondence
  dateOf : Instant → CalendarDate
  dateMonotone : ∀ a b, a.tick ≤ b.tick →
    calendar.ordinalDay (dateOf a) ≤ calendar.ordinalDay (dateOf b)
  expiryDate : CalendarDate
  expiryDateMatches : dateOf expiredAt = expiryDate
  extensionEndsOn : CalendarDate

def ThreeMonthLimit (c : ExtensionCase) : CalendarDate :=
  (defaultFinalEndpoint c.calendar.model c.expiryDate (.months 3)).date

inductive MayExtendByCanon72 (c : ExtensionCase) : Prop where
  | oneTime : c.priorExtensions = [] →
      c.competentBishopForRescript c.bishop c.rescript.identity →
      c.justCause →
      c.calendar.ordinalDay (c.dateOf c.proposedAt) ≤
        c.calendar.ordinalDay c.extensionEndsOn →
      c.calendar.ordinalDay c.extensionEndsOn ≤
        c.calendar.ordinalDay (ThreeMonthLimit c) →
      MayExtendByCanon72 c

theorem first_justified_extension_within_three_months_permitted
    (c : ExtensionCase)
    (first : c.priorExtensions = [])
    (competent : c.competentBishopForRescript c.bishop c.rescript.identity)
    (cause : c.justCause)
    (afterExpiry : c.calendar.ordinalDay (c.dateOf c.proposedAt) ≤
      c.calendar.ordinalDay c.extensionEndsOn)
    (within : c.calendar.ordinalDay c.extensionEndsOn ≤
      c.calendar.ordinalDay (ThreeMonthLimit c)) :
    MayExtendByCanon72 c :=
  .oneTime first competent cause afterExpiry within

theorem second_extension_is_not_permitted_by_canon72
    (c : ExtensionCase) (prior : ActId)
    (existsPrior : prior ∈ c.priorExtensions) :
    ¬ MayExtendByCanon72 c := by
  intro permitted
  cases permitted with
  | oneTime none _ _ _ _ =>
    rw [none] at existsPrior
    cases existsPrior

theorem beyond_three_month_endpoint_is_not_permitted
    (c : ExtensionCase)
    (late : c.calendar.ordinalDay (ThreeMonthLimit c) <
      c.calendar.ordinalDay c.extensionEndsOn) :
    ¬ MayExtendByCanon72 c := by
  intro permitted
  cases permitted with
  | oneTime _ _ _ _ within => exact (Nat.not_le_of_gt late) within

theorem exactly_three_month_endpoint_is_within_limit
    (c : ExtensionCase)
    (first : c.priorExtensions = [])
    (competent : c.competentBishopForRescript c.bishop c.rescript.identity)
    (cause : c.justCause)
    (startBeforeLimit : c.calendar.ordinalDay (c.dateOf c.proposedAt) ≤
      c.calendar.ordinalDay (ThreeMonthLimit c))
    (exact : c.extensionEndsOn = ThreeMonthLimit c) :
    MayExtendByCanon72 c := by
  refine MayExtendByCanon72.oneTime first competent cause ?_ ?_
  · rw [exact]
    exact startBeforeLimit
  · rw [exact]
    exact Nat.le_refl _

end CanonLaw.Stage4.RescriptExtensions
