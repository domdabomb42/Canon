import CanonLaw.Stage4.PersonsAndDomicile
import CanonLaw.Stage4.TimeComputation
import CanonLaw.Stage4.DomicileDerivation

/-! C.102 §§1–3, local witness in `data/processed/reconciled-candidate-inventory.json`.
The selected calendar and its instant-to-date interpretation are supplied;
this file establishes no canonical calendar convention or law-in-force status. -/
namespace CanonLaw.Stage4.ResidenceReckoning

open CanonLaw.Ontology
open CanonLaw.Stage4

inductive PlaceScope where
  | parish (place : TerritoryId)
  | diocese (place : TerritoryId)

def PlaceScope.territory : PlaceScope → TerritoryId
  | .parish place | .diocese place => place

/-- Residence is a fact throughout an episode, including both endpoints.
The world supplies a coherent interpretation of instant and calendar date. -/
structure ResidenceWorld where
  calendar : TimeComputation.CalendarCorrespondence
  dateAt : Instant → CalendarDate
  dateMonotone : ∀ a b, a.tick ≤ b.tick →
    calendar.ordinalDay (dateAt a) ≤ calendar.ordinalDay (dateAt b)
  laterMonthsAdvance : ∀ date n, 0 < n →
    calendar.ordinalDay date <
      calendar.ordinalDay
        (TimeComputation.defaultFinalEndpoint calendar.model date (.months n)).date
  laterYearsAdvance : ∀ date n, 0 < n →
    calendar.ordinalDay date <
      calendar.ordinalDay
        (TimeComputation.defaultFinalEndpoint calendar.model date (.years n)).date
  scopeRecognizedAt : PlaceScope → Instant → Prop
  resides : PhysicalPersonId → TerritoryId → Instant → Prop
  presentAt : PhysicalPersonId → TerritoryId → Instant → Prop
  intendsPermanentUnlessCalled : PhysicalPersonId → TerritoryId → Instant → Prop
  intendsAtLeastThreeMonthsUnlessCalled : PhysicalPersonId → TerritoryId → Instant → Prop

structure ResidenceEpisode (w : ResidenceWorld) where
  person : PhysicalPersonId
  scope : PlaceScope
  beginning : Instant
  ending : Instant
  ordered : beginning.tick ≤ ending.tick
  recognizedThroughout : ∀ t, beginning.tick ≤ t.tick → t.tick ≤ ending.tick →
    w.scopeRecognizedAt scope t
  throughout : ∀ t, beginning.tick ≤ t.tick → t.tick ≤ ending.tick →
    w.resides person scope.territory t

def ResidenceEpisode.completedYears (w : ResidenceWorld)
    (e : ResidenceEpisode w) (n : Nat) : Prop :=
  w.calendar.ordinalDay
      (TimeComputation.defaultFinalEndpoint w.calendar.model
        (w.dateAt e.beginning) (.years n)).date ≤
    w.calendar.ordinalDay (w.dateAt e.ending)

def ResidenceEpisode.completedMonths (w : ResidenceWorld)
    (e : ResidenceEpisode w) (n : Nat) : Prop :=
  w.calendar.ordinalDay
      (TimeComputation.defaultFinalEndpoint w.calendar.model
        (w.dateAt e.beginning) (.months n)).date ≤
    w.calendar.ordinalDay (w.dateAt e.ending)

/-- The two disjunctive acquisition routes are separate constructors. An
episode's residence fact cannot be replaced by an elapsed-date assertion. -/
inductive DomicileAcquired (w : ResidenceWorld) :
    PhysicalPersonId → PlaceScope → Instant → Prop where
  | intention (p : PhysicalPersonId) (scope : PlaceScope) (t : Instant) :
      w.scopeRecognizedAt scope t →
      w.resides p scope.territory t →
      w.intendsPermanentUnlessCalled p scope.territory t →
      DomicileAcquired w p scope t
  | fiveYears (e : ResidenceEpisode w) :
      e.completedYears w 5 → DomicileAcquired w e.person e.scope e.ending

inductive QuasiDomicileAcquired (w : ResidenceWorld) :
    PhysicalPersonId → PlaceScope → Instant → Prop where
  | intention (p : PhysicalPersonId) (scope : PlaceScope) (t : Instant) :
      w.scopeRecognizedAt scope t →
      w.resides p scope.territory t →
      w.intendsAtLeastThreeMonthsUnlessCalled p scope.territory t →
      QuasiDomicileAcquired w p scope t
  | threeMonths (e : ResidenceEpisode w) :
      e.completedMonths w 3 → QuasiDomicileAcquired w e.person e.scope e.ending

theorem five_year_episode_acquires_domicile (w : ResidenceWorld)
    (e : ResidenceEpisode w) (elapsed : e.completedYears w 5) :
    DomicileAcquired w e.person e.scope e.ending :=
  .fiveYears e elapsed

theorem three_month_episode_acquires_quasi_domicile (w : ResidenceWorld)
    (e : ResidenceEpisode w) (elapsed : e.completedMonths w 3) :
    QuasiDomicileAcquired w e.person e.scope e.ending :=
  .threeMonths e elapsed

theorem five_year_route_requires_later_calendar_date (w : ResidenceWorld)
    (e : ResidenceEpisode w) (elapsed : e.completedYears w 5) :
    w.calendar.ordinalDay (w.dateAt e.beginning) <
      w.calendar.ordinalDay (w.dateAt e.ending) :=
  Nat.lt_of_lt_of_le (w.laterYearsAdvance (w.dateAt e.beginning) 5 (by decide)) elapsed

theorem three_month_route_requires_later_calendar_date (w : ResidenceWorld)
    (e : ResidenceEpisode w) (elapsed : e.completedMonths w 3) :
    w.calendar.ordinalDay (w.dateAt e.beginning) <
      w.calendar.ordinalDay (w.dateAt e.ending) :=
  Nat.lt_of_lt_of_le (w.laterMonthsAdvance (w.dateAt e.beginning) 3 (by decide)) elapsed

theorem elapsed_date_without_continuous_residence_is_insufficient
    (w : ResidenceWorld) (p : PhysicalPersonId) (scope : PlaceScope)
    (t : Instant) (absent : ¬ w.resides p scope.territory t) :
    ¬ DomicileAcquired w p scope t ∧
      ¬ QuasiDomicileAcquired w p scope t := by
  constructor
  · intro h
    cases h with
    | intention _ _ _ _ residence _ => exact absent residence
    | fiveYears e _ => exact absent (e.throughout e.ending e.ordered (Nat.le_refl _))
  · intro h
    cases h with
    | intention _ _ _ _ residence _ => exact absent residence
    | threeMonths e _ => exact absent (e.throughout e.ending e.ordered (Nat.le_refl _))

/-- C.102 §3: location classifies a home already acquired. A parish home
also lies in its diocese under the separately supplied parish map. -/
inductive HomeScopeClass where | parochial | diocesan

def classifiedHome (w : ResidenceWorld) (p : PhysicalPersonId)
    (scope : PlaceScope) (t : Instant) (kind : HomeScopeClass) : Prop :=
  (DomicileAcquired w p scope t ∨ QuasiDomicileAcquired w p scope t) ∧
    match scope, kind with
    | .parish _, .parochial => True
    | .diocese _, .diocesan => True
    | _, _ => False

theorem acquired_parish_home_is_parochial (w : ResidenceWorld)
    (p : PhysicalPersonId) (parish : TerritoryId) (t : Instant)
    (h : DomicileAcquired w p (.parish parish) t ∨
      QuasiDomicileAcquired w p (.parish parish) t) :
    classifiedHome w p (.parish parish) t .parochial := ⟨h, trivial⟩

theorem acquired_diocesan_home_is_diocesan (w : ResidenceWorld)
    (p : PhysicalPersonId) (diocese : TerritoryId) (t : Instant)
    (h : DomicileAcquired w p (.diocese diocese) t ∨
      QuasiDomicileAcquired w p (.diocese diocese) t) :
    classifiedHome w p (.diocese diocese) t .diocesan := ⟨h, trivial⟩

/-- Existing homes may be retained, derivative, or otherwise established.
Classification does not require that acquisition occur at the assessment instant. -/
def classifiedExistingHome (w : ResidenceWorld) (f : PersonsAndDomicile.PlaceFacts)
    (map : PersonsAndDomicile.EcclesiasticalMap) (p : PhysicalPersonId)
    (scope : PlaceScope) (t : Instant) : Prop :=
  w.scopeRecognizedAt scope t ∧
    match scope with
    | .parish parish => PersonsAndDomicile.parochialHome f p parish t
    | .diocese diocese => PersonsAndDomicile.diocesanHome map f p diocese t

theorem existing_parish_home_classified_without_new_acquisition
    (w : ResidenceWorld) (f : PersonsAndDomicile.PlaceFacts)
    (map : PersonsAndDomicile.EcclesiasticalMap) (p : PhysicalPersonId)
    (parish : TerritoryId) (t : Instant)
    (recognized : w.scopeRecognizedAt (.parish parish) t)
    (home : PersonsAndDomicile.parochialHome f p parish t) :
    classifiedExistingHome w f map p (.parish parish) t := ⟨recognized, home⟩

theorem diocesan_only_home_classified_without_parish
    (w : ResidenceWorld) (f : PersonsAndDomicile.PlaceFacts)
    (map : PersonsAndDomicile.EcclesiasticalMap) (p : PhysicalPersonId)
    (diocese : TerritoryId) (t : Instant)
    (recognized : w.scopeRecognizedAt (.diocese diocese) t)
    (home : PersonsAndDomicile.diocesanOnlyHome map f p diocese t) :
    classifiedExistingHome w f map p (.diocese diocese) t := ⟨recognized, home.1⟩

/-- An acquired residence can be consumed by legacy home classifications.
The carrier is explicitly derived from this world's acquisition relation. -/
def derivedPlaceFacts (w : ResidenceWorld) : PersonsAndDomicile.PlaceFacts where
  domicile p place t := ∃ scope, scope.territory = place ∧ DomicileAcquired w p scope t
  quasiDomicile p place t := ∃ scope, scope.territory = place ∧
    QuasiDomicileAcquired w p scope t
  resides := w.resides
  presentAt := w.presentAt
  intendsPermanent := w.intendsPermanentUnlessCalled
  intendsThreeMonths := w.intendsAtLeastThreeMonthsUnlessCalled
  completedFiveYears p place t := ∃ e : ResidenceEpisode w,
    e.person = p ∧ e.scope.territory = place ∧ e.ending = t ∧ e.completedYears w 5
  completedThreeMonths p place t := ∃ e : ResidenceEpisode w,
    e.person = p ∧ e.scope.territory = place ∧ e.ending = t ∧ e.completedMonths w 3

theorem domicile_acquisition_enters_shared_place_facts (w : ResidenceWorld)
    (p : PhysicalPersonId) (scope : PlaceScope) (t : Instant)
    (h : DomicileAcquired w p scope t) :
    PersonsAndDomicile.residentAt (derivedPlaceFacts w) p scope.territory t :=
  ⟨scope, rfl, h⟩

theorem quasi_acquisition_enters_shared_place_facts (w : ResidenceWorld)
    (p : PhysicalPersonId) (scope : PlaceScope) (t : Instant)
    (h : QuasiDomicileAcquired w p scope t) :
    PersonsAndDomicile.temporaryResidentAt (derivedPlaceFacts w) p scope.territory t :=
  ⟨scope, rfl, h⟩

/-- A completed residence episode supplies the home used by c.107's
pastoral-territory rule, with its parish-to-diocese relation still explicit. -/
theorem five_year_parish_episode_yields_proper_pastor_and_ordinary
    (w : ResidenceWorld) (e : ResidenceEpisode w)
    (parish diocese : TerritoryId)
    (scope : e.scope = .parish parish)
    (elapsed : e.completedYears w 5)
    (m : DomicileDerivation.PastoralTerritoryModel)
    (sameFacts : m.facts = derivedPlaceFacts w)
    (within : m.map.parishOf parish diocese)
    (pastor : m.canonicallyPastorOfficeForParish (m.pastorOf parish) parish e.ending)
    (ordinary : m.canonicallyOrdinaryOfficeForDiocese (m.ordinaryOf diocese) diocese e.ending) :
    DomicileDerivation.ProperPastorByCanon107 m e.person e.ending
      (m.pastorOf parish) ∧
    DomicileDerivation.ProperOrdinaryByCanon107 m e.person e.ending
      (m.ordinaryOf diocese) := by
  have acquired := five_year_episode_acquires_domicile w e elapsed
  rw [scope] at acquired
  have home : PersonsAndDomicile.parochialHome m.facts e.person parish e.ending := by
    rw [sameFacts]
    exact Or.inl ⟨.parish parish, rfl, acquired⟩
  exact DomicileDerivation.parochial_home_yields_pastor_and_ordinary
    m e.person parish diocese e.ending within home pastor ordinary

end CanonLaw.Stage4.ResidenceReckoning
