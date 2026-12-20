import CanonLaw.Stage4.AgeAdapters
import CanonLaw.Core.ValidatedKinship

/-! Local witness scope: CIC 1983 cc.96, 100–110. Residence, marriage
validity, adoption and ecclesial standing are supplied facts, not inferred
from identifiers or candidate Boolean gates. -/
namespace CanonLaw.Stage4.PersonsAndDomicile

open CanonLaw.Ontology

structure EcclesialStatus where
  baptized : Prop
  inCommunion : Prop
  sanctionBlocks : Prop

def rightsUnblocked (s : EcclesialStatus) : Prop :=
  s.baptized ∧ s.inCommunion ∧ ¬ s.sanctionBlocks

theorem baptism_alone_does_not_establish_unblocked_rights :
    ∃ s : EcclesialStatus, s.baptized ∧ ¬ rightsUnblocked s := by
  exact ⟨⟨True, False, False⟩, trivial, by simp [rightsUnblocked]⟩

structure PlaceFacts where
  domicile : PhysicalPersonId → TerritoryId → Instant → Prop
  quasiDomicile : PhysicalPersonId → TerritoryId → Instant → Prop
  resides : PhysicalPersonId → TerritoryId → Instant → Prop
  intendsPermanent : PhysicalPersonId → TerritoryId → Instant → Prop
  intendsThreeMonths : PhysicalPersonId → TerritoryId → Instant → Prop
  completedFiveYears : PhysicalPersonId → TerritoryId → Instant → Prop
  completedThreeMonths : PhysicalPersonId → TerritoryId → Instant → Prop
  presentAt : PhysicalPersonId → TerritoryId → Instant → Prop

def domicileAcquisitionGround (f : PlaceFacts) (p : PhysicalPersonId)
    (place : TerritoryId) (t : Instant) : Prop :=
  f.resides p place t ∧
    (f.intendsPermanent p place t ∨ f.completedFiveYears p place t)

def quasiAcquisitionGround (f : PlaceFacts) (p : PhysicalPersonId)
    (place : TerritoryId) (t : Instant) : Prop :=
  f.resides p place t ∧
    (f.intendsThreeMonths p place t ∨ f.completedThreeMonths p place t)

/-- Classification at one place; global absence requires a separate premise. -/
def residentAt (f : PlaceFacts) (p : PhysicalPersonId) (place : TerritoryId)
    (t : Instant) : Prop := f.domicile p place t
def temporaryResidentAt (f : PlaceFacts) (p : PhysicalPersonId)
    (place : TerritoryId) (t : Instant) : Prop := f.quasiDomicile p place t
def transientAt (f : PlaceFacts) (p : PhysicalPersonId) (t : Instant) : Prop :=
  ∀ place, ¬ f.domicile p place t ∧ ¬ f.quasiDomicile p place t

/-- Canon 100's traveler retains a home somewhere, but is currently outside
every place where either kind of home is held. `current` is the supplied
actual location; it is not the sustained residence used for c.102. -/
def travelerAt (f : PlaceFacts) (p : PhysicalPersonId) (current : TerritoryId)
    (t : Instant) : Prop :=
  f.presentAt p current t ∧ ¬ f.domicile p current t ∧ ¬ f.quasiDomicile p current t ∧
  (∃ home, f.domicile p home t ∨ f.quasiDomicile p home t)

theorem traveler_retains_home (f : PlaceFacts) (p : PhysicalPersonId)
    (current : TerritoryId) (t : Instant) (h : travelerAt f p current t) :
    ∃ home, residentAt f p home t ∨ temporaryResidentAt f p home t := by
  exact h.2.2.2

theorem traveler_not_transient (f : PlaceFacts) (p : PhysicalPersonId)
    (current : TerritoryId) (t : Instant) (h : travelerAt f p current t) :
    ¬ transientAt f p t := by
  intro ht
  rcases h.2.2.2 with ⟨home, hd | hq⟩
  · exact (ht home).1 hd
  · exact (ht home).2 hq

theorem traveler_not_resident_at_current (f : PlaceFacts)
    (p : PhysicalPersonId) (current : TerritoryId) (t : Instant)
    (h : travelerAt f p current t) :
    ¬ residentAt f p current t ∧ ¬ temporaryResidentAt f p current t :=
  ⟨h.2.1, h.2.2.1⟩

theorem no_local_home_with_no_retained_home_is_not_travel
    (f : PlaceFacts) (p : PhysicalPersonId) (current : TerritoryId)
    (t : Instant) (h : transientAt f p t) : ¬ travelerAt f p current t := by
  intro traveler
  exact (traveler_not_transient f p current t traveler) h

/-- A concrete c.100 boundary: a retained domicile and residence elsewhere
give traveler status, whereas a person with no home is transient. -/
theorem traveler_and_transient_cases_are_satisfiable
    (p : PhysicalPersonId) (t : Instant) (home current : TerritoryId)
    (distinct : current ≠ home) :
    (∃ f : PlaceFacts, ∃ p current t, travelerAt f p current t) ∧
    (∃ f : PlaceFacts, ∃ p t, transientAt f p t) := by
  constructor
  · let f : PlaceFacts := ⟨fun _ place _ => place = home,
      fun _ _ _ => False, fun _ _ _ => True,
      fun _ _ _ => False, fun _ _ _ => False,
      fun _ _ _ => False, fun _ _ _ => False, fun _ _ _ => True⟩
    refine ⟨f, p, current, t, ?_⟩
    exact ⟨trivial, distinct, (fun impossible => impossible),
      home, Or.inl rfl⟩
  · let f : PlaceFacts := ⟨fun _ _ _ => False, fun _ _ _ => False,
      fun _ _ _ => True, fun _ _ _ => False, fun _ _ _ => False,
      fun _ _ _ => False, fun _ _ _ => False, fun _ _ _ => True⟩
    exact ⟨f, p, t, fun _ =>
      ⟨(fun impossible => impossible), (fun impossible => impossible)⟩⟩

/-- The c.102 acquisition effects are laws of a supplied domicile model.
The converse is deliberately absent: c.105 also supplies derivative homes. -/
structure AcquisitionModel where
  facts : PlaceFacts
  domicileFromGround : ∀ p place t,
    domicileAcquisitionGround facts p place t → facts.domicile p place t
  quasiFromGround : ∀ p place t,
    quasiAcquisitionGround facts p place t → facts.quasiDomicile p place t

theorem five_complete_years_make_resident (m : AcquisitionModel)
    (p : PhysicalPersonId) (place : TerritoryId) (t : Instant)
    (residence : m.facts.resides p place t)
    (fiveYears : m.facts.completedFiveYears p place t) :
    residentAt m.facts p place t := by
  exact m.domicileFromGround p place t ⟨residence, Or.inr fiveYears⟩

theorem permanent_intention_makes_resident (m : AcquisitionModel)
    (p : PhysicalPersonId) (place : TerritoryId) (t : Instant)
    (residence : m.facts.resides p place t)
    (intention : m.facts.intendsPermanent p place t) :
    residentAt m.facts p place t := by
  exact m.domicileFromGround p place t ⟨residence, Or.inl intention⟩

theorem three_complete_months_make_temporary_resident (m : AcquisitionModel)
    (p : PhysicalPersonId) (place : TerritoryId) (t : Instant)
    (residence : m.facts.resides p place t)
    (threeMonths : m.facts.completedThreeMonths p place t) :
    temporaryResidentAt m.facts p place t := by
  exact m.quasiFromGround p place t ⟨residence, Or.inr threeMonths⟩

theorem three_month_intention_makes_temporary_resident (m : AcquisitionModel)
    (p : PhysicalPersonId) (place : TerritoryId) (t : Instant)
    (residence : m.facts.resides p place t)
    (intention : m.facts.intendsThreeMonths p place t) :
    temporaryResidentAt m.facts p place t := by
  exact m.quasiFromGround p place t ⟨residence, Or.inl intention⟩

/-- The model is consistent: these implications do not force a home for a
person who resides briefly without the specified intention. -/
theorem acquisition_model_short_stay_boundary :
    ∃ m : AcquisitionModel, ∃ p place t,
      m.facts.resides p place t ∧
      ¬ residentAt m.facts p place t ∧
      ¬ temporaryResidentAt m.facts p place t := by
  let f : PlaceFacts := ⟨fun _ _ _ => False, fun _ _ _ => False,
    fun _ _ _ => True, fun _ _ _ => False, fun _ _ _ => False,
    fun _ _ _ => False, fun _ _ _ => False, fun _ _ _ => True⟩
  let m : AcquisitionModel := ⟨f,
    by intro p place t h; simp [domicileAcquisitionGround, f] at h,
    by intro p place t h; simp [quasiAcquisitionGround, f] at h⟩
  exact ⟨m, ⟨"person"⟩, ⟨"place"⟩, ⟨0⟩, by simp [residentAt, temporaryResidentAt, m, f]⟩

/-- Canon 102 §3 classifies an acquired home by its territorial scope.
The parish-to-diocese relation is supplied by the ecclesiastical map. -/
structure EcclesiasticalMap where
  parishOf : TerritoryId → TerritoryId → Prop

def hasHomeAt (f : PlaceFacts) (p : PhysicalPersonId)
    (place : TerritoryId) (t : Instant) : Prop :=
  f.domicile p place t ∨ f.quasiDomicile p place t

def parochialHome (f : PlaceFacts) (p : PhysicalPersonId)
    (parish : TerritoryId) (t : Instant) : Prop :=
  hasHomeAt f p parish t

def diocesanHome (map : EcclesiasticalMap) (f : PlaceFacts)
    (p : PhysicalPersonId) (diocese : TerritoryId) (t : Instant) : Prop :=
  hasHomeAt f p diocese t ∨
  ∃ parish, map.parishOf parish diocese ∧ parochialHome f p parish t

def diocesanOnlyHome (map : EcclesiasticalMap) (f : PlaceFacts)
    (p : PhysicalPersonId) (diocese : TerritoryId) (t : Instant) : Prop :=
  diocesanHome map f p diocese t ∧
  ∀ parish, map.parishOf parish diocese → ¬ parochialHome f p parish t

theorem parochial_home_is_diocesan (map : EcclesiasticalMap)
    (f : PlaceFacts) (p : PhysicalPersonId) (parish diocese : TerritoryId)
    (t : Instant) (within : map.parishOf parish diocese)
    (h : parochialHome f p parish t) :
    diocesanHome map f p diocese t :=
  Or.inr ⟨parish, within, h⟩

theorem diocesan_only_excludes_parochial_home (map : EcclesiasticalMap)
    (f : PlaceFacts) (p : PhysicalPersonId) (parish diocese : TerritoryId)
    (t : Instant) (within : map.parishOf parish diocese)
    (h : diocesanOnlyHome map f p diocese t) :
    ¬ parochialHome f p parish t := h.2 parish within

/-- Canon 101 §2 identifies places, not merely an origin Boolean. If both
descriptions apply, this relation records both textual routes without adding
an unsupported precedence rule. -/
def specialOriginPlace (bornToTransients abandoned : Prop)
    (birthPlace foundPlace origin : TerritoryId) : Prop :=
  (bornToTransients ∧ origin = birthPlace) ∨
  (abandoned ∧ origin = foundPlace)

theorem transient_child_origin_is_birthplace
    (birthPlace foundPlace origin : TerritoryId)
    (h : specialOriginPlace True False birthPlace foundPlace origin) :
    origin = birthPlace := by
  rcases h with ⟨_, eq⟩ | ⟨absurd, _⟩
  · exact eq
  · exact False.elim absurd

theorem abandoned_child_origin_is_discovery_place
    (birthPlace foundPlace origin : TerritoryId)
    (h : specialOriginPlace False True birthPlace foundPlace origin) :
    origin = foundPlace := by
  rcases h with ⟨absurd, _⟩ | ⟨_, eq⟩
  · exact False.elim absurd
  · exact eq

theorem overlapping_special_origin_routes (birthPlace foundPlace : TerritoryId) :
    specialOriginPlace True True birthPlace foundPlace birthPlace ∧
    specialOriginPlace True True birthPlace foundPlace foundPlace := by
  exact ⟨Or.inl ⟨trivial, rfl⟩, Or.inr ⟨trivial, rfl⟩⟩

theorem transient_has_no_domicile (f : PlaceFacts) (p : PhysicalPersonId)
    (t : Instant) (h : transientAt f p t) (place : TerritoryId) :
    ¬ residentAt f p place t := (h place).1

theorem residence_alone_not_acquisition :
    ∃ f : PlaceFacts, ∃ p place t,
      f.resides p place t ∧ ¬ domicileAcquisitionGround f p place t := by
  let f : PlaceFacts := ⟨fun _ _ _ => False, fun _ _ _ => False,
    fun _ _ _ => True, fun _ _ _ => False, fun _ _ _ => False,
    fun _ _ _ => False, fun _ _ _ => False, fun _ _ _ => True⟩
  exact ⟨f, ⟨"p"⟩, ⟨"place"⟩, ⟨0⟩, trivial, by simp [domicileAcquisitionGround, f]⟩

/-- Departure requires a separately supplied intent and respects derivative
home exceptions (c.105), so this is a ground, not automatic loss. -/
def personalLossGround (departed intentNotReturn derivativeHome : Prop) : Prop :=
  departed ∧ intentNotReturn ∧ ¬ derivativeHome

theorem departure_alone_not_loss :
    ¬ personalLossGround True False False := by simp [personalLossGround]

/-- Degree uses a validated genealogy; distinct paths need not yield a unique
degree. Affinity additionally requires a supplied valid marriage fact. -/
def validatedDegree (v : ValidatedLine) (kind : CanonLaw.BookI.Kinship.LineKind)
    (degree : Nat) : Prop := v.classification = (kind, degree)

def affinityGround (validMarriage : PhysicalPersonId → PhysicalPersonId → Prop)
    (blood : PhysicalPersonId → PhysicalPersonId → CanonLaw.BookI.Kinship.LineKind → Nat → Prop)
    (p relative : PhysicalPersonId) (kind : CanonLaw.BookI.Kinship.LineKind)
    (degree : Nat) : Prop :=
  CanonLaw.BookI.Kinship.affinity validMarriage blood p relative kind degree

theorem affinity_requires_marriage (M : PhysicalPersonId → PhysicalPersonId → Prop)
    (B : PhysicalPersonId → PhysicalPersonId → CanonLaw.BookI.Kinship.LineKind → Nat → Prop)
    (p q : PhysicalPersonId) (k : CanonLaw.BookI.Kinship.LineKind) (n : Nat)
    (h : affinityGround M B p q k n) :
    ∃ spouse, M p spouse ∨ M spouse p := by
  rcases h with ⟨spouse, marriage, _⟩
  exact ⟨spouse, marriage⟩

end CanonLaw.Stage4.PersonsAndDomicile
