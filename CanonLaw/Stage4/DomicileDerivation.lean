import CanonLaw.Stage4.PersonsAndDomicile

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
cc.103–106. House attachment, family status, civil emancipation and departure
are supplied facts; month and year reckoning remain outside this module. -/
namespace CanonLaw.Stage4.DomicileDerivation

open CanonLaw.Ontology
open CanonLaw.Stage4.PersonsAndDomicile

inductive ReligiousCommunityKind where
  | religiousInstitute | societyOfApostolicLife

structure ReligiousHouseModel where
  acquisition : AcquisitionModel
  memberOf : PhysicalPersonId → InstitutionId → Instant → Prop
  kindOf : InstitutionId → ReligiousCommunityKind → Prop
  attachedTo : PhysicalPersonId → InstitutionId → Instant → Prop
  houseOf : InstitutionId → TerritoryId → Prop
  residingInHouse : PhysicalPersonId → TerritoryId → Instant → Prop
  houseResidenceIsTerritorial : ∀ p house t,
    residingInHouse p house t → acquisition.facts.resides p house t
  domicileFromAttachment : ∀ p community house t,
    (kindOf community .religiousInstitute ∨
      kindOf community .societyOfApostolicLife) →
    memberOf p community t → attachedTo p community t →
    houseOf community house → acquisition.facts.domicile p house t

theorem institute_member_has_house_domicile (m : ReligiousHouseModel)
    (p : PhysicalPersonId) (community : InstitutionId)
    (house : TerritoryId) (t : Instant)
    (kind : m.kindOf community .religiousInstitute)
    (member : m.memberOf p community t)
    (attached : m.attachedTo p community t)
    (located : m.houseOf community house) :
    residentAt m.acquisition.facts p house t := by
  exact m.domicileFromAttachment p community house t
    (Or.inl kind) member attached located

theorem society_member_has_house_domicile (m : ReligiousHouseModel)
    (p : PhysicalPersonId) (community : InstitutionId)
    (house : TerritoryId) (t : Instant)
    (kind : m.kindOf community .societyOfApostolicLife)
    (member : m.memberOf p community t)
    (attached : m.attachedTo p community t)
    (located : m.houseOf community house) :
    residentAt m.acquisition.facts p house t := by
  exact m.domicileFromAttachment p community house t
    (Or.inr kind) member attached located

theorem residence_in_house_with_three_month_ground_gives_quasi_domicile
    (m : ReligiousHouseModel) (p : PhysicalPersonId)
    (community : InstitutionId) (house : TerritoryId) (t : Instant)
    (_kind : m.kindOf community .religiousInstitute ∨
      m.kindOf community .societyOfApostolicLife)
    (_member : m.memberOf p community t)
    (_house : m.houseOf community house)
    (resides : m.residingInHouse p house t)
    (threeMonths : m.acquisition.facts.intendsThreeMonths p house t ∨
      m.acquisition.facts.completedThreeMonths p house t) :
    temporaryResidentAt m.acquisition.facts p house t := by
  exact m.acquisition.quasiFromGround p house t
    ⟨m.houseResidenceIsTerritorial p house t resides, threeMonths⟩

/-- The c.103 domicile effect is derived from an identified member's house
attachment. This legal relation does not require `domicileFromAttachment`
as an input; that field remains a conditional bridge to the older carrier. -/
inductive Canon103Domicile (m : ReligiousHouseModel)
    (p : PhysicalPersonId) (house : TerritoryId) (t : Instant) : Prop where
  | attached (community : InstitutionId) :
      (m.kindOf community .religiousInstitute ∨
        m.kindOf community .societyOfApostolicLife) →
      m.memberOf p community t →
      m.attachedTo p community t →
      m.houseOf community house → Canon103Domicile m p house t

/-- A c.103 quasi-domicile additionally needs the c.102 §2 ground at the
house of residence. Attachment to a different house is not enough. -/
def Canon103QuasiDomicile (m : ReligiousHouseModel)
    (p : PhysicalPersonId) (house : TerritoryId) (t : Instant) : Prop :=
  ∃ community : InstitutionId,
    (m.kindOf community .religiousInstitute ∨
        m.kindOf community .societyOfApostolicLife) ∧
      m.memberOf p community t ∧
      m.houseOf community house ∧
      m.residingInHouse p house t ∧
      (m.acquisition.facts.intendsThreeMonths p house t ∨
        m.acquisition.facts.completedThreeMonths p house t)

theorem attached_religious_member_acquires_canon103_domicile
    (m : ReligiousHouseModel) (p : PhysicalPersonId)
    (community : InstitutionId) (house : TerritoryId) (t : Instant)
    (kind : m.kindOf community .religiousInstitute ∨
      m.kindOf community .societyOfApostolicLife)
    (member : m.memberOf p community t)
    (attached : m.attachedTo p community t)
    (located : m.houseOf community house) :
    Canon103Domicile m p house t :=
  .attached community kind member attached located

theorem resident_member_with_three_month_ground_acquires_canon103_quasi
    (m : ReligiousHouseModel) (p : PhysicalPersonId)
    (community : InstitutionId) (house : TerritoryId) (t : Instant)
    (kind : m.kindOf community .religiousInstitute ∨
      m.kindOf community .societyOfApostolicLife)
    (member : m.memberOf p community t)
    (located : m.houseOf community house)
    (residence : m.residingInHouse p house t)
    (duration : m.acquisition.facts.intendsThreeMonths p house t ∨
      m.acquisition.facts.completedThreeMonths p house t) :
    Canon103QuasiDomicile m p house t :=
  ⟨community, kind, member, located, residence, duration⟩

theorem no_membership_excludes_canon103_quasi
    (m : ReligiousHouseModel) (p : PhysicalPersonId)
    (house : TerritoryId) (t : Instant)
    (noMembership : ∀ community, ¬ m.memberOf p community t) :
    ¬ Canon103QuasiDomicile m p house t := by
  intro home
  rcases home with ⟨community, _, member, _, _, _⟩
  exact noMembership community member

theorem no_membership_excludes_canon103_domicile
    (m : ReligiousHouseModel) (p : PhysicalPersonId)
    (house : TerritoryId) (t : Instant)
    (noMembership : ∀ community, ¬ m.memberOf p community t) :
    ¬ Canon103Domicile m p house t := by
  intro home
  cases home with
  | attached community _ member _ _ =>
    exact noMembership community member

theorem canon103_quasi_domicile_agrees_with_canon102_ground
    (m : ReligiousHouseModel) (p : PhysicalPersonId)
    (house : TerritoryId) (t : Instant)
    (home : Canon103QuasiDomicile m p house t) :
    quasiAcquisitionGround m.acquisition.facts p house t ∧
      temporaryResidentAt m.acquisition.facts p house t := by
  rcases home with ⟨community, _, _, _, residence, duration⟩
  have ground : quasiAcquisitionGround m.acquisition.facts p house t :=
    ⟨m.houseResidenceIsTerritorial p house t residence, duration⟩
  exact ⟨ground, m.acquisition.quasiFromGround p house t ground⟩

/-- C.104 states a duty of spouses to share a home, with two grounds for
separate homes. The permission does not assert that either spouse has
actually acquired a different domicile. -/
structure SpousesHomeCase where
  facts : PlaceFacts
  spouseOne : PhysicalPersonId
  spouseTwo : PhysicalPersonId
  distinct : spouseOne ≠ spouseTwo
  validMarriage : PhysicalPersonId → PhysicalPersonId → Prop
  married : validMarriage spouseOne spouseTwo
  instant : Instant
  legitimateSeparation : Prop
  otherJustCause : Prop

def Canon104CommonHomeDuty (c : SpousesHomeCase) : Prop :=
  ¬ c.legitimateSeparation ∧ ¬ c.otherJustCause

def Canon104MayHaveSeparateHomes (c : SpousesHomeCase) : Prop :=
  c.legitimateSeparation ∨ c.otherJustCause

def ActuallyCommonHome (c : SpousesHomeCase) : Prop :=
  ∃ place, hasHomeAt c.facts c.spouseOne place c.instant ∧
    hasHomeAt c.facts c.spouseTwo place c.instant

inductive DutyToShareHomeByCanon104 (c : SpousesHomeCase) : Prop where
  | ordinary : ¬ c.legitimateSeparation → ¬ c.otherJustCause →
      DutyToShareHomeByCanon104 c

inductive MayKeepOwnHomeByCanon104 (c : SpousesHomeCase)
    (p : PhysicalPersonId) : Prop where
  | separated : c.legitimateSeparation →
      (p = c.spouseOne ∨ p = c.spouseTwo) → MayKeepOwnHomeByCanon104 c p
  | justCause : c.otherJustCause →
      (p = c.spouseOne ∨ p = c.spouseTwo) → MayKeepOwnHomeByCanon104 c p

def UnmetCommonHomeDuty (c : SpousesHomeCase) : Prop :=
  DutyToShareHomeByCanon104 c ∧ ¬ ActuallyCommonHome c

theorem both_spouses_may_keep_own_home_after_separation
    (c : SpousesHomeCase) (separation : c.legitimateSeparation) :
    MayKeepOwnHomeByCanon104 c c.spouseOne ∧
      MayKeepOwnHomeByCanon104 c c.spouseTwo :=
  ⟨.separated separation (Or.inl rfl),
    .separated separation (Or.inr rfl)⟩

theorem ordinary_common_home_duty_can_be_unmet
    (c : SpousesHomeCase)
    (noSeparation : ¬ c.legitimateSeparation)
    (noOtherCause : ¬ c.otherJustCause)
    (noCommonHome : ¬ ActuallyCommonHome c) :
    UnmetCommonHomeDuty c :=
  ⟨.ordinary noSeparation noOtherCause, noCommonHome⟩

theorem exceptional_separation_excludes_ordinary_duty
    (c : SpousesHomeCase) (separation : c.legitimateSeparation) :
    ¬ DutyToShareHomeByCanon104 c := by
  intro duty
  cases duty with
  | ordinary noSeparation _ => exact noSeparation separation

theorem separation_relaxes_common_home_duty (c : SpousesHomeCase)
    (separated : c.legitimateSeparation) :
    Canon104MayHaveSeparateHomes c ∧ ¬ Canon104CommonHomeDuty c := by
  exact ⟨Or.inl separated, fun duty => duty.1 separated⟩

theorem just_cause_relaxes_common_home_duty (c : SpousesHomeCase)
    (cause : c.otherJustCause) :
    Canon104MayHaveSeparateHomes c ∧ ¬ Canon104CommonHomeDuty c := by
  exact ⟨Or.inr cause, fun duty => duty.2 cause⟩

theorem common_home_duty_does_not_create_a_factual_home
    (p q : PhysicalPersonId) (different : p ≠ q) (t : Instant) :
    ∃ c : SpousesHomeCase,
      Canon104CommonHomeDuty c ∧ ¬ ActuallyCommonHome c := by
  let facts : PlaceFacts := ⟨fun _ _ _ => False, fun _ _ _ => False,
    fun _ _ _ => False, fun _ _ _ => False, fun _ _ _ => False,
    fun _ _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩
  let c : SpousesHomeCase := ⟨facts, p, q, different,
    fun a b => a = p ∧ b = q, ⟨rfl, rfl⟩, t, False, False⟩
  refine ⟨c, by simp [Canon104CommonHomeDuty, c], ?_⟩
  intro actual
  rcases actual with ⟨place, home, _⟩
  cases home with
  | inl h => exact h
  | inr h => exact h

/-- C.107 relates a person's identified home or actual place of residence
to offices in a supplied ecclesiastical territory map. No officeholder or
personnel appointment is inferred from the office identity. -/
structure PastoralTerritoryModel where
  facts : PlaceFacts
  map : EcclesiasticalMap
  pastorOf : TerritoryId → OfficeId
  ordinaryOf : TerritoryId → OfficeId
  currentlyResidesInParish : PhysicalPersonId → TerritoryId → Instant → Prop
  currentResidenceCoherent : ∀ p parish t,
    currentlyResidesInParish p parish t → facts.resides p parish t

inductive ProperPastorByCanon107 (m : PastoralTerritoryModel)
    (p : PhysicalPersonId) (t : Instant) : OfficeId → Prop where
  | parochialHome (parish : TerritoryId) :
      parochialHome m.facts p parish t →
      ProperPastorByCanon107 m p t (m.pastorOf parish)
  | transientResidence (parish : TerritoryId) :
      transientAt m.facts p t →
      m.currentlyResidesInParish p parish t →
      ProperPastorByCanon107 m p t (m.pastorOf parish)
  | diocesanOnlyResidence (diocese parish : TerritoryId) :
      diocesanOnlyHome m.map m.facts p diocese t →
      m.map.parishOf parish diocese →
      m.currentlyResidesInParish p parish t →
      ProperPastorByCanon107 m p t (m.pastorOf parish)

inductive ProperOrdinaryByCanon107 (m : PastoralTerritoryModel)
    (p : PhysicalPersonId) (t : Instant) : OfficeId → Prop where
  | diocesanHome (diocese : TerritoryId) :
      diocesanHome m.map m.facts p diocese t →
      ProperOrdinaryByCanon107 m p t (m.ordinaryOf diocese)
  | transientResidence (diocese parish : TerritoryId) :
      transientAt m.facts p t →
      m.map.parishOf parish diocese →
      m.currentlyResidesInParish p parish t →
      ProperOrdinaryByCanon107 m p t (m.ordinaryOf diocese)

theorem parochial_home_yields_pastor_and_ordinary
    (m : PastoralTerritoryModel) (p : PhysicalPersonId)
    (parish diocese : TerritoryId) (t : Instant)
    (within : m.map.parishOf parish diocese)
    (home : parochialHome m.facts p parish t) :
    ProperPastorByCanon107 m p t (m.pastorOf parish) ∧
      ProperOrdinaryByCanon107 m p t (m.ordinaryOf diocese) :=
  ⟨.parochialHome parish home,
    .diocesanHome diocese (parochial_home_is_diocesan m.map m.facts p
      parish diocese t within home)⟩

theorem transient_current_residence_yields_local_pastor_and_ordinary
    (m : PastoralTerritoryModel) (p : PhysicalPersonId)
    (parish diocese : TerritoryId) (t : Instant)
    (transient : transientAt m.facts p t)
    (within : m.map.parishOf parish diocese)
    (present : m.currentlyResidesInParish p parish t) :
    ProperPastorByCanon107 m p t (m.pastorOf parish) ∧
      ProperOrdinaryByCanon107 m p t (m.ordinaryOf diocese) :=
  ⟨.transientResidence parish transient present,
    .transientResidence diocese parish transient within present⟩

theorem diocesan_only_home_uses_actual_parish_for_pastor
    (m : PastoralTerritoryModel) (p : PhysicalPersonId)
    (parish diocese : TerritoryId) (t : Instant)
    (onlyDiocesan : diocesanOnlyHome m.map m.facts p diocese t)
    (within : m.map.parishOf parish diocese)
    (present : m.currentlyResidesInParish p parish t) :
    ProperPastorByCanon107 m p t (m.pastorOf parish) ∧
      ¬ parochialHome m.facts p parish t :=
  ⟨.diocesanOnlyResidence diocese parish onlyDiocesan within present,
    diocesan_only_excludes_parochial_home m.map m.facts p parish
      diocese t within onlyDiocesan⟩

/-- C.106 applies to each kind of home separately. The later state is a
supplied place model after a coherent departure event. The c.105 exception
is explicit, since its derivative-home rules are not yet fully formalized. -/
inductive HomeKind where | domicile | quasiDomicile

def HomeKind.held (kind : HomeKind) (f : PlaceFacts)
    (p : PhysicalPersonId) (place : TerritoryId) (t : Instant) : Prop :=
  match kind with
  | .domicile => f.domicile p place t
  | .quasiDomicile => f.quasiDomicile p place t

/-- C.105 distinguishes a minor's inherited home from a home independently
acquired under c.102. Another legitimate cause of care is a separate route
and does not follow from minority or from a mere age observation. -/
structure CustodialHomeModel where
  age : CanonLaw.Stage4.Pilot97.Case
  homes : PlaceFacts
  underPower : PhysicalPersonId → PhysicalPersonId → Instant → Prop
  legitimateCareOtherThanMinority :
    PhysicalPersonId → PhysicalPersonId → Instant → Prop
  emancipatedUnderCivilLaw : PhysicalPersonId → Instant → Prop

inductive InheritedHomeByCanon105 (m : CustodialHomeModel)
    (p : PhysicalPersonId) (kind : HomeKind) (place : TerritoryId) : Prop where
  | minor (authority : PhysicalPersonId) :
      CanonLaw.Stage4.Pilot97.minorAge m.age p →
      m.underPower p authority m.age.instant →
      kind.held m.homes authority place m.age.instant →
      InheritedHomeByCanon105 m p kind place
  | otherCare (guardian : PhysicalPersonId) :
      m.legitimateCareOtherThanMinority p guardian m.age.instant →
      kind.held m.homes guardian place m.age.instant →
      InheritedHomeByCanon105 m p kind place

def Canon105OwnQuasiDomicileGround (m : CustodialHomeModel)
    (p : PhysicalPersonId) (place : TerritoryId) : Prop :=
  CanonLaw.Stage4.Pilot97.minorAge m.age p ∧
  ¬ CanonLaw.Stage4.Pilot97.infantByAge m.age p ∧
  quasiAcquisitionGround m.homes p place m.age.instant

def Canon105OwnDomicileGround (m : CustodialHomeModel)
    (p : PhysicalPersonId) (place : TerritoryId) : Prop :=
  CanonLaw.Stage4.Pilot97.minorAge m.age p ∧
  m.emancipatedUnderCivilLaw p m.age.instant ∧
  domicileAcquisitionGround m.homes p place m.age.instant

inductive IndependentHomeByCanon105 (m : CustodialHomeModel)
    (p : PhysicalPersonId) (place : TerritoryId) : HomeKind → Prop where
  | quasi : Canon105OwnQuasiDomicileGround m p place →
      IndependentHomeByCanon105 m p place .quasiDomicile
  | domicile : Canon105OwnDomicileGround m p place →
      IndependentHomeByCanon105 m p place .domicile

theorem minor_inherits_domicile_of_authority (m : CustodialHomeModel)
    (p authority : PhysicalPersonId) (place : TerritoryId)
    (minor : CanonLaw.Stage4.Pilot97.minorAge m.age p)
    (power : m.underPower p authority m.age.instant)
    (home : m.homes.domicile authority place m.age.instant) :
    InheritedHomeByCanon105 m p .domicile place :=
  .minor authority minor power home

theorem minor_inherits_quasi_domicile_of_authority
    (m : CustodialHomeModel) (p authority : PhysicalPersonId)
    (place : TerritoryId)
    (minor : CanonLaw.Stage4.Pilot97.minorAge m.age p)
    (power : m.underPower p authority m.age.instant)
    (home : m.homes.quasiDomicile authority place m.age.instant) :
    InheritedHomeByCanon105 m p .quasiDomicile place :=
  .minor authority minor power home

theorem legitimate_other_care_inherits_both_home_kinds
    (m : CustodialHomeModel) (p guardian : PhysicalPersonId)
    (place : TerritoryId)
    (care : m.legitimateCareOtherThanMinority p guardian m.age.instant)
    (domicile : m.homes.domicile guardian place m.age.instant)
    (quasi : m.homes.quasiDomicile guardian place m.age.instant) :
    InheritedHomeByCanon105 m p .domicile place ∧
      InheritedHomeByCanon105 m p .quasiDomicile place :=
  ⟨.otherCare guardian care domicile, .otherCare guardian care quasi⟩

theorem noninfant_minor_with_canon102_ground_can_have_own_quasi
    (m : CustodialHomeModel) (p : PhysicalPersonId)
    (place : TerritoryId)
    (minor : CanonLaw.Stage4.Pilot97.minorAge m.age p)
    (notInfant : ¬ CanonLaw.Stage4.Pilot97.infantByAge m.age p)
    (ground : quasiAcquisitionGround m.homes p place m.age.instant) :
    Canon105OwnQuasiDomicileGround m p place :=
  ⟨minor, notInfant, ground⟩

theorem noninfant_minor_acquires_independent_quasi_route
    (m : CustodialHomeModel) (p : PhysicalPersonId)
    (place : TerritoryId)
    (ground : Canon105OwnQuasiDomicileGround m p place) :
    IndependentHomeByCanon105 m p place .quasiDomicile :=
  .quasi ground

theorem infant_cannot_use_canon105_own_quasi_route
    (m : CustodialHomeModel) (p : PhysicalPersonId)
    (place : TerritoryId)
    (infant : CanonLaw.Stage4.Pilot97.infantByAge m.age p) :
    ¬ Canon105OwnQuasiDomicileGround m p place := by
  intro ground
  exact ground.2.1 infant

theorem emancipated_minor_with_canon102_ground_can_have_own_home
    (m : CustodialHomeModel) (p : PhysicalPersonId)
    (place : TerritoryId)
    (minor : CanonLaw.Stage4.Pilot97.minorAge m.age p)
    (emancipated : m.emancipatedUnderCivilLaw p m.age.instant)
    (ground : domicileAcquisitionGround m.homes p place m.age.instant) :
    Canon105OwnDomicileGround m p place :=
  ⟨minor, emancipated, ground⟩

theorem unemancipated_minor_has_no_independent_canon105_domicile_route
    (m : CustodialHomeModel) (p : PhysicalPersonId)
    (place : TerritoryId)
    (notEmancipated : ¬ m.emancipatedUnderCivilLaw p m.age.instant) :
    ¬ IndependentHomeByCanon105 m p place .domicile := by
  intro route
  cases route with
  | domicile ground => exact notEmancipated ground.2.1

structure DepartureModel where
  facts : CoherentFacts
  before : PlaceFacts
  after : PlaceFacts
  custodial : CustodialHomeModel
  person : PhysicalPersonId
  place : TerritoryId
  departure : Event
  occurred : eventCoherent facts departure
  fromPlace : EventId → PhysicalPersonId → TerritoryId → Prop
  actualDeparture : fromPlace departure.id person place
  later : Instant
  timeOrdered : departure.occurredAt.tick < later.tick
  custodialAtDeparture : custodial.age.instant = departure.occurredAt
  custodialHomesBefore : custodial.homes = before
  intendsNotToReturn : PhysicalPersonId → TerritoryId → EventId → Prop
  derivativeHomePreservedBy105 : HomeKind → PhysicalPersonId → TerritoryId → Prop
  derivativeHomeCoherent : ∀ kind,
    derivativeHomePreservedBy105 kind person place ↔
      InheritedHomeByCanon105 custodial person kind place
  lossLaw : ∀ kind,
    kind.held before person place departure.occurredAt →
    intendsNotToReturn person place departure.id →
    ¬ derivativeHomePreservedBy105 kind person place →
    ¬ kind.held after person place later

def Canon106LossGround (c : DepartureModel) (kind : HomeKind) : Prop :=
  kind.held c.before c.person c.place c.departure.occurredAt ∧
  c.intendsNotToReturn c.person c.place c.departure.id ∧
  ¬ c.derivativeHomePreservedBy105 kind c.person c.place

/-- The witness-specific legal loss route follows from the predeparture
home, the identified departure and nonreturn intent, and absence of the
c.105 derivative-home exception. `lossLaw` is a separate compatibility
bridge to the earlier later-state carrier. -/
inductive HomeLostByCanon106 (c : DepartureModel) : HomeKind → Prop where
  | fromDeparture (kind : HomeKind) :
      Canon106LossGround c kind → HomeLostByCanon106 c kind

theorem canon106_ground_produces_legal_loss (c : DepartureModel)
    (kind : HomeKind) (ground : Canon106LossGround c kind) :
    HomeLostByCanon106 c kind :=
  .fromDeparture kind ground

theorem canon106_legal_loss_matches_later_state (c : DepartureModel)
    (kind : HomeKind) (lost : HomeLostByCanon106 c kind) :
    ¬ kind.held c.after c.person c.place c.later := by
  cases lost with
  | fromDeparture ground =>
    exact c.lossLaw kind ground.1 ground.2.1 ground.2.2

theorem nonreturn_intent_is_necessary_for_canon106_loss
    (c : DepartureModel) (kind : HomeKind)
    (noIntent : ¬ c.intendsNotToReturn c.person c.place c.departure.id) :
    ¬ HomeLostByCanon106 c kind := by
  intro lost
  cases lost with
  | fromDeparture ground => exact noIntent ground.2.1

theorem departure_with_nonreturn_intent_loses_domicile
    (c : DepartureModel) (home : c.before.domicile c.person c.place
      c.departure.occurredAt)
    (intent : c.intendsNotToReturn c.person c.place c.departure.id)
    (noDerivative : ¬ c.derivativeHomePreservedBy105 .domicile
      c.person c.place) :
    ¬ c.after.domicile c.person c.place c.later :=
  c.lossLaw .domicile home intent noDerivative

theorem departure_with_nonreturn_intent_loses_quasi_domicile
    (c : DepartureModel) (home : c.before.quasiDomicile c.person c.place
      c.departure.occurredAt)
    (intent : c.intendsNotToReturn c.person c.place c.departure.id)
    (noDerivative : ¬ c.derivativeHomePreservedBy105 .quasiDomicile
      c.person c.place) :
    ¬ c.after.quasiDomicile c.person c.place c.later :=
  c.lossLaw .quasiDomicile home intent noDerivative

theorem departure_alone_does_not_meet_canon106_ground
    (c : DepartureModel) (kind : HomeKind)
    (noIntent : ¬ c.intendsNotToReturn c.person c.place c.departure.id) :
    ¬ Canon106LossGround c kind := by
  intro ground
  exact noIntent ground.2.1

theorem derivative_home_blocks_canon106_ground
    (c : DepartureModel) (kind : HomeKind)
    (derivative : c.derivativeHomePreservedBy105 kind c.person c.place) :
    ¬ Canon106LossGround c kind := by
  intro ground
  exact ground.2.2 derivative

theorem canon105_inheritance_prevents_canon106_loss
    (c : DepartureModel) (kind : HomeKind)
    (inherited : InheritedHomeByCanon105 c.custodial c.person kind c.place) :
    ¬ HomeLostByCanon106 c kind := by
  intro lost
  cases lost with
  | fromDeparture ground =>
    exact ground.2.2 ((c.derivativeHomeCoherent kind).2 inherited)

end CanonLaw.Stage4.DomicileDerivation
