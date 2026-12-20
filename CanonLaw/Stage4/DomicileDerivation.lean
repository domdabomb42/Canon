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
  religiousHouse : InstitutionId → Prop
  attachedTo : PhysicalPersonId → InstitutionId → Instant → Prop
  houseOf : InstitutionId → InstitutionId → Prop
  houseLocatedAt : InstitutionId → TerritoryId → Instant → Prop
  residingInHouse : PhysicalPersonId → InstitutionId → Instant → Prop
  houseWithinEcclesiasticalTerritory : InstitutionId → TerritoryId → Instant → Prop
  houseIntendsThreeMonthsUnlessCalled : PhysicalPersonId → InstitutionId → Instant → Prop
  houseCompletedThreeMonths : PhysicalPersonId → InstitutionId → Instant → Prop
  houseResidenceIsTerritorial : ∀ p house place t,
    houseLocatedAt house place t → residingInHouse p house t →
    acquisition.facts.resides p place t
  houseDurationIsTerritorial : ∀ p house place t,
    houseLocatedAt house place t →
    (houseIntendsThreeMonthsUnlessCalled p house t ∨ houseCompletedThreeMonths p house t) →
    (acquisition.facts.intendsThreeMonths p place t ∨
      acquisition.facts.completedThreeMonths p place t)
  domicileFromAttachment : ∀ p community house place t,
    (kindOf community .religiousInstitute ∨
      kindOf community .societyOfApostolicLife) →
    memberOf p community t → attachedTo p house t →
    houseOf community house → houseLocatedAt house place t →
    acquisition.facts.domicile p place t

theorem institute_member_has_house_domicile (m : ReligiousHouseModel)
    (p : PhysicalPersonId) (community house : InstitutionId)
    (place : TerritoryId) (t : Instant)
    (kind : m.kindOf community .religiousInstitute)
    (member : m.memberOf p community t)
    (attached : m.attachedTo p house t)
    (belongs : m.houseOf community house)
    (located : m.houseLocatedAt house place t) :
    residentAt m.acquisition.facts p place t := by
  exact m.domicileFromAttachment p community house place t
    (Or.inl kind) member attached belongs located

theorem society_member_has_house_domicile (m : ReligiousHouseModel)
    (p : PhysicalPersonId) (community house : InstitutionId)
    (place : TerritoryId) (t : Instant)
    (kind : m.kindOf community .societyOfApostolicLife)
    (member : m.memberOf p community t)
    (attached : m.attachedTo p house t)
    (belongs : m.houseOf community house)
    (located : m.houseLocatedAt house place t) :
    residentAt m.acquisition.facts p place t := by
  exact m.domicileFromAttachment p community house place t
    (Or.inr kind) member attached belongs located

/-- Domicile derives from attachment to the specified house, not membership
alone or assignment to some other house of the same community. -/
inductive Canon103Domicile (m : ReligiousHouseModel)
    (p : PhysicalPersonId) (place : TerritoryId) (t : Instant) : Prop where
  | attached (community house : InstitutionId) :
      (m.kindOf community .religiousInstitute ∨
        m.kindOf community .societyOfApostolicLife) →
      m.memberOf p community t →
      m.attachedTo p house t →
      m.houseOf community house →
      m.houseLocatedAt house place t →
      Canon103Domicile m p place t

/-- Quasi-domicile needs the c.102 §2 ground at the actual house of
residence, independently of whether the person is attached to that house. -/
def Canon103QuasiDomicile (m : ReligiousHouseModel)
    (p : PhysicalPersonId) (place : TerritoryId) (t : Instant) : Prop :=
  ∃ community house : InstitutionId,
    (m.kindOf community .religiousInstitute ∨
        m.kindOf community .societyOfApostolicLife) ∧
      m.memberOf p community t ∧
      m.religiousHouse house ∧
      m.houseLocatedAt house place t ∧
      m.houseWithinEcclesiasticalTerritory house place t ∧
      m.residingInHouse p house t ∧
      (m.houseIntendsThreeMonthsUnlessCalled p house t ∨
        m.houseCompletedThreeMonths p house t)

theorem attached_religious_member_acquires_canon103_domicile
    (m : ReligiousHouseModel) (p : PhysicalPersonId)
    (community house : InstitutionId) (place : TerritoryId) (t : Instant)
    (kind : m.kindOf community .religiousInstitute ∨
      m.kindOf community .societyOfApostolicLife)
    (member : m.memberOf p community t)
    (attached : m.attachedTo p house t)
    (belongs : m.houseOf community house)
    (located : m.houseLocatedAt house place t) :
    Canon103Domicile m p place t :=
  .attached community house kind member attached belongs located

theorem resident_member_with_three_month_ground_acquires_canon103_quasi
    (m : ReligiousHouseModel) (p : PhysicalPersonId)
    (community house : InstitutionId) (place : TerritoryId) (t : Instant)
    (kind : m.kindOf community .religiousInstitute ∨
      m.kindOf community .societyOfApostolicLife)
    (member : m.memberOf p community t)
    (isHouse : m.religiousHouse house)
    (located : m.houseLocatedAt house place t)
    (scope : m.houseWithinEcclesiasticalTerritory house place t)
    (residence : m.residingInHouse p house t)
    (duration : m.houseIntendsThreeMonthsUnlessCalled p house t ∨
      m.houseCompletedThreeMonths p house t) :
    Canon103QuasiDomicile m p place t :=
  ⟨community, house, kind, member, isHouse, located, scope, residence, duration⟩

theorem no_membership_excludes_canon103_quasi
    (m : ReligiousHouseModel) (p : PhysicalPersonId)
    (place : TerritoryId) (t : Instant)
    (noMembership : ∀ community, ¬ m.memberOf p community t) :
    ¬ Canon103QuasiDomicile m p place t := by
  intro home
  rcases home with ⟨community, _, _, member, _, _, _, _, _⟩
  exact noMembership community member

theorem no_membership_excludes_canon103_domicile
    (m : ReligiousHouseModel) (p : PhysicalPersonId)
    (place : TerritoryId) (t : Instant)
    (noMembership : ∀ community, ¬ m.memberOf p community t) :
    ¬ Canon103Domicile m p place t := by
  intro home
  cases home with
  | attached community _ _ member _ _ _ =>
    exact noMembership community member

theorem canon103_quasi_domicile_agrees_with_canon102_ground
    (m : ReligiousHouseModel) (p : PhysicalPersonId)
    (place : TerritoryId) (t : Instant)
    (home : Canon103QuasiDomicile m p place t) :
    quasiAcquisitionGround m.acquisition.facts p place t ∧
      temporaryResidentAt m.acquisition.facts p place t := by
  rcases home with ⟨_, house, _, _, _, located, _, residence, duration⟩
  have ground : quasiAcquisitionGround m.acquisition.facts p place t :=
    ⟨m.houseResidenceIsTerritorial p house place t located residence,
      m.houseDurationIsTerritorial p house place t located duration⟩
  exact ⟨ground, m.acquisition.quasiFromGround p place t ground⟩

theorem residence_in_house_with_three_month_ground_gives_quasi_domicile
    (m : ReligiousHouseModel) (p : PhysicalPersonId)
    (place : TerritoryId) (t : Instant)
    (home : Canon103QuasiDomicile m p place t) :
    temporaryResidentAt m.acquisition.facts p place t :=
  (canon103_quasi_domicile_agrees_with_canon102_ground m p place t home).2

/-- C.104 states a duty of spouses to share a home, with two grounds for
separate homes. The permission does not assert that either spouse has
actually acquired a different domicile. -/
structure SpousesHomeCase where
  facts : PlaceFacts
  spouseOne : PhysicalPersonId
  spouseTwo : PhysicalPersonId
  distinct : spouseOne ≠ spouseTwo
  instant : Instant
  recognizedMarriageAt : PhysicalPersonId → PhysicalPersonId → Instant → Prop
  married : recognizedMarriageAt spouseOne spouseTwo instant
  legitimateSeparation : Prop
  otherJustCause : Prop

def Canon104CommonHomeDuty (c : SpousesHomeCase) : Prop :=
  ¬ c.legitimateSeparation ∧ ¬ c.otherJustCause

def Canon104MayHaveSeparateHomes (c : SpousesHomeCase) : Prop :=
  c.legitimateSeparation ∨ c.otherJustCause

/-- Geographically common home of either kind. Whether mixed kinds meet
the exact normative requirement is parameterized in OriginAndSpousalHomeReadings. -/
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
    t, fun a b time => a = p ∧ b = q ∧ time = t, ⟨rfl, rfl, rfl⟩, False, False⟩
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
  canonicallyPastorOfficeForParish : OfficeId → TerritoryId → Instant → Prop
  canonicallyOrdinaryOfficeForDiocese : OfficeId → TerritoryId → Instant → Prop
  currentlyResidesInDiocese : PhysicalPersonId → TerritoryId → Instant → Prop
  dioceseResidenceCoherent : ∀ p diocese t,
    currentlyResidesInDiocese p diocese t → facts.resides p diocese t
  currentlyResidesInParish : PhysicalPersonId → TerritoryId → Instant → Prop
  currentResidenceCoherent : ∀ p parish t,
    currentlyResidesInParish p parish t → facts.resides p parish t

def NoParochialHomeAnywhere (m : PastoralTerritoryModel)
    (p : PhysicalPersonId) (t : Instant) : Prop :=
  ∀ parish, m.canonicallyPastorOfficeForParish (m.pastorOf parish) parish t →
    ¬ parochialHome m.facts p parish t

inductive ProperPastorByCanon107 (m : PastoralTerritoryModel)
    (p : PhysicalPersonId) (t : Instant) : OfficeId → Prop where
  | parochialHome (parish : TerritoryId) :
      parochialHome m.facts p parish t →
      m.canonicallyPastorOfficeForParish (m.pastorOf parish) parish t →
      ProperPastorByCanon107 m p t (m.pastorOf parish)
  | transientResidence (parish : TerritoryId) :
      transientAt m.facts p t →
      m.currentlyResidesInParish p parish t →
      m.canonicallyPastorOfficeForParish (m.pastorOf parish) parish t →
      ProperPastorByCanon107 m p t (m.pastorOf parish)
  | diocesanOnlyResidence (diocese parish : TerritoryId) :
      diocesanOnlyHome m.map m.facts p diocese t →
      m.canonicallyOrdinaryOfficeForDiocese (m.ordinaryOf diocese) diocese t →
      NoParochialHomeAnywhere m p t →
      m.currentlyResidesInParish p parish t →
      m.canonicallyPastorOfficeForParish (m.pastorOf parish) parish t →
      ProperPastorByCanon107 m p t (m.pastorOf parish)

inductive ProperOrdinaryByCanon107 (m : PastoralTerritoryModel)
    (p : PhysicalPersonId) (t : Instant) : OfficeId → Prop where
  | diocesanHome (diocese : TerritoryId) :
      diocesanHome m.map m.facts p diocese t →
      m.canonicallyOrdinaryOfficeForDiocese (m.ordinaryOf diocese) diocese t →
      ProperOrdinaryByCanon107 m p t (m.ordinaryOf diocese)
  | transientResidence (diocese parish : TerritoryId) :
      transientAt m.facts p t →
      m.map.parishOf parish diocese →
      m.currentlyResidesInParish p parish t →
      m.canonicallyOrdinaryOfficeForDiocese (m.ordinaryOf diocese) diocese t →
      ProperOrdinaryByCanon107 m p t (m.ordinaryOf diocese)
  | transientDiocesanResidence (diocese : TerritoryId) :
      transientAt m.facts p t →
      m.currentlyResidesInDiocese p diocese t →
      m.canonicallyOrdinaryOfficeForDiocese (m.ordinaryOf diocese) diocese t →
      ProperOrdinaryByCanon107 m p t (m.ordinaryOf diocese)

theorem transient_diocesan_residence_yields_local_ordinary
    (m : PastoralTerritoryModel) (p : PhysicalPersonId)
    (diocese : TerritoryId) (t : Instant)
    (transient : transientAt m.facts p t)
    (residence : m.currentlyResidesInDiocese p diocese t)
    (ordinary : m.canonicallyOrdinaryOfficeForDiocese (m.ordinaryOf diocese) diocese t) :
    ProperOrdinaryByCanon107 m p t (m.ordinaryOf diocese) :=
  .transientDiocesanResidence diocese transient residence ordinary

theorem parochial_home_yields_pastor_and_ordinary
    (m : PastoralTerritoryModel) (p : PhysicalPersonId)
    (parish diocese : TerritoryId) (t : Instant)
    (within : m.map.parishOf parish diocese)
    (home : parochialHome m.facts p parish t)
    (pastor : m.canonicallyPastorOfficeForParish (m.pastorOf parish) parish t)
    (ordinary : m.canonicallyOrdinaryOfficeForDiocese (m.ordinaryOf diocese) diocese t) :
    ProperPastorByCanon107 m p t (m.pastorOf parish) ∧
      ProperOrdinaryByCanon107 m p t (m.ordinaryOf diocese) :=
  ⟨.parochialHome parish home pastor,
    .diocesanHome diocese (parochial_home_is_diocesan m.map m.facts p
      parish diocese t within home) ordinary⟩

theorem transient_current_residence_yields_local_pastor_and_ordinary
    (m : PastoralTerritoryModel) (p : PhysicalPersonId)
    (parish diocese : TerritoryId) (t : Instant)
    (transient : transientAt m.facts p t)
    (within : m.map.parishOf parish diocese)
    (present : m.currentlyResidesInParish p parish t)
    (pastor : m.canonicallyPastorOfficeForParish (m.pastorOf parish) parish t)
    (ordinary : m.canonicallyOrdinaryOfficeForDiocese (m.ordinaryOf diocese) diocese t) :
    ProperPastorByCanon107 m p t (m.pastorOf parish) ∧
      ProperOrdinaryByCanon107 m p t (m.ordinaryOf diocese) :=
  ⟨.transientResidence parish transient present pastor,
    .transientResidence diocese parish transient within present ordinary⟩

theorem diocesan_only_home_uses_actual_parish_for_pastor
    (m : PastoralTerritoryModel) (p : PhysicalPersonId)
    (parish diocese : TerritoryId) (t : Instant)
    (onlyDiocesan : diocesanOnlyHome m.map m.facts p diocese t)
    (ordinary : m.canonicallyOrdinaryOfficeForDiocese (m.ordinaryOf diocese) diocese t)
    (noParishHome : NoParochialHomeAnywhere m p t)
    (present : m.currentlyResidesInParish p parish t)
    (pastor : m.canonicallyPastorOfficeForParish (m.pastorOf parish) parish t) :
    ProperPastorByCanon107 m p t (m.pastorOf parish) ∧
      ¬ parochialHome m.facts p parish t :=
  ⟨.diocesanOnlyResidence diocese parish onlyDiocesan ordinary noParishHome present pastor,
    noParishHome parish pastor⟩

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
  lawfulUnderPower : PhysicalPersonId → PhysicalPersonId → Instant → Prop
  recognizedEcclesiasticalTerritory : TerritoryId → Instant → Prop
  legitimateCareOtherThanMinority :
    PhysicalPersonId → PhysicalPersonId → Instant → Prop
  emancipatedUnderCivilLaw : PhysicalPersonId → Instant → Prop

inductive InheritedHomeByCanon105 (m : CustodialHomeModel)
    (p : PhysicalPersonId) (kind : HomeKind) (place : TerritoryId) : Prop where
  | minor (authority : PhysicalPersonId) :
      CanonLaw.Stage4.Pilot97.minorAge m.age p →
      authority ≠ p →
      m.lawfulUnderPower p authority m.age.instant →
      kind.held m.homes authority place m.age.instant →
      InheritedHomeByCanon105 m p kind place
  | otherCare (guardian : PhysicalPersonId) :
      guardian ≠ p →
      m.legitimateCareOtherThanMinority p guardian m.age.instant →
      kind.held m.homes guardian place m.age.instant →
      InheritedHomeByCanon105 m p kind place

def Canon105OwnQuasiDomicileGround (m : CustodialHomeModel)
    (p : PhysicalPersonId) (place : TerritoryId) : Prop :=
  CanonLaw.Stage4.Pilot97.minorAge m.age p ∧
  ¬ CanonLaw.Stage4.Pilot97.infantByAge m.age p ∧
  m.recognizedEcclesiasticalTerritory place m.age.instant ∧
  quasiAcquisitionGround m.homes p place m.age.instant

def Canon105OwnDomicileGround (m : CustodialHomeModel)
    (p : PhysicalPersonId) (place : TerritoryId) : Prop :=
  CanonLaw.Stage4.Pilot97.minorAge m.age p ∧
  m.emancipatedUnderCivilLaw p m.age.instant ∧
  m.recognizedEcclesiasticalTerritory place m.age.instant ∧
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
    (other : authority ≠ p)
    (power : m.lawfulUnderPower p authority m.age.instant)
    (home : m.homes.domicile authority place m.age.instant) :
    InheritedHomeByCanon105 m p .domicile place :=
  .minor authority minor other power home

theorem minor_inherits_quasi_domicile_of_authority
    (m : CustodialHomeModel) (p authority : PhysicalPersonId)
    (place : TerritoryId)
    (minor : CanonLaw.Stage4.Pilot97.minorAge m.age p)
    (other : authority ≠ p)
    (power : m.lawfulUnderPower p authority m.age.instant)
    (home : m.homes.quasiDomicile authority place m.age.instant) :
    InheritedHomeByCanon105 m p .quasiDomicile place :=
  .minor authority minor other power home

theorem legitimate_other_care_inherits_both_home_kinds
    (m : CustodialHomeModel) (p guardian : PhysicalPersonId)
    (domicilePlace quasiPlace : TerritoryId)
    (otherPerson : guardian ≠ p)
    (care : m.legitimateCareOtherThanMinority p guardian m.age.instant)
    (domicile : m.homes.domicile guardian domicilePlace m.age.instant)
    (quasi : m.homes.quasiDomicile guardian quasiPlace m.age.instant) :
    InheritedHomeByCanon105 m p .domicile domicilePlace ∧
      InheritedHomeByCanon105 m p .quasiDomicile quasiPlace :=
  ⟨.otherCare guardian otherPerson care domicile,
    .otherCare guardian otherPerson care quasi⟩

theorem noninfant_minor_with_canon102_ground_can_have_own_quasi
    (m : CustodialHomeModel) (p : PhysicalPersonId)
    (place : TerritoryId)
    (minor : CanonLaw.Stage4.Pilot97.minorAge m.age p)
    (notInfant : ¬ CanonLaw.Stage4.Pilot97.infantByAge m.age p)
    (scope : m.recognizedEcclesiasticalTerritory place m.age.instant)
    (ground : quasiAcquisitionGround m.homes p place m.age.instant) :
    Canon105OwnQuasiDomicileGround m p place :=
  ⟨minor, notInfant, scope, ground⟩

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
    (scope : m.recognizedEcclesiasticalTerritory place m.age.instant)
    (ground : domicileAcquisitionGround m.homes p place m.age.instant) :
    Canon105OwnDomicileGround m p place :=
  ⟨minor, emancipated, scope, ground⟩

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
  reacquiredBetween : HomeKind → PhysicalPersonId → TerritoryId → Instant → Instant → Prop
  lossLaw : ∀ kind,
    kind.held before person place departure.occurredAt →
    intendsNotToReturn person place departure.id →
    ¬ derivativeHomePreservedBy105 kind person place →
    ¬ reacquiredBetween kind person place departure.occurredAt later →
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
    (kind : HomeKind) (lost : HomeLostByCanon106 c kind)
    (notReacquired : ¬ c.reacquiredBetween kind c.person c.place c.departure.occurredAt c.later) :
    ¬ kind.held c.after c.person c.place c.later := by
  cases lost with
  | fromDeparture ground =>
    exact c.lossLaw kind ground.1 ground.2.1 ground.2.2 notReacquired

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
      c.person c.place)
    (notReacquired : ¬ c.reacquiredBetween .domicile c.person c.place c.departure.occurredAt c.later) :
    ¬ c.after.domicile c.person c.place c.later :=
  c.lossLaw .domicile home intent noDerivative notReacquired

theorem departure_with_nonreturn_intent_loses_quasi_domicile
    (c : DepartureModel) (home : c.before.quasiDomicile c.person c.place
      c.departure.occurredAt)
    (intent : c.intendsNotToReturn c.person c.place c.departure.id)
    (noDerivative : ¬ c.derivativeHomePreservedBy105 .quasiDomicile
      c.person c.place)
    (notReacquired : ¬ c.reacquiredBetween .quasiDomicile c.person c.place c.departure.occurredAt c.later) :
    ¬ c.after.quasiDomicile c.person c.place c.later :=
  c.lossLaw .quasiDomicile home intent noDerivative notReacquired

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
