import CanonLaw.Core.Types
import CanonLaw.Core.LocalJudgments
import CanonLaw.BookII.Canon216
import CanonLaw.BookII.Canon221
import CanonLaw.BookIII.Canon748
import CanonLaw.BookIII.Canon749
import CanonLaw.BookIV.Canon844
import CanonLaw.BookIV.Canon1102
import CanonLaw.BookV.Canon1292
import CanonLaw.BookV.Canon1308
import CanonLaw.BookVI.Canon1321
import CanonLaw.BookVI.Canon1322
import CanonLaw.BookVI.Canon1323
import CanonLaw.BookVI.Canon1324
import CanonLaw.BookVI.Canon1325
import CanonLaw.BookVI.Canon1326
import CanonLaw.BookVII.Canon1405
import CanonLaw.BookVII.Canon1406
import CanonLaw.BookVII.Canon1421
import CanonLaw.BookVII.Canon1673
import CanonLaw.BookVII.Canon1683
import CanonLaw.BookVII.Canon1687
import CanonLaw.BookVII.Canon1734
import CanonLaw.BookVII.Canon1736

namespace CanonLaw.Review.BooksIIVII
open CanonLaw.BookII CanonLaw.BookIII CanonLaw.BookIV CanonLaw.BookV CanonLaw.BookVI CanonLaw.BookVII

/-- Classification under c.844, not a decision about the sacramental status of
    a particular person or Church. Assimilation requires Apostolic adjudication. -/
inductive RecipientClass where
  | catholic | easternNonFull | assimilatedNonFull | otherNonFull | other
  deriving DecidableEq, Repr

/-- The exceptional Eucharist/penance/anointing routes do not cover other sacraments. -/
def sharingSacrament : Sacrament → Bool
  | .penance | .eucharist | .anointing => true
  | _ => false

structure SharingFacts where
  sacrament : Sacrament
  recipient : RecipientClass
  catholicMinister : Bool
  necessityOrBenefit : Bool
  dangerAvoided : Bool
  catholicMinisterUnavailable : Bool
  otherChurchSacramentValid : Bool
  ownRequest : Bool
  properlyDisposed : Bool
  deathDanger : Bool
  graveNeedJudged : Bool
  ownMinisterUnavailable : Bool
  catholicFaithOnSacrament : Bool
  baptism861ExceptionEstablished : Bool
  deriving Repr

/-- A successful result is a route under c.844 or the expressly preserved
    c.861 §2 baptism exception. It is not a global liceity determination. -/
def sharingRoute (f : SharingFacts) : Bool :=
  (decide (f.sacrament = .baptism) && f.baptism861ExceptionEstablished) ||
  (match f.recipient with
  | .catholic =>
      f.catholicMinister || Canon844.catholicReceivesFromOtherGate
        (sharingSacrament f.sacrament) f.necessityOrBenefit f.dangerAvoided
        f.catholicMinisterUnavailable f.otherChurchSacramentValid
  | .easternNonFull | .assimilatedNonFull =>
      Canon844.easternOrAssimilatedExchangeGate (sharingSacrament f.sacrament)
        f.catholicMinister true false f.ownRequest f.properlyDisposed
  | .otherNonFull =>
      Canon844.otherChristianExchangeGate (sharingSacrament f.sacrament)
        f.catholicMinister true f.deathDanger f.graveNeedJudged
        f.ownMinisterUnavailable f.ownRequest f.catholicFaithOnSacrament f.properlyDisposed
  | .other => false)

theorem eastern_route_not_extended_to_confirmation (minister request disposed : Bool) :
    Canon844.easternOrAssimilatedExchangeGate (sharingSacrament .confirmation)
      minister true false request disposed = false := by
  cases minister <;> cases request <;> cases disposed <;> decide

theorem emergency_does_not_replace_request (death need available faith disposed : Bool) :
    Canon844.otherChristianExchangeGate true true true death need available false faith disposed = false := by
  cases death <;> cases need <;> cases available <;> cases faith <;> cases disposed <;> decide

theorem emergency_does_not_replace_sacramental_faith (death need available request disposed : Bool) :
    Canon844.otherChristianExchangeGate true true true death need available request false disposed = false := by
  cases death <;> cases need <;> cases available <;> cases request <;> cases disposed <;> decide

theorem eastern_route_not_subject_to_grave_emergency_gate :
    Canon844.easternOrAssimilatedExchangeGate true true true false true true = true ∧
    Canon844.otherChristianExchangeGate true true true false false true true true true = false := by decide

theorem catholics_cross_church_no_indifferentism_exception (need unavailable validSacrament : Bool) :
    Canon844.catholicReceivesFromOtherGate true need false unavailable validSacrament = false := by
  cases need <;> cases unavailable <;> cases validSacrament <;> decide

/-- Conditions on marriage at the moment of consent. This model captures the
    particular c.1102 defect and permission bar, not every validity condition. -/
inductive MarriageCondition where
  | none | future | pastOrPresent (factExists : Bool) (writtenPermission : Bool)
  deriving DecidableEq, Repr

def conditionInvalidity : MarriageCondition → Bool
  | .none => false
  | .future => true
  | .pastOrPresent existsFact permission => Canon1102.pastPresentConditionInvalidity true existsFact

/-- Specific written-permission bar in §3 only, not a general liceity judgment. -/
def conditionLiceityBar : MarriageCondition → Bool
  | .none => false
  | .future => false
  | .pastOrPresent existsFact permission => Canon1102.pastPresentConditionLiceityBar true permission

theorem written_permission_does_not_cure_false_condition (permission : Bool) :
    conditionInvalidity (.pastOrPresent false permission) = true := by cases permission <;> decide

theorem valid_condition_can_be_illicit :
    conditionInvalidity (.pastOrPresent true false) = false ∧
    conditionLiceityBar (.pastOrPresent true false) = true := by decide

theorem permission_does_not_decide_condition_validity (truth : Bool) :
    conditionInvalidity (.pastOrPresent truth true) = conditionInvalidity (.pastOrPresent truth false) := by
  cases truth <;> decide

/-- Narrow c.1292 permission defect model. Supplied predicates concern the
    same transfer; 'covered' includes c.638 and other special-law adjudication. -/
structure AlienationCase where
  covered : Bool
  competentPermissionRequired : Bool
  competentPermissionGranted : Bool
  aboveMaximum : Bool
  votiveGift : Bool
  preciousForArtOrHistory : Bool
  apostolicPermissionGranted : Bool
  divisible : Bool
  priorPartsOmitted : Bool
  deriving Repr

def alienationPermissionDefect (f : AlienationCase) : Bool :=
  f.covered && ((f.competentPermissionRequired && !f.competentPermissionGranted) ||
    (Canon1292.holySeeAlienationPermissionRequired f.aboveMaximum f.votiveGift
      f.preciousForArtOrHistory && !f.apostolicPermissionGranted) ||
    (f.competentPermissionRequired && Canon1292.divisiblePropertyPermissionInvalidity
      f.divisible f.priorPartsOmitted))

theorem local_consent_not_apostolic_permission :
    alienationPermissionDefect ⟨true,true,true,true,false,false,false,false,false⟩ = true := by decide

theorem permission_not_valid_if_prior_parts_omitted :
    alienationPermissionDefect ⟨true,true,true,false,false,false,true,true,true⟩ = true := by decide

theorem no_defect_from_this_screen_not_global_validity :
    alienationPermissionDefect ⟨true,true,true,true,false,false,true,false,false⟩ = false := by decide

/-- A finite partition of c.1323 n.4 / c.1324 §1 n.5. Other grounds may still
    apply, so this partition never settles all liability. -/
theorem fear_grounds_disjoint (fear evil harm : Bool) :
    (Canon1323.fearNecessityExemption fear (!evil) (!harm) &&
     Canon1324.fearNecessityMitigation fear evil harm) = false := by
  cases fear <;> cases evil <;> cases harm <;> decide

theorem fear_grounds_exhaust_local_classification (fear evil harm : Bool) :
    (Canon1323.fearNecessityExemption fear (!evil) (!harm) ||
     Canon1324.fearNecessityMitigation fear evil harm) = fear := by
  cases fear <;> cases evil <;> cases harm <;> decide

theorem defensive_grounds_partition (defense aggressor moderation : Bool) :
    (Canon1323.moderateDefenseExemption defense aggressor moderation ||
     Canon1324.excessiveDefenseMitigation defense aggressor moderation) = (defense && aggressor) := by
  cases defense <;> cases aggressor <;> cases moderation <;> decide

theorem defensive_grounds_disjoint (defense aggressor moderation : Bool) :
    (Canon1323.moderateDefenseExemption defense aggressor moderation &&
     Canon1324.excessiveDefenseMitigation defense aggressor moderation) = false := by
  cases defense <;> cases aggressor <;> cases moderation <;> decide

theorem culpable_disturbance_not_exemption :
    Canon1323.reasonLossExemption true true false = false ∧
    Canon1324.culpableDisturbanceMitigation true true false = true := by decide

theorem deliberate_disturbance_not_mitigation :
    Canon1324.culpableDisturbanceMitigation true true true = false ∧
    Canon1326.deliberateDisturbanceAggravation true false = true := by decide

theorem ignorance_of_penalty_not_ignorance_of_violation :
    Canon1323.faultlessIgnoranceExemption false true false = false ∧
    Canon1324.penaltyIgnoranceMitigation true true false = true := by decide

structure AutomaticPenaltyCase where
  ageAtOffence : Nat
  expressAutomatic : Bool
  offenceGround : Bool
  externalViolation : Bool
  graveImputability : Bool
  culpableOrMalicious : Bool
  habitualLackOfReason : Bool
  negligenceOnlyWithoutProvision : Bool
  otherExemptionEstablished : Bool
  otherMandatoryMitigationEstablished : Bool
  particularLawExcludesAutomatic : Bool
  deriving Repr

/-- Only a local necessary screen. A positive result does not assert guilt,
    penalty incurrence, promulgation, forum competence or absence of other law.
    Boolean inputs require complete classification; unknown is handled separately. -/
def automaticPenaltyScreen (f : AutomaticPenaltyCase) : Bool :=
  f.expressAutomatic && f.offenceGround &&
    Canon1321.punishmentNecessaryGate f.externalViolation f.graveImputability f.culpableOrMalicious &&
    !(Canon1323.ageExemption f.ageAtOffence || f.habitualLackOfReason ||
      f.negligenceOnlyWithoutProvision || f.otherExemptionEstablished ||
      Canon1324.minorMitigation f.ageAtOffence || f.otherMandatoryMitigationEstablished ||
      f.particularLawExcludesAutomatic)

theorem explicit_exemption_blocks_automatic (f : AutomaticPenaltyCase)
    (h : f.otherExemptionEstablished = true) : automaticPenaltyScreen f = false := by
  simp [automaticPenaltyScreen, h]

theorem mandatory_mitigation_blocks_automatic (f : AutomaticPenaltyCase)
    (h : f.otherMandatoryMitigationEstablished = true) : automaticPenaltyScreen f = false := by
  simp [automaticPenaltyScreen, h]

theorem negligence_without_provision_blocks_automatic (f : AutomaticPenaltyCase)
    (h : f.negligenceOnlyWithoutProvision = true) : automaticPenaltyScreen f = false := by
  simp [automaticPenaltyScreen, h]

theorem age_boundary_screen :
    automaticPenaltyScreen ⟨15,true,true,true,true,true,false,false,false,false,false⟩ = false ∧
    automaticPenaltyScreen ⟨16,true,true,true,true,true,false,false,false,false,false⟩ = false ∧
    automaticPenaltyScreen ⟨17,true,true,true,true,true,false,false,false,false,false⟩ = false ∧
    automaticPenaltyScreen ⟨18,true,true,true,true,true,false,false,false,false,false⟩ = true := by decide

/-- Evidence version: absence of a proved exemption is not proof that no
    exemption applies. LocalJudgments is reused, not replaced. -/
def automaticEvidence (necessaryScreen exemption mitigation : LocalJudgments.Evidence) : LocalJudgments.Evidence :=
  LocalJudgments.both necessaryScreen
    (LocalJudgments.both (LocalJudgments.negate exemption) (LocalJudgments.negate mitigation))

theorem unknown_exemption_never_establishes_automatic (s m : LocalJudgments.Evidence) :
    automaticEvidence s .unknown m ≠ .establishedTrue := by
  cases s <;> cases m <;> decide

theorem established_mitigation_defeats_even_unknown_screen (s e : LocalJudgments.Evidence) :
    automaticEvidence s e .establishedTrue = .establishedFalse := by
  cases s <;> cases e <;> decide

/-- The first See bar and special reservations precede an ordinary forum-title
    check. Overlapping supplied reservations remain a separate adjudication. -/
inductive ForumScreen where
  | firstSeeBar | papalReservation | rotaReservation | overlappingReservation | ordinaryTitlePresent | noOrdinaryTitle
  deriving DecidableEq, Repr

def forumScreen (firstSee papal rota ordinaryTitle : Bool) : ForumScreen :=
  if firstSee then .firstSeeBar else
  if papal && rota then .overlappingReservation else
  if papal then .papalReservation else
  if rota then .rotaReservation else
  if ordinaryTitle then .ordinaryTitlePresent else .noOrdinaryTitle

theorem ordinary_title_cannot_override_papal_reservation (title : Bool) :
    forumScreen false true false title = .papalReservation := by cases title <;> decide

theorem ordinary_title_cannot_override_rota_reservation (title : Bool) :
    forumScreen false false true title = .rotaReservation := by cases title <;> decide

theorem overlapping_reservations_not_arbitrarily_ranked (title : Bool) :
    forumScreen false true true title = .overlappingReservation := by cases title <;> decide

theorem first_see_bar_even_with_ordinary_title : forumScreen true false false true = .firstSeeBar := by decide

/-- c.1673 §3 special composition, counting judges separately from capacity. -/
def marriageCollegeScreen (total layJudges : Nat) (clericalPresident : Bool) : Bool :=
  decide (total = 3) && decide (layJudges < total) && clericalPresident

def ordinaryLayMemberCountScreen (layJudges : Nat) : Bool := decide (layJudges ≤ 1)

theorem two_lay_marriage_judges_special_not_general :
    marriageCollegeScreen 3 2 true = true ∧ ordinaryLayMemberCountScreen 2 = false := by decide

theorem second_instance_not_single_judge :
    marriageCollegeScreen 1 0 true = false ∧ Canon1673.secondInstanceCollegeValidityGate false true = false := by decide

/-- Distinct start events for c.1737 §2. Thirty days in c.1735 are not silently
    substituted for the fifteen useful days governing recourse. -/
inductive PetitionDisposition where
  | newDecreeCommunicatedWithinThirty | noDecisionWithinThirty | unresolved
  deriving DecidableEq, Repr

inductive RecourseStart where
  | originalNotification | newDecreeNotification | thirtiethDay | undetermined
  deriving DecidableEq, Repr

def recourseStart (priorPetitionRequired : Bool) (disposition : PetitionDisposition) : RecourseStart :=
  if !priorPetitionRequired then .originalNotification else
    match disposition with
    | .newDecreeCommunicatedWithinThirty => .newDecreeNotification
    | .noDecisionWithinThirty => .thirtiethDay
    | .unresolved => .undetermined

theorem exception_clock_ignores_petition_disposition (d : PetitionDisposition) :
    recourseStart false d = .originalNotification := by cases d <;> decide

theorem no_decision_and_new_decree_clocks_distinct :
    recourseStart true .noDecisionWithinThirty ≠ recourseStart true .newDecreeCommunicatedWithinThirty := by decide

theorem unresolved_clock_not_guessed : recourseStart true .unresolved = .undetermined := by decide

theorem petition_not_automatic_suspension (requested : Bool) :
    Canon1736.petitionSuspendsByLaw requested false = false := by cases requested <;> decide

theorem petition_suspension_ends_without_timely_recourse :
    Canon1736.petitionSuspendsByLaw true true = true ∧
    Canon1736.interimSuspensionLapse true true true = true := by decide

/-- Contrasting rights are not automatically contradictions: c.216 allows
    apostolic initiative while reserving use of the Catholic name. -/
theorem initiative_not_naming_authorization :
    Canon216.apostolicInitiativeRight true true true = true ∧
    Canon216.catholicNameBar true false = true := by decide

theorem truth_seeking_not_coercion_authorization :
    Canon748.truthSeekingDuty true true = true ∧
    Canon748.coercionForbidden true true = true := by decide

end CanonLaw.Review.BooksIIVII
