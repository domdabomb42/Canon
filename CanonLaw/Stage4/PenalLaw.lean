import CanonLaw.Core.Types
import CanonLaw.Stage4.GovernanceSubjects
import CanonLaw.Stage4.AdministrativeActs
import CanonLaw.Stage4.TimeComputation

/-! Stage 4G, Book VI. This module separates occurrence, proof, the legal
classification of an offense, imputability, penalty mode, declaration, and
Book VII procedural gates. Its conclusions are conditional on supplied
canonical and factual classifications; it does not find facts or certify that
a selected penal law is in force. -/
namespace CanonLaw.Stage4.PenalLaw

open CanonLaw.Ontology

inductive SanctionKind where
  | censure
  | expiatory
  | penalRemedy
  | penance
  deriving DecidableEq, Repr

inductive CensureKind where
  | excommunication
  | interdict
  | suspension
  deriving DecidableEq, Repr

inductive PenaltyMode where
  | ferendaeSententiae
  | lataeSententiae
  deriving DecidableEq, Repr

inductive PenalProcedureRoute where
  | judicial
  | extrajudicial
  deriving DecidableEq, Repr

inductive PenaltyLifecycleEvent where
  | alleged
  | factsEstablished
  | offenseEstablished
  | automaticPenaltyIncurred
  | penaltyImposed
  | penaltyDeclared
  | penaltyRemitted
  deriving DecidableEq, Repr

/-! The truth of a factual report is not identified with proof of a violation,
and proof of violation is not identified with imputability. -/
structure OffenseAssessment where
  actor : PhysicalPersonId
  penalNorm : VersionId
  actOccurred : Prop
  externalViolationOfLawOrPrecept : Prop
  evidenceEstablishesExternalViolation : Prop
  graveImputabilityEstablished : Prop
  imputableByMalice : Prop
  imputableByNegligence : Prop
  contraryEvidenceRebuttingImputability : Prop

def ExternalViolationEstablishedByCanon1321 (c : OffenseAssessment) : Prop :=
  c.actOccurred /\ c.externalViolationOfLawOrPrecept /\ c.evidenceEstablishesExternalViolation

def GraveImputabilityByCanon1321 (c : OffenseAssessment) : Prop :=
  c.graveImputabilityEstablished /\ (c.imputableByMalice \/ c.imputableByNegligence)

def ImputabilityPresumedByCanon1321p4 (c : OffenseAssessment) : Prop :=
  ExternalViolationEstablishedByCanon1321 c /\ Not c.contraryEvidenceRebuttingImputability

def PunishableByCanon1321p2 (c : OffenseAssessment) : Prop :=
  ExternalViolationEstablishedByCanon1321 c /\ GraveImputabilityByCanon1321 c

theorem canon1321p2_punishment_requires_proved_external_violation_and_grave_imputability
    (c : OffenseAssessment) (liable : PunishableByCanon1321p2 c) :
    ExternalViolationEstablishedByCanon1321 c /\ GraveImputabilityByCanon1321 c := liable

theorem canon1321p2_occurrence_alone_does_not_establish_punishability
    (c : OffenseAssessment) (_occurred : c.actOccurred)
    (notProved : Not c.evidenceEstablishesExternalViolation) :
    Not (PunishableByCanon1321p2 c) := by
  intro punishable
  exact notProved punishable.1.2.2

theorem canon1321p4_external_violation_supports_only_rebuttable_imputability_presumption
    (c : OffenseAssessment) (violation : ExternalViolationEstablishedByCanon1321 c)
    (noContraryEvidence : Not c.contraryEvidenceRebuttingImputability) :
    ImputabilityPresumedByCanon1321p4 c :=
  ⟨violation, noContraryEvidence⟩

inductive InnocencePresumptionStatus where
  | presumedInnocent
  | presumptionRebuttedByProof
  deriving DecidableEq, Repr

def InnocenceStatusByCanon1321p1 (contraryProofEstablished : Bool) : InnocencePresumptionStatus :=
  if contraryProofEstablished then .presumptionRebuttedByProof else .presumedInnocent

theorem canon1321p1_innocence_remains_presumed_without_contrary_proof
    (contraryProofEstablished : Bool)
    (noContraryProof : contraryProofEstablished = false) :
    InnocenceStatusByCanon1321p1 contraryProofEstablished = .presumedInnocent := by
  simp [InnocenceStatusByCanon1321p1, noContraryProof]

theorem canon1321p1_proof_rebutting_presumption_changes_only_presumption_status
    (contraryProofEstablished : Bool)
    (contraryProof : contraryProofEstablished = true) :
    InnocenceStatusByCanon1321p1 contraryProofEstablished = .presumptionRebuttedByProof := by
  simp [InnocenceStatusByCanon1321p1, contraryProof]

inductive ImputabilityStatus where
  | notPresumed
  | presumedFromExternalViolation
  | presumptionRebutted
  deriving DecidableEq, Repr

def ImputabilityStatusByCanon1321p4
    (externalViolationEstablished contraryEvidence : Bool) : ImputabilityStatus :=
  if externalViolationEstablished then
    if contraryEvidence then .presumptionRebutted else .presumedFromExternalViolation
  else .notPresumed

theorem canon1321p4_external_violation_presumption_is_rebuttable
    (contraryEvidence : Bool)
    (contrary : contraryEvidence = true) :
    ImputabilityStatusByCanon1321p4 true contraryEvidence = .presumptionRebutted := by
  simp [ImputabilityStatusByCanon1321p4, contrary]

example : ImputabilityStatusByCanon1321p4 true false = .presumedFromExternalViolation := by
  decide
example : ImputabilityStatusByCanon1321p4 false false = .notPresumed := by
  decide

/-! C.1314: automatic incurrence is a mode expressly selected by law or
precept; the ordinary mode requires imposition. -/
def PenaltyModeByCanon1314 (expresslyLataeSententiae : Bool) : PenaltyMode :=
  if expresslyLataeSententiae then .lataeSententiae else .ferendaeSententiae

theorem canon1314_automatic_mode_requires_express_text
    (expressly : expresslyLataeSententiae = true) :
    PenaltyModeByCanon1314 expresslyLataeSententiae = .lataeSententiae := by
  simp [PenaltyModeByCanon1314, expressly]

theorem canon1314_ordinary_mode_waits_for_imposition
    (notExpressly : expresslyLataeSententiae = false) :
    PenaltyModeByCanon1314 expresslyLataeSententiae = .ferendaeSententiae := by
  simp [PenaltyModeByCanon1314, notExpressly]

structure PenaltyDisposition where
  mode : PenaltyMode
  expressTextForAutomaticPenalty : Prop
  offenseConditionsEstablished : Prop
  automaticPenaltyIncurred : Prop
  penaltyImposedByCompetentAuthority : Prop
  penaltyFormallyDeclared : Prop
  penaltyRemitted : Prop

def AutomaticPenaltyRouteByCanon1314 (p : PenaltyDisposition) : Prop :=
  p.mode = .lataeSententiae /\ p.expressTextForAutomaticPenalty /\
    p.offenseConditionsEstablished /\ p.automaticPenaltyIncurred

def ImposedPenaltyRouteByCanon1314 (p : PenaltyDisposition) : Prop :=
  p.mode = .ferendaeSententiae /\ p.offenseConditionsEstablished /\
    p.penaltyImposedByCompetentAuthority

def PenaltyIncurredByCanon1314 (p : PenaltyDisposition) : Prop :=
  AutomaticPenaltyRouteByCanon1314 p \/ ImposedPenaltyRouteByCanon1314 p

def automaticallyIncurredUndeclaredPenalty : PenaltyDisposition where
  mode := .lataeSententiae
  expressTextForAutomaticPenalty := True
  offenseConditionsEstablished := True
  automaticPenaltyIncurred := True
  penaltyImposedByCompetentAuthority := False
  penaltyFormallyDeclared := False
  penaltyRemitted := False

theorem canon1314_automatic_incurrence_and_later_declaration_are_distinct :
    PenaltyIncurredByCanon1314 automaticallyIncurredUndeclaredPenalty /\
      Not automaticallyIncurredUndeclaredPenalty.penaltyFormallyDeclared := by
  exact ⟨Or.inl ⟨rfl, True.intro, True.intro, True.intro⟩, id⟩

/-! C.1313 lex mitior: the selection rule is parameterized by a reviewed
favorability comparison. The kernel does not decide which law is more
favorable in a concrete penal case. -/
structure LexMitiorAssessment where
  earlierLaw : VersionId
  laterLaw : VersionId
  offensePrecedesChange : Prop
  laterLawMoreFavorableToAccused : Bool
  laterLawAbolishesOffenseOrPenalty : Bool

def ApplicablePenalLawByCanon1313p1 (c : LexMitiorAssessment) : VersionId :=
  if c.laterLawMoreFavorableToAccused then c.laterLaw else c.earlierLaw

theorem canon1313p1_selects_later_law_when_reviewed_as_more_favorable
    (c : LexMitiorAssessment) (afterOffense : c.offensePrecedesChange)
    (favorable : c.laterLawMoreFavorableToAccused = true) :
    c.offensePrecedesChange /\ ApplicablePenalLawByCanon1313p1 c = c.laterLaw := by
  constructor
  · exact afterOffense
  · simp [ApplicablePenalLawByCanon1313p1, favorable]

theorem canon1313p1_does_not_select_later_law_without_favorability_finding
    (c : LexMitiorAssessment) (notFavorable : c.laterLawMoreFavorableToAccused = false) :
    ApplicablePenalLawByCanon1313p1 c = c.earlierLaw := by
  simp [ApplicablePenalLawByCanon1313p1, notFavorable]

def PenaltyContinuesAfterChangeByCanon1313p2 (c : LexMitiorAssessment) : Bool :=
  !c.laterLawAbolishesOffenseOrPenalty

theorem canon1313p2_abolition_ends_penalty_continuation
    (c : LexMitiorAssessment) (abolished : c.laterLawAbolishesOffenseOrPenalty = true) :
    PenaltyContinuesAfterChangeByCanon1313p2 c = false := by
  simp [PenaltyContinuesAfterChangeByCanon1313p2, abolished]

/-! C.1323: the age exemption uses completed years (the person has not
completed the sixteenth year). Other exemption grounds and qualifications are
kept in separately named predicates. -/
structure AgeExemptionByCanon1323 where
  ageInCompletedYears : Nat

def UnderSixteenByCanon1323 (a : AgeExemptionByCanon1323) : Prop :=
  a.ageInCompletedYears < 16

def ExemptFromPenaltyByCanon1323 (a : AgeExemptionByCanon1323) : Prop :=
  UnderSixteenByCanon1323 a

theorem canon1323maini1_under_sixteen_is_exempt_from_penalty
    (a : AgeExemptionByCanon1323) (underSixteen : UnderSixteenByCanon1323 a) :
    ExemptFromPenaltyByCanon1323 a := underSixteen

theorem canon1323maini1_sixteen_year_boundary
    (a : AgeExemptionByCanon1323) (completedSixteen : a.ageInCompletedYears >= 16) :
    Not (UnderSixteenByCanon1323 a) := by
  simp [UnderSixteenByCanon1323]
  omega

example : UnderSixteenByCanon1323 ⟨15⟩ := by
  simp [UnderSixteenByCanon1323]
example : Not (UnderSixteenByCanon1323 ⟨16⟩) := by
  simp [UnderSixteenByCanon1323]

/-! Cc.1324 §1, n.4 and §3: a minor who has completed sixteen years is a
mitigating circumstance; the separate rule then removes liability for an
automatic penalty while allowing a milder penalty or penance. -/
structure MinorMitigationByCanon1324p1i4 where
  ageInCompletedYears : Nat

def MinorMitigatingCircumstanceByCanon1324p1i4
    (c : MinorMitigationByCanon1324p1i4) : Prop :=
  c.ageInCompletedYears >= 16 /\ c.ageInCompletedYears < 18

theorem canon1324p1i4_minor_completed_sixteen_but_under_eighteen_mitigates
    (c : MinorMitigationByCanon1324p1i4)
    (completedSixteen : c.ageInCompletedYears >= 16)
    (stillMinor : c.ageInCompletedYears < 18) :
    MinorMitigatingCircumstanceByCanon1324p1i4 c :=
  ⟨completedSixteen, stillMinor⟩

theorem canon1324p1i4_eighteen_is_outside_this_minor_ground
    (c : MinorMitigationByCanon1324p1i4) (adult : c.ageInCompletedYears >= 18) :
    Not (MinorMitigatingCircumstanceByCanon1324p1i4 c) := by
  simp [MinorMitigatingCircumstanceByCanon1324p1i4]
  intro mitigation
  omega

structure ListedMitigationOutcomeByCanon1324p3 where
  canon1324p1CircumstanceEstablished : Prop
  boundByLataeSententiaePenalty : Prop
  milderPenaltyOrPenanceMayBeUsed : Prop

def OutcomeForListedMitigationByCanon1324p3
    (c : ListedMitigationOutcomeByCanon1324p3) : Prop :=
  c.canon1324p1CircumstanceEstablished ->
    (Not c.boundByLataeSententiaePenalty /\ c.milderPenaltyOrPenanceMayBeUsed)

theorem canon1324p3_listed_mitigation_removes_latae_binding_but_allows_other_response
    (c : ListedMitigationOutcomeByCanon1324p3)
    (h : OutcomeForListedMitigationByCanon1324p3 c)
    (circumstance : c.canon1324p1CircumstanceEstablished) :
    Not c.boundByLataeSententiaePenalty /\ c.milderPenaltyOrPenanceMayBeUsed := h circumstance

def exampleMinorLataePenaltyOutcome : ListedMitigationOutcomeByCanon1324p3 where
  canon1324p1CircumstanceEstablished := True
  boundByLataeSententiaePenalty := False
  milderPenaltyOrPenanceMayBeUsed := True

theorem canon1324p3_minor_countermodel_separates_mitigation_from_exemption :
    OutcomeForListedMitigationByCanon1324p3 exampleMinorLataePenaltyOutcome /\
      Not exampleMinorLataePenaltyOutcome.boundByLataeSententiaePenalty /\
      exampleMinorLataePenaltyOutcome.milderPenaltyOrPenanceMayBeUsed := by
  exact ⟨(fun _ => ⟨id, True.intro⟩), id, True.intro⟩

/-! Additional c.1323 grounds retain their factual and legal qualifiers; a
single generic "excuse" flag would erase distinctions in the source. -/
structure InculpableIgnoranceByCanon1323i2 where
  unawareOfViolation : Bool
  ignoranceWithoutFault : Bool

def IgnoranceExemptionByCanon1323i2 (c : InculpableIgnoranceByCanon1323i2) : Prop :=
  c.unawareOfViolation = true /\ c.ignoranceWithoutFault = true

theorem canon1323i2_inadvertence_or_error_without_fault_exempts
    (c : InculpableIgnoranceByCanon1323i2)
    (unaware : c.unawareOfViolation = true)
    (withoutFault : c.ignoranceWithoutFault = true) :
    IgnoranceExemptionByCanon1323i2 c := ⟨unaware, withoutFault⟩

theorem canon1323i2_faulty_ignorance_does_not_meet_the_exemption
    (c : InculpableIgnoranceByCanon1323i2)
    (fault : c.ignoranceWithoutFault = false) :
    Not (IgnoranceExemptionByCanon1323i2 c) := by
  intro exempt
  exact Bool.noConfusion (exempt.2.symm.trans fault)

structure PhysicalForceOrFortuitousEventByCanon1323i3 where
  physicalForce : Bool
  fortuitousEvent : Bool
  unforeseeable : Bool
  unavoidableAfterForeseen : Bool

def ForceOrFortuitousExemptionByCanon1323i3
    (c : PhysicalForceOrFortuitousEventByCanon1323i3) : Prop :=
  c.physicalForce = true \/
    (c.fortuitousEvent = true /\ c.unforeseeable = true /\ c.unavoidableAfterForeseen = true)

theorem canon1323i3_foreseeable_event_alone_is_not_the_accident_route
    (c : PhysicalForceOrFortuitousEventByCanon1323i3)
    (noForce : c.physicalForce = false) (foreseeable : c.unforeseeable = false) :
    Not (ForceOrFortuitousExemptionByCanon1323i3 c) := by
  intro exemption
  rcases exemption with force | ⟨_, unseeable, _⟩
  · exact Bool.noConfusion (noForce.symm.trans force)
  · exact Bool.noConfusion (foreseeable.symm.trans unseeable)

structure NecessityOrGraveFearByCanon1323i4 where
  graveFearOrNecessityOrInconvenience : Bool
  actIntrinsicallyEvil : Bool
  actTendsToHarmSouls : Bool

def NecessityExemptionByCanon1323i4 (c : NecessityOrGraveFearByCanon1323i4) : Prop :=
  c.graveFearOrNecessityOrInconvenience = true /\
    c.actIntrinsicallyEvil = false /\ c.actTendsToHarmSouls = false

theorem canon1323i4_grave_pressure_exemption_keeps_both_exclusions
    (c : NecessityOrGraveFearByCanon1323i4)
    (pressure : c.graveFearOrNecessityOrInconvenience = true)
    (notIntrinsicallyEvil : c.actIntrinsicallyEvil = false)
    (noSoulHarm : c.actTendsToHarmSouls = false) :
    NecessityExemptionByCanon1323i4 c := ⟨pressure, notIntrinsicallyEvil, noSoulHarm⟩

theorem canon1323i4_intrinsic_evil_falls_outside_exception
    (c : NecessityOrGraveFearByCanon1323i4)
    (intrinsicallyEvil : c.actIntrinsicallyEvil = true) :
    Not (NecessityExemptionByCanon1323i4 c) := by
  intro exemption
  exact Bool.noConfusion (exemption.2.1.symm.trans intrinsicallyEvil)

structure LegitimateDefenseByCanon1323i5 where
  defenseAgainstUnjustAggressor : Bool
  dueModerationObserved : Bool

def DefenseExemptionByCanon1323i5 (c : LegitimateDefenseByCanon1323i5) : Prop :=
  c.defenseAgainstUnjustAggressor = true /\ c.dueModerationObserved = true

theorem canon1323i5_excessive_defense_is_outside_this_exemption
    (c : LegitimateDefenseByCanon1323i5)
    (notModerate : c.dueModerationObserved = false) :
    Not (DefenseExemptionByCanon1323i5 c) := by
  intro exemption
  exact Bool.noConfusion (notModerate.symm.trans exemption.2)

example : Not (IgnoranceExemptionByCanon1323i2 ⟨true, false⟩) := by
  exact canon1323i2_faulty_ignorance_does_not_meet_the_exemption _ rfl
example : Not (ForceOrFortuitousExemptionByCanon1323i3 ⟨false, true, false, true⟩) := by
  exact canon1323i3_foreseeable_event_alone_is_not_the_accident_route _ rfl rfl
example : Not (NecessityExemptionByCanon1323i4 ⟨true, true, false⟩) := by
  exact canon1323i4_intrinsic_evil_falls_outside_exception _ rfl
example : Not (DefenseExemptionByCanon1323i5 ⟨true, false⟩) := by
  exact canon1323i5_excessive_defense_is_outside_this_exemption _ rfl

/-! C.1331 distinguishes the first-stage effects of excommunication from the
additional effects that require imposition or declaration. -/
structure ExcommunicationDispositionByCanon1331 where
  mode : PenaltyMode
  incurred : Prop
  imposed : Prop
  declared : Prop

def ExcommunicatedByCanon1331p1 (c : ExcommunicationDispositionByCanon1331) : Prop :=
  c.incurred

def AdditionalEffectsByCanon1331p2 (c : ExcommunicationDispositionByCanon1331) : Prop :=
  (c.mode = .ferendaeSententiae /\ c.imposed) \/
    (c.mode = .lataeSententiae /\ c.declared)

theorem canon1331p2_additional_effects_require_imposition_or_declaration
    (c : ExcommunicationDispositionByCanon1331)
    (effects : AdditionalEffectsByCanon1331p2 c) :
    (c.mode = .ferendaeSententiae /\ c.imposed) \/
      (c.mode = .lataeSententiae /\ c.declared) := effects

inductive ExcommunicationForbiddenActByCanon1331p1 : Type where
  | celebrateSacraments
  | receiveSacraments
  | administerSacramentalsOrLiturgicalRites
  | activeLiturgicalParticipation
  | exerciseOfficeOrFunction
  | performGovernanceAct
  deriving DecidableEq, Repr

def GovernanceActInvalidByCanon1331p2i2
    (c : ExcommunicationDispositionByCanon1331)
    (act : ExcommunicationForbiddenActByCanon1331p1) : Prop :=
  AdditionalEffectsByCanon1331p2 c /\
    act = .performGovernanceAct

theorem canon1331p2i2_governance_invalidity_requires_public_stage_and_governance_act
    (c : ExcommunicationDispositionByCanon1331) (a : ExcommunicationForbiddenActByCanon1331p1)
    (h : GovernanceActInvalidByCanon1331p2i2 c a) :
    AdditionalEffectsByCanon1331p2 c /\ a = .performGovernanceAct := h

def UnannouncedLataeExcommunication : ExcommunicationDispositionByCanon1331 where
  mode := .lataeSententiae
  incurred := True
  imposed := False
  declared := False

theorem canon1331_undeclared_automatic_excommunication_has_no_additional_effects :
    ExcommunicatedByCanon1331p1 UnannouncedLataeExcommunication /\
      Not (AdditionalEffectsByCanon1331p2 UnannouncedLataeExcommunication) := by
  constructor
  · trivial
  · intro h
    simp [AdditionalEffectsByCanon1331p2, UnannouncedLataeExcommunication] at h

theorem canon1331p2i2_undeclared_latae_does_not_trigger_invalidity
    (a : ExcommunicationForbiddenActByCanon1331p1)
    (notGovernance : Not (a = .performGovernanceAct)) :
    Not (GovernanceActInvalidByCanon1331p2i2 UnannouncedLataeExcommunication a) := by
  intro h
  exact notGovernance h.2

/-! C.1347: a censure requires a prior warning and an adequate interval for
repentance; departure from contumacy includes true repentance and adequate
reparation or a serious promise to repair. -/
structure CensurePrerequisitesByCanon1347 where
  priorWarningGiven : Prop
  adequateTimeForRepentance : Prop
  trueRepentance : Prop
  adequateReparationMade : Prop
  seriousPromiseOfReparation : Prop

def ValidCensureImpositionByCanon1347 (c : CensurePrerequisitesByCanon1347) : Prop :=
  c.priorWarningGiven /\ c.adequateTimeForRepentance

def ContumacyDepartedByCanon1347p2 (c : CensurePrerequisitesByCanon1347) : Prop :=
  c.trueRepentance /\ (c.adequateReparationMade \/ c.seriousPromiseOfReparation)

theorem canon1347p1_censure_requires_warning_and_adequate_repentance_time
    (c : CensurePrerequisitesByCanon1347) (h : ValidCensureImpositionByCanon1347 c) :
    c.priorWarningGiven /\ c.adequateTimeForRepentance := h

theorem canon1347p2_contumacy_ceases_only_with_repentance_and_reparation_or_promise
    (c : CensurePrerequisitesByCanon1347) (h : ContumacyDepartedByCanon1347p2 c) :
    c.trueRepentance /\ (c.adequateReparationMade \/ c.seriousPromiseOfReparation) := h

theorem canon1347p1_warning_omission_blocks_valid_censure
    (c : CensurePrerequisitesByCanon1347) (noWarning : Not c.priorWarningGiven) :
    Not (ValidCensureImpositionByCanon1347 c) := by
  intro valid
  exact noWarning valid.1

/-! C.1352 distinguishes suspension of a sacramental prohibition in danger
of death from the separate scandal/infamy qualification for an un-declared,
non-notorious automatic penalty. -/
structure PenaltyObservanceByCanon1352 where
  sacramentOrSacramentalProhibited : Prop
  offenderInDangerOfDeath : Prop
  lataeSententiae : Prop
  declared : Prop
  notoriousLocally : Prop
  observanceRisksGraveScandalOrInfamy : Prop
  cannotObserveWithoutThatRisk : Prop

def SuspensionByDangerOfDeathByCanon1352p1 (c : PenaltyObservanceByCanon1352) : Prop :=
  c.sacramentOrSacramentalProhibited /\ c.offenderInDangerOfDeath

def ObservanceDutySuspendedByCanon1352p2 (c : PenaltyObservanceByCanon1352) : Prop :=
  c.lataeSententiae /\ Not c.declared /\ Not c.notoriousLocally /\
    c.observanceRisksGraveScandalOrInfamy /\ c.cannotObserveWithoutThatRisk

theorem canon1352p1_danger_of_death_suspends_sacramental_prohibition
    (c : PenaltyObservanceByCanon1352) (prohibition : c.sacramentOrSacramentalProhibited)
    (danger : c.offenderInDangerOfDeath) :
    SuspensionByDangerOfDeathByCanon1352p1 c := ⟨prohibition, danger⟩

theorem canon1352p2_declared_penalty_does_not_meet_unannounced_penalty_suspension
    (c : PenaltyObservanceByCanon1352) (declared : c.declared) :
    Not (ObservanceDutySuspendedByCanon1352p2 c) := by
  intro suspended
  exact suspended.2.1 declared

/-! C.1355 keeps remission authority dependent on the penalty's mode and
declaration status, reservation, and the authority's relation to the case. -/
inductive RemissionAuthorityRoleByCanon1355 where
  | promotingOrdinary
  | ordinaryOfPlaceAfterConsultation
  | ordinaryOfSubordinate
  | ordinaryOfTerritoryOrOffensePlace
  | bishopInSacramentalConfession
  deriving DecidableEq, Repr

structure RemissionCaseByCanon1355 where
  mode : PenaltyMode
  declared : Bool
  reservedToApostolicSee : Bool
  judgmentPromotedOrPenaltyDecreedByAuthority : Bool
  consultationCompletedOrImpossible : Bool
  offenderIsSubordinate : Bool
  offenderPresentOrOffenseInTerritory : Bool
  remissionOccursInSacramentalConfession : Bool

def CanRemitByCanon1355 (c : RemissionCaseByCanon1355)
    (role : RemissionAuthorityRoleByCanon1355) : Prop :=
  c.reservedToApostolicSee = false /\
    match c.mode, c.declared, role with
    | .ferendaeSententiae, _, .promotingOrdinary => c.judgmentPromotedOrPenaltyDecreedByAuthority = true
    | .ferendaeSententiae, _, .ordinaryOfPlaceAfterConsultation =>
        c.offenderPresentOrOffenseInTerritory = true /\ c.consultationCompletedOrImpossible = true
    | .lataeSententiae, true, .promotingOrdinary => c.judgmentPromotedOrPenaltyDecreedByAuthority = true
    | .lataeSententiae, true, .ordinaryOfPlaceAfterConsultation =>
        c.offenderPresentOrOffenseInTerritory = true /\ c.consultationCompletedOrImpossible = true
    | .lataeSententiae, false, .ordinaryOfSubordinate => c.offenderIsSubordinate = true
    | .lataeSententiae, false, .ordinaryOfTerritoryOrOffensePlace =>
        c.offenderPresentOrOffenseInTerritory = true
    | .lataeSententiae, false, .bishopInSacramentalConfession =>
        c.remissionOccursInSacramentalConfession = true
    | _, _, _ => False

theorem canon1355_reserved_penalty_excludes_remission_under_this_rule
    (c : RemissionCaseByCanon1355) (role : RemissionAuthorityRoleByCanon1355)
    (reserved : c.reservedToApostolicSee = true) :
    Not (CanRemitByCanon1355 c role) := by
  intro permitted
  exact Bool.noConfusion (permitted.1.symm.trans reserved)

theorem canon1355p2_bishop_can_remit_undeclared_latae_penalty_in_confession
    (c : RemissionCaseByCanon1355)
    (latae : c.mode = .lataeSententiae)
    (undeclared : c.declared = false)
    (notReserved : c.reservedToApostolicSee = false)
    (inConfession : c.remissionOccursInSacramentalConfession = true) :
    CanRemitByCanon1355 c .bishopInSacramentalConfession := by
  constructor
  · exact notReserved
  · simp [latae, undeclared]
    exact inConfession

theorem canon1355p1_promoting_ordinary_remits_unreserved_penalty
    (c : RemissionCaseByCanon1355)
    (notReserved : c.reservedToApostolicSee = false)
    (promoted : c.judgmentPromotedOrPenaltyDecreedByAuthority = true)
    (eligibleStage : c.mode = .ferendaeSententiae \/ c.declared = true) :
    CanRemitByCanon1355 c .promotingOrdinary := by
  constructor
  · exact notReserved
  · cases mode : c.mode <;> cases declared : c.declared
    · simp [CanRemitByCanon1355, mode, promoted]
    · simp [CanRemitByCanon1355, mode, promoted]
    · simp [mode, declared] at eligibleStage
    · simp [CanRemitByCanon1355, mode, declared, promoted]

/-! C.1350 protects clerical sustenance when penalties are imposed, subject
to the stated dismissal exception, and provides a separate duty toward a
needy cleric dismissed from the clerical state. -/
inductive ClericalPenaltyKindByCanon1350 where
  | temporaryPenalty
  | dismissalFromClericalState
  deriving DecidableEq, Repr

structure ClericalSupportCaseByCanon1350 where
  penalty : ClericalPenaltyKindByCanon1350
  clericNeedsWhatIsNecessaryForDecentSustenance : Bool
  dismissedClericTrulyNeedsAssistance : Bool
  ordinaryCanProvideAsWellAsPossible : Bool

def ClericalSustenanceMustBeProtectedByCanon1350p1 (c : ClericalSupportCaseByCanon1350) : Prop :=
  c.penalty \u2260 .dismissalFromClericalState /\
    c.clericNeedsWhatIsNecessaryForDecentSustenance = true

def OrdinaryMustProvideForDismissedClericByCanon1350p2 (c : ClericalSupportCaseByCanon1350) : Prop :=
  c.penalty = .dismissalFromClericalState /\
    c.dismissedClericTrulyNeedsAssistance = true /\ c.ordinaryCanProvideAsWellAsPossible = true

theorem canon1350p1_penalty_except_dismissal_protects_necessary_sustenance
    (c : ClericalSupportCaseByCanon1350)
    (notDismissal : c.penalty \u2260 .dismissalFromClericalState)
    (needs : c.clericNeedsWhatIsNecessaryForDecentSustenance = true) :
    ClericalSustenanceMustBeProtectedByCanon1350p1 c := ⟨notDismissal, needs⟩

theorem canon1350p2_ordinary_provides_for_needy_dismissed_cleric
    (c : ClericalSupportCaseByCanon1350)
    (dismissed : c.penalty = .dismissalFromClericalState)
    (need : c.dismissedClericTrulyNeedsAssistance = true)
    (able : c.ordinaryCanProvideAsWellAsPossible = true) :
    OrdinaryMustProvideForDismissedClericByCanon1350p2 c := ⟨dismissed, need, able⟩

theorem canon1350p1_dismissal_is_outside_the_general_support_protection
    (c : ClericalSupportCaseByCanon1350)
    (dismissed : c.penalty = .dismissalFromClericalState) :
    Not (ClericalSustenanceMustBeProtectedByCanon1350p1 c) := by
  intro protects
  exact protects.1 dismissed

/-! C.1333 limits suspension to specified powers, rights, or duties; loss of
validity for governance acts requires the additional legislative/decretal
condition in §2. Illicitly received fruits covered by §4 must be restored. -/
structure SuspensionDispositionByCanon1333 where
  orderPowerSuspended : Bool
  governancePowerSuspended : Bool
  officeRightSuspended : Bool
  lawOrPreceptMakesGovernanceActsInvalid : Bool
  penaltyImposedOrDeclaredBySentenceOrDecree : Bool
  receivedProhibitedFruits : Bool
  fruitsReceivedIllicitly : Bool
  receivedInGoodFaith : Bool

def GovernanceActInvalidByCanon1333p2 (c : SuspensionDispositionByCanon1333) : Prop :=
  c.governancePowerSuspended = true /\
    c.lawOrPreceptMakesGovernanceActsInvalid = true /\
    c.penaltyImposedOrDeclaredBySentenceOrDecree = true

def DutyToRestoreByCanon1333p4 (c : SuspensionDispositionByCanon1333) : Prop :=
  c.receivedProhibitedFruits = true /\ c.fruitsReceivedIllicitly = true

theorem canon1333p2_suspension_alone_does_not_make_governance_act_invalid
    (c : SuspensionDispositionByCanon1333)
    (noSpecialValidityRule : c.lawOrPreceptMakesGovernanceActsInvalid = false) :
    Not (GovernanceActInvalidByCanon1333p2 c) := by
  intro invalid
  exact Bool.noConfusion (noSpecialValidityRule.symm.trans invalid.2.1)

theorem canon1333p4_illicit_receipt_triggers_restoration_duty
    (c : SuspensionDispositionByCanon1333)
    (prohibited : c.receivedProhibitedFruits = true)
    (illicit : c.fruitsReceivedIllicitly = true) :
    DutyToRestoreByCanon1333p4 c := ⟨prohibited, illicit⟩

theorem canon1333p4_bona_fides_does_not_cancel_restoration_duty
    (c : SuspensionDispositionByCanon1333)
    (prohibited : c.receivedProhibitedFruits = true)
    (illicit : c.fruitsReceivedIllicitly = true)
    (_receivedInGoodFaith : c.receivedInGoodFaith = true) :
    DutyToRestoreByCanon1333p4 c := ⟨prohibited, illicit⟩

structure AutomaticSuspensionRuleByCanon1334p2 where
  enactedAsLaw : Bool
  enactedAsPrecept : Bool
  lataeSententiae : Bool
  noSpecificDeterminationOrLimitation : Bool

def UndeterminedAutomaticSuspensionByCanon1334p2 (r : AutomaticSuspensionRuleByCanon1334p2) : Prop :=
  r.enactedAsLaw = true /\ r.lataeSententiae = true /\
    r.noSpecificDeterminationOrLimitation = true

theorem canon1334p2_precept_cannot_establish_undetermined_automatic_suspension
    (r : AutomaticSuspensionRuleByCanon1334p2) (onlyPrecept : r.enactedAsPrecept = true)
    (notLaw : r.enactedAsLaw = false) :
    Not (UndeterminedAutomaticSuspensionByCanon1334p2 r) := by
  intro automatic
  exact Bool.noConfusion (notLaw.symm.trans automatic.1)

structure CensureEmergencyByCanon1335p2 where
  censureProhibitsLiturgicalOrGovernanceAct : Bool
  faithfulInDangerOfDeath : Bool
  actNecessaryToAssistFaithful : Bool
  lataeSententiae : Bool
  declared : Bool
  faithfulRequestedAct : Bool
  requestHasJustCause : Bool

def ProhibitionSuspendedByCanon1335p2 (c : CensureEmergencyByCanon1335p2) : Prop :=
  c.censureProhibitsLiturgicalOrGovernanceAct = true /\
    ((c.faithfulInDangerOfDeath = true /\ c.actNecessaryToAssistFaithful = true) \/
      (c.lataeSententiae = true /\ c.declared = false /\
        c.faithfulRequestedAct = true /\ c.requestHasJustCause = true))

theorem canon1335p2_danger_of_death_suspends_censure_prohibition_when_act_is_necessary
    (c : CensureEmergencyByCanon1335p2)
    (prohibition : c.censureProhibitsLiturgicalOrGovernanceAct = true)
    (danger : c.faithfulInDangerOfDeath = true)
    (necessary : c.actNecessaryToAssistFaithful = true) :
    ProhibitionSuspendedByCanon1335p2 c :=
  ⟨prohibition, Or.inl ⟨danger, necessary⟩⟩

theorem canon1335p2_undeclared_latae_censure_suspends_on_just_request
    (c : CensureEmergencyByCanon1335p2)
    (prohibition : c.censureProhibitsLiturgicalOrGovernanceAct = true)
    (latae : c.lataeSententiae = true) (undeclared : c.declared = false)
    (requested : c.faithfulRequestedAct = true) (justCause : c.requestHasJustCause = true) :
    ProhibitionSuspendedByCanon1335p2 c :=
  ⟨prohibition, Or.inr ⟨latae, undeclared, requested, justCause⟩⟩

/-! Procedure evidence is a Book VII dependency. A valid penal decision is
not inferred from an established offense unless the selected route and its
procedural safeguards are supplied. -/
structure BookVIIProcedureGate where
  route : PenalProcedureRoute
  competentAuthorityEstablished : Prop
  accusationAndEvidenceCommunicated : Prop
  meaningfulDefenseOpportunity : Prop
  requiredBookVIIStepsCompleted : Prop
  reasonedDecisionIssued : Prop

def BookVIIProcedureReady (p : BookVIIProcedureGate) : Prop :=
  p.competentAuthorityEstablished /\ p.accusationAndEvidenceCommunicated /\
    p.meaningfulDefenseOpportunity /\ p.requiredBookVIIStepsCompleted /\
    p.reasonedDecisionIssued

def PenalDecisionPermitted (c : OffenseAssessment) (p : BookVIIProcedureGate) : Prop :=
  PunishableByCanon1321p2 c /\ BookVIIProcedureReady p

theorem no_penal_decision_without_book_vii_gate
    (c : OffenseAssessment) (p : BookVIIProcedureGate)
    (noProcedure : Not (BookVIIProcedureReady p)) :
    Not (PenalDecisionPermitted c p) := by
  intro decision
  exact noProcedure decision.2

/-! C.1341's initiation condition is represented as a typed procedural trigger.
Pastoral measures are evidence inputs, not assumptions that have succeeded. -/
structure PenalInitiationAssessment where
  justiceCannotBeRestoredByPastoralMeans : Prop
  offenderCannotBeReformedByPastoralMeans : Prop
  scandalCannotBeRepairedByPastoralMeans : Prop
  ordinaryPromotesPenalProcedure : Prop

def DutyToPromotePenalProcedureByCanon1341 (c : PenalInitiationAssessment) : Prop :=
  (c.justiceCannotBeRestoredByPastoralMeans /\ c.offenderCannotBeReformedByPastoralMeans /\
    c.scandalCannotBeRepairedByPastoralMeans) -> c.ordinaryPromotesPenalProcedure

theorem canon1341_pastoral_insufficiency_triggers_procedure_duty
    (c : PenalInitiationAssessment) (h : DutyToPromotePenalProcedureByCanon1341 c)
    (insufficient : c.justiceCannotBeRestoredByPastoralMeans /\
      c.offenderCannotBeReformedByPastoralMeans /\ c.scandalCannotBeRepairedByPastoralMeans) :
    c.ordinaryPromotesPenalProcedure := h insufficient

theorem canon1341_no_duty_until_all_three_penal_ends_are_unattainable
    (c : PenalInitiationAssessment) (h : DutyToPromotePenalProcedureByCanon1341 c)
    (notPromoting : Not c.ordinaryPromotesPenalProcedure) :
    Not (c.justiceCannotBeRestoredByPastoralMeans /\
      c.offenderCannotBeReformedByPastoralMeans /\
      c.scandalCannotBeRepairedByPastoralMeans) := by
  intro insufficient
  exact notPromoting (h insufficient)

end CanonLaw.Stage4.PenalLaw
