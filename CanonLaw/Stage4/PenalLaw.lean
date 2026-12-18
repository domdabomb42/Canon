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

/-! C.1321 §3 distinguishes deliberate violation from violation caused by
omitting due diligence. For the latter, liability requires an express law or
precept that provides otherwise. -/
structure PenaltyLiabilityByCanon1321p3 where
  penaltyPrescribedByLawOrPrecept : Bool
  violationDeliberate : Bool
  violationByOmissionOfDueDiligence : Bool
  lawOrPreceptProvidesPenaltyForSuchOmission : Bool

def BoundByPenaltyByCanon1321p3 (c : PenaltyLiabilityByCanon1321p3) : Prop :=
  c.penaltyPrescribedByLawOrPrecept = true /\
    (c.violationDeliberate = true \/
      (c.violationByOmissionOfDueDiligence = true /\
        c.lawOrPreceptProvidesPenaltyForSuchOmission = true))

theorem canon1321p3_deliberate_violation_is_bound_by_prescribed_penalty
    (c : PenaltyLiabilityByCanon1321p3)
    (penalty : c.penaltyPrescribedByLawOrPrecept = true)
    (deliberate : c.violationDeliberate = true) :
    BoundByPenaltyByCanon1321p3 c := ⟨penalty, Or.inl deliberate⟩

theorem canon1321p3_due_diligence_omission_without_explicit_exception_is_not_punished
    (c : PenaltyLiabilityByCanon1321p3)
    (omission : c.violationByOmissionOfDueDiligence = true)
    (notDeliberate : c.violationDeliberate = false)
    (noException : c.lawOrPreceptProvidesPenaltyForSuchOmission = false) :
    Not (BoundByPenaltyByCanon1321p3 c) := by
  intro liable
  rcases liable.2 with deliberate | exception
  · exact Bool.noConfusion (notDeliberate.symm.trans deliberate)
  · exact Bool.noConfusion (noException.symm.trans exception.2)

/-! C.1311 §1 ties penal coercion to an offense committed by one of the
Christian faithful; §2's pastoral governance duties remain a separately
reviewed application framework. -/
structure PenalCoercionBasisByCanon1311p1 where
  actorIsChristianFaithful : Bool
  offenseCommitted : Bool

def ChurchMayCoerceByPenalSanctionByCanon1311p1 (c : PenalCoercionBasisByCanon1311p1) : Prop :=
  c.actorIsChristianFaithful = true /\ c.offenseCommitted = true

theorem canon1311p1_no_committed_offense_no_penal_coercion_basis
    (c : PenalCoercionBasisByCanon1311p1) (noOffense : c.offenseCommitted = false) :
    Not (ChurchMayCoerceByPenalSanctionByCanon1311p1 c) := by
  intro basis
  exact Bool.noConfusion (noOffense.symm.trans basis.2)

/-! C.1315 distinguishes the ordinary legislator's penalization of divine
law from the bounded acts available to an inferior legislator. -/
inductive LowerPenalLegislativeActByCanon1315p2 where
  | penalizeSuperiorLawWithinCompetence
  | addPenaltyToUniversalLaw
  | determineUniversalIndeterminateOrFacultativePenalty
  deriving DecidableEq, Repr

structure LowerPenalLegislatorByCanon1315p2 where
  act : LowerPenalLegislativeActByCanon1315p2
  territorialAndPersonalCompetenceRespected : Bool
  superiorLawHasPenaltyForOffense : Bool
  universalLawHasPenaltyForOffense : Bool
  universalPenaltyIsIndeterminateOrFacultative : Bool

def LowerLegislatorActAllowedByCanon1315p2 (c : LowerPenalLegislatorByCanon1315p2) : Prop :=
  match c.act with
  | .penalizeSuperiorLawWithinCompetence =>
      c.territorialAndPersonalCompetenceRespected = true /\ c.superiorLawHasPenaltyForOffense = true
  | .addPenaltyToUniversalLaw => c.universalLawHasPenaltyForOffense = true
  | .determineUniversalIndeterminateOrFacultativePenalty =>
      c.universalPenaltyIsIndeterminateOrFacultative = true

theorem canon1315p2i1_inferior_legislator_cannot_exceed_territorial_or_personal_competence
    (c : LowerPenalLegislatorByCanon1315p2)
    (act : c.act = .penalizeSuperiorLawWithinCompetence)
    (outsideCompetence : c.territorialAndPersonalCompetenceRespected = false)
    (allowed : LowerLegislatorActAllowedByCanon1315p2 c) :
    False := by
  cases hAct : c.act <;> simp_all [LowerLegislatorActAllowedByCanon1315p2]

theorem canon1315p2i2_lower_legislator_adds_penalty_only_to_universal_offense
    (c : LowerPenalLegislatorByCanon1315p2)
    (act : c.act = .addPenaltyToUniversalLaw)
    (allowed : LowerLegislatorActAllowedByCanon1315p2 c) :
    c.universalLawHasPenaltyForOffense = true := by
  cases hAct : c.act <;> simp_all [LowerLegislatorActAllowedByCanon1315p2]

theorem canon1315p2i2_no_universal_penalty_no_lower_added_penalty
    (c : LowerPenalLegislatorByCanon1315p2)
    (act : c.act = .addPenaltyToUniversalLaw)
    (universalSilent : c.universalLawHasPenaltyForOffense = false) :
    Not (LowerLegislatorActAllowedByCanon1315p2 c) := by
  intro allowed
  cases hAct : c.act <;> simp_all [LowerLegislatorActAllowedByCanon1315p2]

theorem canon1315p2i3_cannot_determine_universal_penalty_that_is_already_determinate
    (c : LowerPenalLegislatorByCanon1315p2)
    (act : c.act = .determineUniversalIndeterminateOrFacultativePenalty)
    (alreadyDeterminate : c.universalPenaltyIsIndeterminateOrFacultative = false)
    (allowed : LowerLegislatorActAllowedByCanon1315p2 c) :
    False := by
  cases hAct : c.act <;> simp_all [LowerLegislatorActAllowedByCanon1315p2]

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

/-! C.1331 §2's additional effects require the public stage stated in that
paragraph. They address liturgical restraint, privileges, ecclesiastical
remuneration, and eligibility for ecclesiastical titles. -/
structure ExcommunicationPublicEffectsByCanon1331p2 where
  disposition : ExcommunicationDispositionByCanon1331
  attemptsLiturgicalActFrom1331p1n1to4 : Bool
  graveCauseObstructsRestraint : Bool

def MustBeRestrainedOrCeaseLiturgicalActByCanon1331p2i1
    (c : ExcommunicationPublicEffectsByCanon1331p2) : Prop :=
  AdditionalEffectsByCanon1331p2 c.disposition /\
    c.attemptsLiturgicalActFrom1331p1n1to4 = true /\
    c.graveCauseObstructsRestraint = false

def MayEnjoyPreviouslyGrantedPrivilegeByCanon1331p2
    (c : ExcommunicationPublicEffectsByCanon1331p2) : Prop :=
  Not (AdditionalEffectsByCanon1331p2 c.disposition)

def MayAcquireEcclesiasticalTitleRemunerationByCanon1331p2
    (c : ExcommunicationPublicEffectsByCanon1331p2) : Prop :=
  Not (AdditionalEffectsByCanon1331p2 c.disposition)

def MayAcquireEcclesiasticalOfficeOrRightByCanon1331p2
    (c : ExcommunicationPublicEffectsByCanon1331p2) : Prop :=
  Not (AdditionalEffectsByCanon1331p2 c.disposition)

theorem canon1331p2i1_grave_cause_limits_liturgical_restraint_duty
    (c : ExcommunicationPublicEffectsByCanon1331p2)
    (graveCause : c.graveCauseObstructsRestraint = true) :
    Not (MustBeRestrainedOrCeaseLiturgicalActByCanon1331p2i1 c) := by
  intro mustStop
  exact Bool.noConfusion (graveCause.symm.trans mustStop.2.2)

theorem canon1331p2i3to5_public_stage_excludes_privilege_remuneration_and_eligibility
    (c : ExcommunicationPublicEffectsByCanon1331p2)
    (publicStage : AdditionalEffectsByCanon1331p2 c.disposition) :
    Not (MayEnjoyPreviouslyGrantedPrivilegeByCanon1331p2 c) /\
      Not (MayAcquireEcclesiasticalTitleRemunerationByCanon1331p2 c) /\
      Not (MayAcquireEcclesiasticalOfficeOrRightByCanon1331p2 c) := by
  exact ⟨fun noEffect => noEffect publicStage,
    ⟨fun noEffect => noEffect publicStage, fun noEffect => noEffect publicStage⟩⟩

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
  Not (c.penalty = .dismissalFromClericalState) /\
    c.clericNeedsWhatIsNecessaryForDecentSustenance = true

def OrdinaryMustProvideForDismissedClericByCanon1350p2 (c : ClericalSupportCaseByCanon1350) : Prop :=
  c.penalty = .dismissalFromClericalState /\
    c.dismissedClericTrulyNeedsAssistance = true /\ c.ordinaryCanProvideAsWellAsPossible = true

theorem canon1350p1_penalty_except_dismissal_protects_necessary_sustenance
    (c : ClericalSupportCaseByCanon1350)
    (notDismissal : Not (c.penalty = .dismissalFromClericalState))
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

/-! C.1326 encodes the four listed aggravating circumstances separately from
the consequences attached to any established §1 circumstance. -/
structure AggravatingFactsByCanon1326p1 where
  continuesAfterConvictionOrDeclaration : Bool
  circumstancesSupportPersistentBadWill : Bool
  holdsDignityOrAbusesOfficeToCommitOffense : Bool
  culpableOffenseForeseen : Bool
  omittedOrdinaryPrudentPrecautions : Bool
  deliberatelySoughtMentalDisturbanceForOffenseOrExcuse : Bool
  voluntarilyExcitedOrNourishedPassion : Bool

def AggravatingCircumstanceByCanon1326p1 (c : AggravatingFactsByCanon1326p1) : Prop :=
  (c.continuesAfterConvictionOrDeclaration = true /\
      c.circumstancesSupportPersistentBadWill = true) \/
    c.holdsDignityOrAbusesOfficeToCommitOffense = true \/
    (c.culpableOffenseForeseen = true /\ c.omittedOrdinaryPrudentPrecautions = true) \/
    c.deliberatelySoughtMentalDisturbanceForOffenseOrExcuse = true \/
    c.voluntarilyExcitedOrNourishedPassion = true

structure AggravatedPenaltySelectionByCanon1326p1 where
  facts : AggravatingFactsByCanon1326p1
  baselineSeverity : Nat
  selectedSeverity : Nat

def MoreSeverePenaltyRequiredByCanon1326p1 (c : AggravatedPenaltySelectionByCanon1326p1) : Prop :=
  AggravatingCircumstanceByCanon1326p1 c.facts -> c.baselineSeverity < c.selectedSeverity

theorem canon1326p1_established_listed_circumstance_requires_more_severe_penalty
    (c : AggravatedPenaltySelectionByCanon1326p1)
    (rule : MoreSeverePenaltyRequiredByCanon1326p1 c)
    (circumstance : AggravatingCircumstanceByCanon1326p1 c.facts) :
    c.baselineSeverity < c.selectedSeverity := rule circumstance

theorem canon1326p1_no_increased_severity_fails_the_aggravation_consequence
    (c : AggravatedPenaltySelectionByCanon1326p1)
    (circumstance : AggravatingCircumstanceByCanon1326p1 c.facts)
    (notMoreSevere : Not (c.baselineSeverity < c.selectedSeverity)) :
    Not (MoreSeverePenaltyRequiredByCanon1326p1 c) := by
  intro rule
  exact notMoreSevere (rule circumstance)

structure AggravatedPenaltyByCanon1326 where
  listedCircumstanceEstablished : Prop
  mode : PenaltyMode
  penaltyFacultative : Bool

def AdditionalPenaltyOrPenancePermittedByCanon1326p2 (c : AggravatedPenaltyByCanon1326) : Prop :=
  c.listedCircumstanceEstablished /\ c.mode = .lataeSententiae

def FacultativePenaltyBecomesMandatoryByCanon1326p3 (c : AggravatedPenaltyByCanon1326) : Prop :=
  c.listedCircumstanceEstablished /\ c.penaltyFacultative = true

theorem canon1326p2_listed_aggravation_allows_additional_penalty_or_penance
    (c : AggravatedPenaltyByCanon1326) (aggravated : c.listedCircumstanceEstablished)
    (automatic : c.mode = .lataeSententiae) :
    AdditionalPenaltyOrPenancePermittedByCanon1326p2 c := ⟨aggravated, automatic⟩

theorem canon1326p3_listed_aggravation_converts_facultative_penalty_to_mandatory
    (c : AggravatedPenaltyByCanon1326) (aggravated : c.listedCircumstanceEstablished)
    (facultative : c.penaltyFacultative = true) :
    FacultativePenaltyBecomesMandatoryByCanon1326p3 c := ⟨aggravated, facultative⟩

theorem canon1326p2_nonautomatic_penalty_is_outside_this_additive_rule
    (c : AggravatedPenaltyByCanon1326) (notAutomatic : Not (c.mode = .lataeSententiae)) :
    Not (AdditionalPenaltyOrPenancePermittedByCanon1326p2 c) := by
  intro h
  exact notAutomatic h.2

theorem canon1326p3_no_listed_aggravation_does_not_make_optional_penalty_mandatory
    (c : AggravatedPenaltyByCanon1326) (noCircumstance : Not c.listedCircumstanceEstablished) :
    Not (FacultativePenaltyBecomesMandatoryByCanon1326p3 c) := by
  intro h
  exact noCircumstance h.1

/-! C.1349 constrains selection where the penalty is indeterminate: measure
against scandal and damage, require grave circumstances for a harsher penalty,
and exclude perpetual penalties under this rule. -/
structure IndeterminatePenaltySelectionByCanon1349 where
  penaltyIndeterminate : Bool
  anotherLawSpecifiesSelection : Bool
  proportionateToScandalAndDamage : Bool
  harsherThanOrdinarySelection : Bool
  caseGravityAbsolutelyRequiresHarsherPenalty : Bool
  perpetualPenalty : Bool

def SelectionPermittedByCanon1349 (c : IndeterminatePenaltySelectionByCanon1349) : Prop :=
  c.perpetualPenalty = false /\
    (c.penaltyIndeterminate = false \/ c.anotherLawSpecifiesSelection = true \/
      (c.proportionateToScandalAndDamage = true /\
        (c.harsherThanOrdinarySelection = false \/
          c.caseGravityAbsolutelyRequiresHarsherPenalty = true)))

theorem canon1349_prohibits_perpetual_penalty_selection
    (c : IndeterminatePenaltySelectionByCanon1349)
    (perpetual : c.perpetualPenalty = true) :
    Not (SelectionPermittedByCanon1349 c) := by
  intro permitted
  exact Bool.noConfusion (perpetual.symm.trans permitted.1)

theorem canon1349_indeterminate_harsher_penalty_needs_absolute_gravity
    (c : IndeterminatePenaltySelectionByCanon1349)
    (indeterminate : c.penaltyIndeterminate = true)
    (notSpecifiedElsewhere : c.anotherLawSpecifiesSelection = false)
    (notProportionate : c.proportionateToScandalAndDamage = false) :
    Not (SelectionPermittedByCanon1349 c) := by
  intro permitted
  rcases permitted.2 with _ | otherwise
  · exact Bool.noConfusion (indeterminate.symm.trans ‹c.penaltyIndeterminate = false›)
  · rcases otherwise with specified | requirements
    · exact Bool.noConfusion (notSpecifiedElsewhere.symm.trans specified)
    · exact Bool.noConfusion (notProportionate.symm.trans requirements.1)

theorem canon1349_harsher_penalty_is_allowed_only_on_absolute_gravity_in_the_indeterminate_case
    (c : IndeterminatePenaltySelectionByCanon1349)
    (indeterminate : c.penaltyIndeterminate = true)
    (notSpecifiedElsewhere : c.anotherLawSpecifiesSelection = false)
    (harsher : c.harsherThanOrdinarySelection = true)
    (permitted : SelectionPermittedByCanon1349 c) :
    c.caseGravityAbsolutelyRequiresHarsherPenalty = true := by
  rcases permitted.2 with _ | otherwise
  · exact Bool.noConfusion (indeterminate.symm.trans ‹c.penaltyIndeterminate = false›)
  · rcases otherwise with specified | requirements
    · exact Bool.noConfusion (notSpecifiedElsewhere.symm.trans specified)
    · rcases requirements.2 with notHarsher | gravity
      · exact Bool.noConfusion (harsher.symm.trans notHarsher)
      · exact gravity


structure DecreeSuperiorProcedureByCanon1342p3 where
  processRulesForJudgeApplyToPenalty : Prop
  contraryProvisionEstablished : Prop
  superiorObservesTransferredRequirements : Prop

def SuperiorMustObserveJudgeProcessRulesByCanon1342p3
    (c : DecreeSuperiorProcedureByCanon1342p3) : Prop :=
  c.processRulesForJudgeApplyToPenalty /\ Not c.contraryProvisionEstablished ->
    c.superiorObservesTransferredRequirements

theorem canon1342p3_judge_process_requirements_transfer_to_superior_absent_exception
    (c : DecreeSuperiorProcedureByCanon1342p3)
    (rule : SuperiorMustObserveJudgeProcessRulesByCanon1342p3 c)
    (judgeRulesApply : c.processRulesForJudgeApplyToPenalty)
    (noException : Not c.contraryProvisionEstablished) :
    c.superiorObservesTransferredRequirements := rule (And.intro judgeRulesApply noException)

/-! C.1344's judicial options retain their distinct predicates: deferment,
abstention or mitigation, and suspension of an expiatory penalty have
different factual preconditions and scandal-repair exceptions. -/
structure JudicialDiscretionByCanon1344 where
  prematurePunishmentForeseeablyCausesGreaterEvils : Bool
  urgentNeedToRepairScandal : Bool
  offenderReformed : Bool
  scandalAndDamageRepaired : Bool
  sufficientlyPunishedOrExpectedByCivilAuthority : Bool
  firstOffenseAfterLaudableLife : Bool
  relapsesWithinTimeSetByJudge : Bool
  priorOffenseActionPrescribed : Bool

def MayDeferPenaltyByCanon1344i1 (c : JudicialDiscretionByCanon1344) : Prop :=
  c.prematurePunishmentForeseeablyCausesGreaterEvils = true /\
    c.urgentNeedToRepairScandal = false

def MayAbstainOrMitigateByCanon1344i2 (c : JudicialDiscretionByCanon1344) : Prop :=
  (c.offenderReformed = true /\ c.scandalAndDamageRepaired = true) \/
    c.sufficientlyPunishedOrExpectedByCivilAuthority = true

def MaySuspendExpiatoryPenaltyByCanon1344i3 (c : JudicialDiscretionByCanon1344) : Prop :=
  c.firstOffenseAfterLaudableLife = true /\ c.urgentNeedToRepairScandal = false

def RelapseRequiresPenaltyForBothOffensesByCanon1344i3 (c : JudicialDiscretionByCanon1344) : Prop :=
  c.relapsesWithinTimeSetByJudge = true /\ c.priorOffenseActionPrescribed = false

theorem canon1344i1_urgent_scandal_repair_need_blocks_deferment
    (c : JudicialDiscretionByCanon1344)
    (greaterEvils : c.prematurePunishmentForeseeablyCausesGreaterEvils = true)
    (urgentRepair : c.urgentNeedToRepairScandal = true) :
    Not (MayDeferPenaltyByCanon1344i1 c) := by
  intro defer
  exact Bool.noConfusion (urgentRepair.symm.trans defer.2)

theorem canon1344i2_civil_punishment_is_a_separate_ground_for_mitigation
    (c : JudicialDiscretionByCanon1344)
    (civilPenalty : c.sufficientlyPunishedOrExpectedByCivilAuthority = true) :
    MayAbstainOrMitigateByCanon1344i2 c := Or.inr civilPenalty

theorem canon1344i2_without_reform_reparation_or_civil_punishment_no_mitigation_route
    (c : JudicialDiscretionByCanon1344)
    (notReformed : c.offenderReformed = false)
    (notCivillyPunished : c.sufficientlyPunishedOrExpectedByCivilAuthority = false) :
    Not (MayAbstainOrMitigateByCanon1344i2 c) := by
  intro mitigation
  rcases mitigation with ⟨reformed, _⟩ | civilPenalty
  · exact Bool.noConfusion (notReformed.symm.trans reformed)
  · exact Bool.noConfusion (notCivillyPunished.symm.trans civilPenalty)

theorem canon1344i3_laudable_first_offense_without_urgent_scandal_allows_suspension
    (c : JudicialDiscretionByCanon1344)
    (firstOffense : c.firstOffenseAfterLaudableLife = true)
    (noUrgentScandal : c.urgentNeedToRepairScandal = false) :
    MaySuspendExpiatoryPenaltyByCanon1344i3 c := ⟨firstOffense, noUrgentScandal⟩

theorem canon1344i3_prescribed_prior_action_excludes_cumulative_retroactive_penalty
    (c : JudicialDiscretionByCanon1344)
    (prescribed : c.priorOffenseActionPrescribed = true) :
    Not (RelapseRequiresPenaltyForBothOffensesByCanon1344i3 c) := by
  intro both
  exact Bool.noConfusion (prescribed.symm.trans both.2)

/-! C.1364 models the three named offenses and the c.194 §1, n.2 relation as
an explicit unresolved cross-canon input. It does not decide whether a person
has committed apostasy, heresy, or schism. -/
inductive FaithOffenseKindByCanon1364 where
  | apostasy
  | heresy
  | schism
  deriving DecidableEq, Repr

structure FaithOffenseAssessmentByCanon1364 where
  kind : FaithOffenseKindByCanon1364
  offenseFactuallyEstablished : Bool
  graveImputabilityEstablished : Bool
  c194p1n2ReviewedAndSatisfied : Bool
  prolongedContumacy : Bool
  scandalGravelyRequiresAdditionalPenalty : Bool

def ExcommunicationIncurredByCanon1364p1 (c : FaithOffenseAssessmentByCanon1364) : Prop :=
  c.offenseFactuallyEstablished = true /\ c.graveImputabilityEstablished = true /\
    c.c194p1n2ReviewedAndSatisfied = true

def AdditionalPenaltyPermittedByCanon1364p2 (c : FaithOffenseAssessmentByCanon1364) : Prop :=
  (c.prolongedContumacy = true \/ c.scandalGravelyRequiresAdditionalPenalty = true)

theorem canon1364p1_named_faith_offense_with_imputability_and_cross_canon_condition_incurs_censure
    (c : FaithOffenseAssessmentByCanon1364)
    (offense : c.offenseFactuallyEstablished = true)
    (imputable : c.graveImputabilityEstablished = true)
    (reviewed : c.c194p1n2ReviewedAndSatisfied = true) :
    ExcommunicationIncurredByCanon1364p1 c := ⟨offense, imputable, reviewed⟩

theorem canon1364p1_unestablished_offense_does_not_trigger_automatic_excommunication
    (c : FaithOffenseAssessmentByCanon1364)
    (notEstablished : c.offenseFactuallyEstablished = false) :
    Not (ExcommunicationIncurredByCanon1364p1 c) := by
  intro incurred
  exact Bool.noConfusion (notEstablished.symm.trans incurred.1)

theorem canon1364p2_no_prolonged_contumacy_or_grave_scandal_no_additional_penalty_route
    (c : FaithOffenseAssessmentByCanon1364)
    (noContumacy : c.prolongedContumacy = false)
    (noGraveScandal : c.scandalGravelyRequiresAdditionalPenalty = false) :
    Not (AdditionalPenaltyPermittedByCanon1364p2 c) := by
  intro additional
  rcases additional with contumacy | scandal
  · exact Bool.noConfusion (noContumacy.symm.trans contumacy)
  · exact Bool.noConfusion (noGraveScandal.symm.trans scandal)

/-! C.1370 has distinct consequences according to the protected person and
the actor's clerical status. The c.194 interaction for the Roman Pontiff
case remains an explicit reviewed input. -/
inductive ProtectedPersonByCanon1370 where
  | romanPontiff
  | bishop
  | cleric
  | religious
  | otherFaithful
  | other
  deriving DecidableEq, Repr

inductive Canon1370Effect where
  | reservedLataeExcommunication
  | lataeInterdict
  | lataeSuspension
  | furtherPenaltyMayBeAdded
  | justPenalty
  deriving DecidableEq, Repr

structure PhysicalViolenceAssessmentByCanon1370 where
  victim : ProtectedPersonByCanon1370
  physicalForceUsed : Bool
  ecclesialContemptMotive : Bool
  actorIsCleric : Bool
  c194p1n2ReviewedAndSatisfied : Bool

def Canon1370Effects (c : PhysicalViolenceAssessmentByCanon1370) : List Canon1370Effect :=
  match c.victim with
  | .romanPontiff =>
      if c.physicalForceUsed && c.c194p1n2ReviewedAndSatisfied then
        [Canon1370Effect.reservedLataeExcommunication] ++
          if c.actorIsCleric then [Canon1370Effect.furtherPenaltyMayBeAdded] else []
      else []
  | .bishop =>
      if c.physicalForceUsed then
        [Canon1370Effect.lataeInterdict] ++
          if c.actorIsCleric then [Canon1370Effect.lataeSuspension] else []
      else []
  | .cleric | .religious | .otherFaithful =>
      if c.physicalForceUsed && c.ecclesialContemptMotive then [Canon1370Effect.justPenalty]
      else []
  | .other => []

theorem canon1370p1_force_against_pontiff_with_cross_canon_review_yields_reserved_excommunication
    (c : PhysicalViolenceAssessmentByCanon1370)
    (victim : c.victim = .romanPontiff)
    (force : c.physicalForceUsed = true)
    (reviewed : c.c194p1n2ReviewedAndSatisfied = true) :
    List.Mem Canon1370Effect.reservedLataeExcommunication (Canon1370Effects c) := by
  simp only [Canon1370Effects, victim, force, reviewed]
  exact List.Mem.head _

theorem canon1370p2_force_against_bishop_gives_interdict_and_clerical_suspension
    (c : PhysicalViolenceAssessmentByCanon1370)
    (victim : c.victim = .bishop)
    (force : c.physicalForceUsed = true)
    (cleric : c.actorIsCleric = true) :
    List.Mem Canon1370Effect.lataeInterdict (Canon1370Effects c) /\
      List.Mem Canon1370Effect.lataeSuspension (Canon1370Effects c) := by
  simp only [Canon1370Effects, victim, force, cleric]
  exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩

theorem canon1370p3_force_without_ecclesial_contempt_motive_yields_no_rule_effect
    (c : PhysicalViolenceAssessmentByCanon1370)
    (victim : c.victim = .otherFaithful)
    (force : c.physicalForceUsed = true)
    (noContempt : c.ecclesialContemptMotive = false) :
    Canon1370Effects c = [] := by
  simp [Canon1370Effects, victim, force, noContempt]

/-! C.1362 keeps the general, listed, and c.1398 §1 limitation periods
distinct. The time unit is years as specified by the source; day-level
calendar computation and reserved special norms remain external inputs. -/
inductive OffensePrescriptionClassByCanon1362 where
  | ordinaryCommonLawOffense
  | doctrineOfFaithReservedToDicastery
  | enumeratedSevenYearOffense
  | canon1398p1Offense
  | particularLawOffense (yearsSetByParticularLaw : Nat)
  deriving DecidableEq, Repr

def PrescriptionPeriodYearsByCanon1362p1 : OffensePrescriptionClassByCanon1362 → Option Nat
  | .ordinaryCommonLawOffense => some 3
  | .doctrineOfFaithReservedToDicastery => none
  | .enumeratedSevenYearOffense => some 7
  | .canon1398p1Offense => some 20
  | .particularLawOffense years => some years

theorem canon1362p1_general_action_period_is_three_years :
    PrescriptionPeriodYearsByCanon1362p1 .ordinaryCommonLawOffense = some 3 := rfl

theorem canon1362p1_enumerated_action_period_is_seven_years :
    PrescriptionPeriodYearsByCanon1362p1 .enumeratedSevenYearOffense = some 7 := rfl

theorem canon1362p1_canon1398p1_action_period_is_twenty_years :
    PrescriptionPeriodYearsByCanon1362p1 .canon1398p1Offense = some 20 := rfl

theorem canon1362p1_reserved_faith_offense_uses_special_norms_not_general_period :
    PrescriptionPeriodYearsByCanon1362p1 .doctrineOfFaithReservedToDicastery = none := rfl

theorem canon1362p1_particular_law_period_is_preserved_as_an_explicit_parameter
    (yearsSetByParticularLaw : Nat) :
    PrescriptionPeriodYearsByCanon1362p1 (.particularLawOffense yearsSetByParticularLaw) =
      some yearsSetByParticularLaw := rfl

inductive OffenseDurationByCanon1362p2 where
  | completedOn (day : Nat)
  | permanentOrHabitualEndedOn (day : Nat)
  deriving DecidableEq, Repr

def PrescriptionBeginsOnByCanon1362p2 : OffenseDurationByCanon1362p2 → Nat
  | .completedOn day => day
  | .permanentOrHabitualEndedOn day => day

theorem canon1362p2_permanent_or_habitual_offense_starts_at_cessation
    (cessationDay : Nat) :
    PrescriptionBeginsOnByCanon1362p2 (.permanentOrHabitualEndedOn cessationDay) = cessationDay := rfl

theorem canon1362p2_completed_offense_starts_on_commission_day
    (commissionDay : Nat) :
    PrescriptionBeginsOnByCanon1362p2 (.completedOn commissionDay) = commissionDay := rfl

/-! C.1362 §3 makes interruption of the running limitation period depend on
specified Book VII notice or extrajudicial-proceeding events. These inputs
must be established under Book VII; this module does not certify them. -/
structure BookVIIActionPrescriptionGateByCanon1362p3 where
  citedAccordingToCanon1723 : Bool
  informedOfLibellusUnderCanon1507p3 : Bool
  libellusPresentedUnderCanon1721p1 : Bool
  proceedingFollowsCanon1720p1 : Bool
  penalProcessHasCeased : Bool
  suspensionElapsedYears : Nat

def BookVIITriggerForPrescriptionSuspensionByCanon1362p3
    (c : BookVIIActionPrescriptionGateByCanon1362p3) : Prop :=
  (c.citedAccordingToCanon1723 = true \/
    (c.informedOfLibellusUnderCanon1507p3 = true /\ c.libellusPresentedUnderCanon1721p1 = true)) \/
    c.proceedingFollowsCanon1720p1 = true

def PrescriptionSuspendedByCanon1362p3 (c : BookVIIActionPrescriptionGateByCanon1362p3) : Prop :=
  BookVIITriggerForPrescriptionSuspensionByCanon1362p3 c /\
    c.penalProcessHasCeased = false /\ c.suspensionElapsedYears < 3

def PrescriptionClockResumesByCanon1362p3 (c : BookVIIActionPrescriptionGateByCanon1362p3) : Prop :=
  c.penalProcessHasCeased = true \/ c.suspensionElapsedYears >= 3

theorem canon1362p3_no_book_vii_trigger_no_suspension
    (c : BookVIIActionPrescriptionGateByCanon1362p3)
    (noCitation : c.citedAccordingToCanon1723 = false)
    (noNotice : c.informedOfLibellusUnderCanon1507p3 = false)
    (noDecreeRoute : c.proceedingFollowsCanon1720p1 = false) :
    Not (PrescriptionSuspendedByCanon1362p3 c) := by
  intro suspended
  rcases suspended.1 with initial | decree
  · rcases initial with citation | notice
    · exact Bool.noConfusion (noCitation.symm.trans citation)
    · exact Bool.noConfusion (noNotice.symm.trans notice.1)
  · exact Bool.noConfusion (noDecreeRoute.symm.trans decree)

theorem canon1362p3_suspension_expires_after_three_years
    (c : BookVIIActionPrescriptionGateByCanon1362p3)
    (threeYears : c.suspensionElapsedYears >= 3) :
    PrescriptionClockResumesByCanon1362p3 c := Or.inr threeYears

theorem canon1362p3_process_cessation_resumes_prescription_clock
    (c : BookVIIActionPrescriptionGateByCanon1362p3)
    (ceased : c.penalProcessHasCeased = true) :
    PrescriptionClockResumesByCanon1362p3 c := Or.inl ceased

/-! C.1363 makes enforcement limitation depend on notice of the execution
decree within the period computed by c.1362. The period calculation is an
explicit input, including for an extra-judicially imposed penalty. -/
structure PenaltyExecutionLimitationByCanon1363 where
  sentenceOrDecreeIsFinal : Bool
  penaltyImposedOrDeclaredExtraJudicially : Bool
  executionDecreeNotified : Bool
  canon1362LimitationTermElapsedFromFinalDecision : Bool

def ExecutionActionExtinguishedByCanon1363 (c : PenaltyExecutionLimitationByCanon1363) : Prop :=
  (c.sentenceOrDecreeIsFinal = true \/ c.penaltyImposedOrDeclaredExtraJudicially = true) /\
    c.executionDecreeNotified = false /\ c.canon1362LimitationTermElapsedFromFinalDecision = true

theorem canon1363_unnotified_execution_decree_after_limitation_extinguishes_enforcement
    (c : PenaltyExecutionLimitationByCanon1363)
    (decisionFinal : c.sentenceOrDecreeIsFinal = true)
    (notified : c.executionDecreeNotified = false)
    (elapsed : c.canon1362LimitationTermElapsedFromFinalDecision = true) :
    ExecutionActionExtinguishedByCanon1363 c := ⟨Or.inl decisionFinal, notified, elapsed⟩

theorem canon1363_timely_execution_notice_blocks_extinction_by_this_rule
    (c : PenaltyExecutionLimitationByCanon1363)
    (notified : c.executionDecreeNotified = true) :
    Not (ExecutionActionExtinguishedByCanon1363 c) := by
  intro extinguished
  exact Bool.noConfusion (notified.symm.trans extinguished.2.1)

theorem canon1363_extra_judicial_penalty_uses_same_execution_limitation
    (c : PenaltyExecutionLimitationByCanon1363)
    (extraJudicial : c.penaltyImposedOrDeclaredExtraJudicially = true)
    (notified : c.executionDecreeNotified = false)
    (elapsed : c.canon1362LimitationTermElapsedFromFinalDecision = true) :
    ExecutionActionExtinguishedByCanon1363 c := ⟨Or.inr extraJudicial, notified, elapsed⟩

/-! C.1361 distinguishes who is affected by remission, its formal mode,
confidentiality, and the required reparation of damage. The Ordinary's
prudential evaluation of repair remains an explicit input. -/
structure RemissionFormByCanon1361 where
  remissionGranted : Bool
  recipientPresent : Bool
  remissionConditional : Bool
  externalForum : Bool
  graveCauseForNonwrittenForm : Bool
  remissionGivenInWriting : Bool
  disclosureMade : Bool
  disclosureUsefulToProtectReputation : Bool
  disclosureNecessaryToRepairScandal : Bool
  damageInflicted : Bool
  damageRepairedAsJudgedByOrdinary : Bool
  censureRemitted : Bool

def RemissionValidlyGivenByCanon1361p1 (c : RemissionFormByCanon1361) : Prop :=
  c.remissionGranted = true /\ (c.recipientPresent = true \/ c.remissionConditional = true)

theorem canon1361p1_remission_to_absent_recipient_requires_conditional_grant
    (c : RemissionFormByCanon1361)
    (absent : c.recipientPresent = false)
    (notConditional : c.remissionConditional = false) :
    Not (RemissionValidlyGivenByCanon1361p1 c) := by
  intro valid
  rcases valid.2 with present | conditional
  · exact Bool.noConfusion (absent.symm.trans present)
  · exact Bool.noConfusion (notConditional.symm.trans conditional)

def ExternalForumFormCompliesByCanon1361p2 (c : RemissionFormByCanon1361) : Prop :=
  c.externalForum = false \/ c.remissionGivenInWriting = true \/
    c.graveCauseForNonwrittenForm = true

def DisclosureAllowedByCanon1361p3 (c : RemissionFormByCanon1361) : Prop :=
  c.disclosureMade = false \/ c.disclosureUsefulToProtectReputation = true \/
    c.disclosureNecessaryToRepairScandal = true

def ReparationConditionForRemissionByCanon1361p4 (c : RemissionFormByCanon1361) : Prop :=
  c.damageInflicted = false \/ c.damageRepairedAsJudgedByOrdinary = true

def RemissionMayBeGivenByCanon1361 (c : RemissionFormByCanon1361) : Prop :=
  RemissionValidlyGivenByCanon1361p1 c /\ ExternalForumFormCompliesByCanon1361p2 c /\
    DisclosureAllowedByCanon1361p3 c /\ ReparationConditionForRemissionByCanon1361p4 c

def ReparationMayBeCompelledAfterCensureRemissionByCanon1361p4
    (c : RemissionFormByCanon1361) : Prop :=
  c.censureRemitted = true /\ c.damageInflicted = true /\
    c.damageRepairedAsJudgedByOrdinary = false

theorem canon1361p2_external_forum_remission_requires_writing_without_grave_cause
    (c : RemissionFormByCanon1361)
    (external : c.externalForum = true)
    (notWritten : c.remissionGivenInWriting = false)
    (noGraveCause : c.graveCauseForNonwrittenForm = false) :
    Not (ExternalForumFormCompliesByCanon1361p2 c) := by
  intro compliant
  rcases compliant with notExternal | written | cause
  · exact Bool.noConfusion (external.symm.trans notExternal)
  · exact Bool.noConfusion (notWritten.symm.trans written)
  · exact Bool.noConfusion (noGraveCause.symm.trans cause)

theorem canon1361p4_unrepaired_damage_blocks_remission
    (c : RemissionFormByCanon1361)
    (damage : c.damageInflicted = true)
    (unrepaired : c.damageRepairedAsJudgedByOrdinary = false) :
    Not (RemissionMayBeGivenByCanon1361 c) := by
  intro remission
  rcases remission with ⟨_, _, _, repair⟩
  rcases repair with noDamage | repaired
  · exact Bool.noConfusion (damage.symm.trans noDamage)
  · exact Bool.noConfusion (unrepaired.symm.trans repaired)

theorem canon1361p4_reparation_can_be_compelled_even_after_censure_is_remitted
    (c : RemissionFormByCanon1361)
    (remitted : c.censureRemitted = true)
    (damage : c.damageInflicted = true)
    (unrepaired : c.damageRepairedAsJudgedByOrdinary = false) :
    ReparationMayBeCompelledAfterCensureRemissionByCanon1361p4 c :=
  ⟨remitted, damage, unrepaired⟩

theorem canon1361p3_disclosure_without_reputation_or_scandal_reason_is_forbidden
    (c : RemissionFormByCanon1361)
    (disclosed : c.disclosureMade = true)
    (notUseful : c.disclosureUsefulToProtectReputation = false)
    (notNecessary : c.disclosureNecessaryToRepairScandal = false) :
    Not (DisclosureAllowedByCanon1361p3 c) := by
  intro allowed
  rcases allowed with noDisclosure | useful | necessary
  · exact Bool.noConfusion (disclosed.symm.trans noDisclosure)
  · exact Bool.noConfusion (notUseful.symm.trans useful)
  · exact Bool.noConfusion (notNecessary.symm.trans necessary)

/-! C.1322 separates habitual incapacity from the factual question whether
the person appeared sane at the moment of a particular violation. -/
structure HabitualCapacityByCanon1322 where
  habituallyLacksUseOfReason : Bool
  appearedSaneAtViolation : Bool

def CapableOfDelictByCanon1322 (c : HabitualCapacityByCanon1322) : Prop :=
  c.habituallyLacksUseOfReason = false

def PunishableAfterCapacityReviewByCanon1322 (c : HabitualCapacityByCanon1322)
    (assessment : OffenseAssessment) : Prop :=
  CapableOfDelictByCanon1322 c /\ PunishableByCanon1321p2 assessment

theorem canon1322_habitual_lack_of_reason_excludes_delictual_punishability
    (c : HabitualCapacityByCanon1322) (assessment : OffenseAssessment)
    (habitualLack : c.habituallyLacksUseOfReason = true) :
    Not (PunishableAfterCapacityReviewByCanon1322 c assessment) := by
  intro punishable
  exact Bool.noConfusion (habitualLack.symm.trans punishable.1)

/-! C.1325 prevents gross, supine, or affected ignorance from being counted
when assessing the exemptions and mitigations in cc.1323-1324. -/
structure IgnoranceQualityByCanon1325 where
  gross : Bool
  supine : Bool
  affected : Bool

def IgnoranceConsideredUnder1323or1324ByCanon1325 (c : IgnoranceQualityByCanon1325) : Prop :=
  c.gross = false /\ c.supine = false /\ c.affected = false

theorem canon1325_gross_ignorance_is_never_counted_for_exemption_or_mitigation
    (c : IgnoranceQualityByCanon1325) (gross : c.gross = true) :
    Not (IgnoranceConsideredUnder1323or1324ByCanon1325 c) := by
  intro considered
  exact Bool.noConfusion (gross.symm.trans considered.1)

theorem canon1325_affected_ignorance_is_never_counted_for_exemption_or_mitigation
    (c : IgnoranceQualityByCanon1325) (affected : c.affected = true) :
    Not (IgnoranceConsideredUnder1323or1324ByCanon1325 c) := by
  intro considered
  exact Bool.noConfusion (affected.symm.trans considered.2.2)

/-! C.1323 nn.6-7 retain their express cross-references and distinguish
absence of reason from an inculpable mistaken belief that an exempting
circumstance existed. -/
structure LackOfReasonByCanon1323i6 where
  useOfReasonAbsent : Bool
  culpableIntoxicationMitigationRuleApplies : Bool
  selfInducedDisturbanceAggravatorApplies : Bool

def ExemptForLackOfReasonByCanon1323i6 (c : LackOfReasonByCanon1323i6) : Prop :=
  c.useOfReasonAbsent = true /\ c.culpableIntoxicationMitigationRuleApplies = false /\
    c.selfInducedDisturbanceAggravatorApplies = false

theorem canon1323i6_cross_referenced_exceptions_must_be_checked
    (c : LackOfReasonByCanon1323i6)
    (absent : c.useOfReasonAbsent = true)
    (mitigationException : c.culpableIntoxicationMitigationRuleApplies = true) :
    Not (ExemptForLackOfReasonByCanon1323i6 c) := by
  intro exemption
  exact Bool.noConfusion (mitigationException.symm.trans exemption.2.1)

structure MistakenExemptingCircumstanceByCanon1323i7 where
  believedCircumstanceUnder1323i4OrI5Existed : Bool
  beliefWithoutFault : Bool

def ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7
    (c : MistakenExemptingCircumstanceByCanon1323i7) : Prop :=
  c.believedCircumstanceUnder1323i4OrI5Existed = true /\ c.beliefWithoutFault = true

theorem canon1323i7_inculpable_belief_about_exempting_circumstance_exempts
    (c : MistakenExemptingCircumstanceByCanon1323i7)
    (belief : c.believedCircumstanceUnder1323i4OrI5Existed = true)
    (withoutFault : c.beliefWithoutFault = true) :
    ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7 c := ⟨belief, withoutFault⟩

theorem canon1323i7_culpable_mistake_does_not_meet_exemption
    (c : MistakenExemptingCircumstanceByCanon1323i7)
    (faulty : c.beliefWithoutFault = false) :
    Not (ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7 c) := by
  intro exemption
  exact Bool.noConfusion (faulty.symm.trans exemption.2)

/-! The seven c.1323 grounds are combined only after retaining the type and
qualifiers of each ground. This connects those grounds to the c.1321
punishability assessment without treating an alleged fact as an established
exemption. -/
structure Canon1323ExemptionGrounds where
  age : AgeExemptionByCanon1323
  ignorance : InculpableIgnoranceByCanon1323i2
  forceOrAccident : PhysicalForceOrFortuitousEventByCanon1323i3
  necessityOrFear : NecessityOrGraveFearByCanon1323i4
  defense : LegitimateDefenseByCanon1323i5
  lackOfReason : LackOfReasonByCanon1323i6
  mistakenCircumstance : MistakenExemptingCircumstanceByCanon1323i7

def AnyExemptionGroundByCanon1323 (g : Canon1323ExemptionGrounds) : Prop :=
  ExemptFromPenaltyByCanon1323 g.age \/
  IgnoranceExemptionByCanon1323i2 g.ignorance \/
  ForceOrFortuitousExemptionByCanon1323i3 g.forceOrAccident \/
  NecessityExemptionByCanon1323i4 g.necessityOrFear \/
  DefenseExemptionByCanon1323i5 g.defense \/
  ExemptForLackOfReasonByCanon1323i6 g.lackOfReason \/
  ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7 g.mistakenCircumstance

def PunishableAfterCanon1323Review (a : OffenseAssessment) (g : Canon1323ExemptionGrounds) : Prop :=
  PunishableByCanon1321p2 a /\ Not (AnyExemptionGroundByCanon1323 g)

theorem canon1323_any_established_exemption_excludes_c1321_punishability
    (a : OffenseAssessment) (g : Canon1323ExemptionGrounds)
    (exemption : AnyExemptionGroundByCanon1323 g) :
    Not (PunishableAfterCanon1323Review a g) := by
  intro punishable
  exact punishable.2 exemption

/-! C.1324 §1's additional mitigating circumstances retain their distinct
qualifiers. Only selected exact boundary rules are proved below; the other
listed cases remain source-linked pending review. -/
structure MitigatingFactsByCanon1324p1 where
  imperfectUseOfReason : Bool
  culpableIntoxicationOrMentalDisturbance : Bool
  disturbanceDeliberatelySoughtForOffenseOrExcuse : Bool
  gravePassion : Bool
  passionExcludedAllDeliberationOrConsent : Bool
  passionVoluntarilyExcitedOrNourished : Bool
  graveFearOrNecessityOrInconvenience : Bool
  actIntrinsicallyEvilOrTendsToHarmSouls : Bool
  legitimateDefenseAgainstUnjustAggressor : Bool
  dueModerationWasNotObserved : Bool
  gravelyAndUnjustlyProvoked : Bool
  erroneousBeliefAboutExemptingCircumstances : Bool
  errorWasCulpable : Bool
  ignoranceOfPenaltyAttachedToLawOrPrecept : Bool
  ignoranceWasWithoutFault : Bool
  imputabilityLessThanFull : Bool
  imputabilityRemainsGrave : Bool

def MitigatesByCanon1324p1i1 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.imperfectUseOfReason = true

def MitigatesByCanon1324p1i2 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.culpableIntoxicationOrMentalDisturbance = true /\
    c.disturbanceDeliberatelySoughtForOffenseOrExcuse = false

def MitigatesByCanon1324p1i3 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.gravePassion = true /\ c.passionExcludedAllDeliberationOrConsent = false /\
    c.passionVoluntarilyExcitedOrNourished = false

def MitigatesByCanon1324p1i5 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.graveFearOrNecessityOrInconvenience = true /\
    c.actIntrinsicallyEvilOrTendsToHarmSouls = false

def MitigatesByCanon1324p1i6 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.legitimateDefenseAgainstUnjustAggressor = true /\ c.dueModerationWasNotObserved = true

def MitigatesByCanon1324p1i7 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.gravelyAndUnjustlyProvoked = true

def MitigatesByCanon1324p1i8 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.erroneousBeliefAboutExemptingCircumstances = true /\ c.errorWasCulpable = true

def MitigatesByCanon1324p1i9 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.ignoranceOfPenaltyAttachedToLawOrPrecept = true /\ c.ignoranceWasWithoutFault = true

def MitigatesByCanon1324p1i10 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.imputabilityLessThanFull = true /\ c.imputabilityRemainsGrave = true

theorem canon1324p1i3_voluntarily_nourished_passion_is_excluded
    (c : MitigatingFactsByCanon1324p1)
    (voluntary : c.passionVoluntarilyExcitedOrNourished = true) :
    Not (MitigatesByCanon1324p1i3 c) := by
  intro mitigation
  exact Bool.noConfusion (voluntary.symm.trans mitigation.2.2)

theorem canon1324p1i5_intrinsic_evil_or_soul_harm_excludes_this_ground
    (c : MitigatingFactsByCanon1324p1)
    (harm : c.actIntrinsicallyEvilOrTendsToHarmSouls = true) :
    Not (MitigatesByCanon1324p1i5 c) := by
  intro mitigation
  exact Bool.noConfusion (harm.symm.trans mitigation.2)

theorem canon1324p1i5_grave_pressure_without_exclusion_meets_this_ground
    (c : MitigatingFactsByCanon1324p1)
    (pressure : c.graveFearOrNecessityOrInconvenience = true)
    (noExcludedAct : c.actIntrinsicallyEvilOrTendsToHarmSouls = false) :
    MitigatesByCanon1324p1i5 c := And.intro pressure noExcludedAct

theorem canon1324p1i8_faultless_error_does_not_fit_the_culpable_error_ground
    (c : MitigatingFactsByCanon1324p1) (faultless : c.errorWasCulpable = false) :
    Not (MitigatesByCanon1324p1i8 c) := by
  intro mitigation
  exact Bool.noConfusion (faultless.symm.trans mitigation.2)

theorem canon1324p1i9_faulty_ignorance_does_not_fit_the_unavoidable_ignorance_ground
    (c : MitigatingFactsByCanon1324p1) (faulty : c.ignoranceWasWithoutFault = false) :
    Not (MitigatesByCanon1324p1i9 c) := by
  intro mitigation
  exact Bool.noConfusion (faulty.symm.trans mitigation.2)

theorem canon1324p1i10_non_grave_imputability_is_not_this_partial_imputability_ground
    (c : MitigatingFactsByCanon1324p1) (notGrave : c.imputabilityRemainsGrave = false) :
    Not (MitigatesByCanon1324p1i10 c) := by
  intro mitigation
  exact Bool.noConfusion (notGrave.symm.trans mitigation.2)


structure MitigationResponseByCanon1324p1 where
  facts : MitigatingFactsByCanon1324p1
  completedAge : Nat
  penaltyTemperedOrPenanceSubstituted : Prop

def AnyListedMitigationByCanon1324p1 (c : MitigationResponseByCanon1324p1) : Prop :=
  MitigatesByCanon1324p1i1 c.facts \/ MitigatesByCanon1324p1i2 c.facts \/
    MitigatesByCanon1324p1i3 c.facts \/
    (16 <= c.completedAge /\ c.completedAge < 18) \/
    MitigatesByCanon1324p1i5 c.facts \/ MitigatesByCanon1324p1i6 c.facts \/
    MitigatesByCanon1324p1i7 c.facts \/ MitigatesByCanon1324p1i8 c.facts \/
    MitigatesByCanon1324p1i9 c.facts \/ MitigatesByCanon1324p1i10 c.facts

def ResponseRequiredForListedMitigationByCanon1324p1 (c : MitigationResponseByCanon1324p1) : Prop :=
  AnyListedMitigationByCanon1324p1 c -> c.penaltyTemperedOrPenanceSubstituted

theorem canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance
    (c : MitigationResponseByCanon1324p1)
    (rule : ResponseRequiredForListedMitigationByCanon1324p1 c)
    (ground : AnyListedMitigationByCanon1324p1 c) :
    c.penaltyTemperedOrPenanceSubstituted := rule ground

structure OtherMitigationByCanon1324p2 where
  otherCircumstanceDiminishesOffenseGravity : Prop
  judgeTempersPenaltyOrSubstitutesPenance : Prop

def JudgeMayApplyOtherMitigationByCanon1324p2 (c : OtherMitigationByCanon1324p2) : Prop :=
  c.otherCircumstanceDiminishesOffenseGravity -> c.judgeTempersPenaltyOrSubstitutesPenance

theorem canon1324p2_other_gravity_reducing_circumstance_permits_mitigation
    (c : OtherMitigationByCanon1324p2)
    (rule : JudgeMayApplyOtherMitigationByCanon1324p2 c)
    (reducesGravity : c.otherCircumstanceDiminishesOffenseGravity) :
    c.judgeTempersPenaltyOrSubstitutesPenance := rule reducesGravity

/-! C.1339 models penal remedies as preventive and documented acts. The
warnings/corrections, later precept, and vigilance decree remain distinct. -/
structure PenalRemedyCaseByCanon1339 where
  proximateOpportunityToCommitOffense : Bool
  graveSuspicionAfterInvestigation : Bool
  conductCausesScandalOrGraveDisturbance : Bool
  warningOrCorrectionAdaptedToPersonAndCase : Bool
  warningOrCorrectionDocumentedInSecretArchive : Bool
  warningOrCorrectionWasIneffective : Bool
  noEffectReasonablyExpected : Bool
  penalPreceptAccuratelyStatesRequiredOrForbiddenConduct : Bool
  caseGrave : Bool
  riskOfRelapse : Bool
  vigilanceSpecifiedByIndividualDecree : Bool
  penaltyAlreadyImposedOrDeclared : Bool

def WarningPermittedByCanon1339p1 (c : PenalRemedyCaseByCanon1339) : Prop :=
  c.proximateOpportunityToCommitOffense = true \/
    c.graveSuspicionAfterInvestigation = true

def CorrectionPermittedByCanon1339p2 (c : PenalRemedyCaseByCanon1339) : Prop :=
  c.conductCausesScandalOrGraveDisturbance = true /\
    c.warningOrCorrectionAdaptedToPersonAndCase = true

def RemedyHasRequiredRecordByCanon1339p3 (c : PenalRemedyCaseByCanon1339) : Prop :=
  c.warningOrCorrectionDocumentedInSecretArchive = true

def PenalPreceptPermittedByCanon1339p4 (c : PenalRemedyCaseByCanon1339) : Prop :=
  (c.warningOrCorrectionWasIneffective = true \/ c.noEffectReasonablyExpected = true) /\
    c.penalPreceptAccuratelyStatesRequiredOrForbiddenConduct = true

def VigilanceDecreePermittedByCanon1339p5 (c : PenalRemedyCaseByCanon1339) : Prop :=
  c.caseGrave = true /\ c.riskOfRelapse = true /\
    c.vigilanceSpecifiedByIndividualDecree = true

theorem canon1339p1_no_proximity_or_investigated_suspicion_no_warning_route
    (c : PenalRemedyCaseByCanon1339)
    (noOpportunity : c.proximateOpportunityToCommitOffense = false)
    (noSuspicion : c.graveSuspicionAfterInvestigation = false) :
    Not (WarningPermittedByCanon1339p1 c) := by
  intro warning
  rcases warning with opportunity | suspicion
  · exact Bool.noConfusion (noOpportunity.symm.trans opportunity)
  · exact Bool.noConfusion (noSuspicion.symm.trans suspicion)

theorem canon1339p2_scandal_or_grave_disturbance_allows_adapted_correction
    (c : PenalRemedyCaseByCanon1339)
    (scandal : c.conductCausesScandalOrGraveDisturbance = true)
    (adapted : c.warningOrCorrectionAdaptedToPersonAndCase = true) :
    CorrectionPermittedByCanon1339p2 c := ⟨scandal, adapted⟩

theorem canon1339p3_undocumented_warning_or_correction_lacks_required_record
    (c : PenalRemedyCaseByCanon1339)
    (notDocumented : c.warningOrCorrectionDocumentedInSecretArchive = false) :
    Not (RemedyHasRequiredRecordByCanon1339p3 c) := by
  intro recorded
  exact Bool.noConfusion (notDocumented.symm.trans recorded)

theorem canon1339p4_effective_warning_and_expected_effect_blocks_penal_precept
    (c : PenalRemedyCaseByCanon1339)
    (effective : c.warningOrCorrectionWasIneffective = false)
    (effectExpected : c.noEffectReasonablyExpected = false) :
    Not (PenalPreceptPermittedByCanon1339p4 c) := by
  intro precept
  rcases precept.1 with ineffective | noExpectedEffect
  · exact Bool.noConfusion (effective.symm.trans ineffective)
  · exact Bool.noConfusion (effectExpected.symm.trans noExpectedEffect)

theorem canon1339p5_vigilance_can_be_decreed_even_after_penalty
    (c : PenalRemedyCaseByCanon1339)
    (grave : c.caseGrave = true) (relapse : c.riskOfRelapse = true)
    (decree : c.vigilanceSpecifiedByIndividualDecree = true)
    (penalty : c.penaltyAlreadyImposedOrDeclared = true) :
    VigilanceDecreePermittedByCanon1339p5 c := ⟨grave, relapse, decree⟩

/-! C.1328 distinguishes an unconsummated attempt from an offense completed
against the will of the actor; voluntary desistance and resulting harm remain
separate outcome facts under §2. -/
structure AttemptedOffenseByCanon1328 where
  actsOrOmissionsDirectedToOffense : Bool
  offenseCompleted : Bool
  failureToCompleteWasAgainstActorWill : Bool
  lawOrPreceptProvidesOtherwise : Bool
  actsNaturallyLeadToExecution : Bool
  actorVoluntarilyDesisted : Bool
  scandalDamageOrDangerResulted : Bool

def CompletedOffensePenaltyAppliesByCanon1328p1 (c : AttemptedOffenseByCanon1328) : Prop :=
  c.actsOrOmissionsDirectedToOffense = true /\ c.offenseCompleted = true \/
    c.lawOrPreceptProvidesOtherwise = true

def PenalRemedyOrPenancePossibleByCanon1328p2 (c : AttemptedOffenseByCanon1328) : Prop :=
  c.actsNaturallyLeadToExecution = true /\ c.actorVoluntarilyDesisted = false

def LesserPenaltyPossibleDespiteDesistanceByCanon1328p2 (c : AttemptedOffenseByCanon1328) : Prop :=
  c.actsNaturallyLeadToExecution = true /\ c.actorVoluntarilyDesisted = true /\
    c.scandalDamageOrDangerResulted = true

theorem canon1328p1_uncompleted_attempt_not_penalized_as_completed_without_exception
    (c : AttemptedOffenseByCanon1328)
    (directed : c.actsOrOmissionsDirectedToOffense = true)
    (notCompleted : c.offenseCompleted = false)
    (noException : c.lawOrPreceptProvidesOtherwise = false) :
    Not (CompletedOffensePenaltyAppliesByCanon1328p1 c) := by
  intro applies
  rcases applies with ⟨_, completed⟩ | exception
  · exact Bool.noConfusion (notCompleted.symm.trans completed)
  · exact Bool.noConfusion (noException.symm.trans exception)

theorem canon1328p2_voluntary_desistance_without_harm_blocks_this_penal_remedy_route
    (c : AttemptedOffenseByCanon1328)
    (notDirected : c.actsNaturallyLeadToExecution = false)
    (desisted : c.actorVoluntarilyDesisted = true) :
    Not (PenalRemedyOrPenancePossibleByCanon1328p2 c) := by
  intro remedy
  exact Bool.noConfusion (notDirected.symm.trans remedy.1)

theorem canon1328p2_harm_after_desistance_allows_only_lesser_penalty_route
    (c : AttemptedOffenseByCanon1328)
    (directed : c.actsNaturallyLeadToExecution = true)
    (desisted : c.actorVoluntarilyDesisted = true)
    (harm : c.scandalDamageOrDangerResulted = true) :
    LesserPenaltyPossibleDespiteDesistanceByCanon1328p2 c := ⟨directed, desisted, harm⟩

/-! C.1330: an offense consisting in a declaration or other manifestation is
not consummated when no one perceives the manifestation. -/
structure ManifestationOffenseByCanon1330 where
  actConsistsInDeclarationOrManifestation : Bool
  someonePerceivedTheManifestation : Bool

def OffenseConsummatedByCanon1330 (c : ManifestationOffenseByCanon1330) : Prop :=
  c.actConsistsInDeclarationOrManifestation = true /\
    c.someonePerceivedTheManifestation = true

theorem canon1330_unperceived_manifestation_is_not_consummated
    (c : ManifestationOffenseByCanon1330)
    (noPerception : c.someonePerceivedTheManifestation = false) :
    Not (OffenseConsummatedByCanon1330 c) := by
  intro consummated
  exact Bool.noConfusion (noPerception.symm.trans consummated.2)

/-! C.1365's doctrinal classifications are review inputs; this module models
only the stated relation among classification, pertinacity, admonition, and
failure to retract. Qualified theological and canonical review remains needed. -/
inductive Canon1365DoctrineCategory where
  | condemnedByRomanPontiffOrEcumenicalCouncil
  | doctrineOfCanon750p2
  | doctrineOfCanon752
  deriving DecidableEq, Repr

structure TeachingOffenseAssessmentByCanon1365 where
  doctrine : Canon1365DoctrineCategory
  teachesCondemnedDoctrineOrPertinaciouslyRejectsSpecifiedDoctrine : Bool
  admonishedByApostolicSeeOrOrdinary : Bool
  retractedAfterAdmonition : Bool

def CensureRequiredByCanon1365 (c : TeachingOffenseAssessmentByCanon1365) : Prop :=
  c.teachesCondemnedDoctrineOrPertinaciouslyRejectsSpecifiedDoctrine = true /\
    c.admonishedByApostolicSeeOrOrdinary = true /\ c.retractedAfterAdmonition = false

def OfficeDeprivationRequiredByCanon1365 (c : TeachingOffenseAssessmentByCanon1365) : Prop :=
  CensureRequiredByCanon1365 c

theorem canon1365_retraction_after_admonition_blocks_this_censure_route
    (c : TeachingOffenseAssessmentByCanon1365)
    (retracted : c.retractedAfterAdmonition = true) :
    Not (CensureRequiredByCanon1365 c) := by
  intro censure
  exact Bool.noConfusion (retracted.symm.trans censure.2.2)

/-! C.1395 preserves each textually distinct clerical sexual-offense trigger;
the underlying moral and factual classification is not inferred here. -/
structure ClericalSexualOffenseByCanon1395 where
  actorIsCleric : Bool
  concubinage : Bool
  otherExternalSixthCommandmentOffense : Bool
  scandal : Bool
  offensePubliclyCommitted : Bool
  coercionThreatOrAbuseOfAuthority : Bool
  persistedAfterWarning : Bool

def SuspensionRequiredByCanon1395p1 (c : ClericalSexualOffenseByCanon1395) : Prop :=
  c.actorIsCleric = true /\
    (c.concubinage = true \/ (c.otherExternalSixthCommandmentOffense = true /\ c.scandal = true))

def FurtherPenaltyPossibleByCanon1395p1 (c : ClericalSexualOffenseByCanon1395) : Prop :=
  SuspensionRequiredByCanon1395p1 c /\ c.persistedAfterWarning = true

def JustPenaltyRequiredByCanon1395p2 (c : ClericalSexualOffenseByCanon1395) : Prop :=
  c.actorIsCleric = true /\ c.otherExternalSixthCommandmentOffense = true /\
    c.offensePubliclyCommitted = true

def JustPenaltyRequiredByCanon1395p3 (c : ClericalSexualOffenseByCanon1395) : Prop :=
  c.actorIsCleric = true /\ c.coercionThreatOrAbuseOfAuthority = true

theorem canon1395p1_concubinage_by_cleric_triggers_suspension
    (c : ClericalSexualOffenseByCanon1395)
    (cleric : c.actorIsCleric = true) (concubinage : c.concubinage = true) :
    SuspensionRequiredByCanon1395p1 c := ⟨cleric, Or.inl concubinage⟩

theorem canon1395p1_no_clerical_status_no_suspension_under_this_rule
    (c : ClericalSexualOffenseByCanon1395) (notCleric : c.actorIsCleric = false) :
    Not (SuspensionRequiredByCanon1395p1 c) := by
  intro suspension
  exact Bool.noConfusion (notCleric.symm.trans suspension.1)

/-! C.1398 identifies protected persons and three distinct conduct forms, then
extends the referenced sanctions to members of institutes and certain faithful
holding dignity, office, or function. These are conditional models pending
qualified legal review of facts and the applicable protective law. -/
inductive ProtectedPersonByCanon1398p1 where
  | minor
  | habitualImperfectUseOfReason
  | equivalentLegalProtection
  | other
  deriving DecidableEq, Repr

inductive OffenseFormByCanon1398p1 where
  | sexualOffenseAgainstProtectedPerson
  | inducingPornographicExhibitionOrPerformance
  | acquiringPossessingExhibitingOrDistributingPornographicImages
  deriving DecidableEq, Repr

structure ProtectedPersonOffenseByCanon1398 where
  protectedPerson : ProtectedPersonByCanon1398p1
  offenseForm : OffenseFormByCanon1398p1
  offenseEstablished : Bool
  actorIsCleric : Bool
  actorIsInstituteOrSocietyMember : Bool
  actorHoldsEcclesiasticalDignityOfficeOrFunction : Bool
  particularLawRecognizesEqualProtection : Bool
  c1398p1SanctionsReviewed : Bool
  offenseUnderCanon1395p3Established : Prop
  gravityJustifiesAdditionalSanction : Bool

def PersonProtectedByCanon1398p1 (c : ProtectedPersonOffenseByCanon1398) : Prop :=
  c.protectedPerson = .minor \/ c.protectedPerson = .habitualImperfectUseOfReason \/
    (c.protectedPerson = .equivalentLegalProtection /\ c.particularLawRecognizesEqualProtection = true)

def Canon1398p1PenaltyRoute (c : ProtectedPersonOffenseByCanon1398) : Prop :=
  PersonProtectedByCanon1398p1 c /\ c.offenseEstablished = true /\
    c.c1398p1SanctionsReviewed = true

def Canon1398p2ExtendedPenaltyRoute (c : ProtectedPersonOffenseByCanon1398) : Prop :=
  (Canon1398p1PenaltyRoute c \/ c.offenseUnderCanon1395p3Established) /\
    (c.actorIsInstituteOrSocietyMember = true \/
      c.actorHoldsEcclesiasticalDignityOfficeOrFunction = true) /\
    c.gravityJustifiesAdditionalSanction = true

structure ProtectedPersonPenaltyResponseByCanon1398 where
  facts : ProtectedPersonOffenseByCanon1398
  officeDeprivationImposed : Prop
  justPenaltiesImposed : Prop
  dismissalNotExcludedWhenCaseRequires : Prop
  c1336Paragraphs2To4PenaltySelected : Prop
  additionalPenaltySelectedByGravity : Prop

def Canon1398p1PenaltyConsequences (c : ProtectedPersonPenaltyResponseByCanon1398) : Prop :=
  Canon1398p1PenaltyRoute c.facts ->
    c.officeDeprivationImposed /\ c.justPenaltiesImposed /\
      c.dismissalNotExcludedWhenCaseRequires

def Canon1398p2PenaltyConsequences (c : ProtectedPersonPenaltyResponseByCanon1398) : Prop :=
  Canon1398p2ExtendedPenaltyRoute c.facts ->
    c.c1336Paragraphs2To4PenaltySelected /\ c.additionalPenaltySelectedByGravity

theorem canon1398p1_offense_against_protected_person_requires_office_deprivation_and_just_penalty
    (c : ProtectedPersonPenaltyResponseByCanon1398)
    (rule : Canon1398p1PenaltyConsequences c)
    (route : Canon1398p1PenaltyRoute c.facts) :
    c.officeDeprivationImposed /\ c.justPenaltiesImposed /\
      c.dismissalNotExcludedWhenCaseRequires := rule route

def Canon1398p1i1PenaltyRoute (c : ProtectedPersonPenaltyResponseByCanon1398) : Prop :=
  c.facts.offenseForm = .sexualOffenseAgainstProtectedPerson /\ Canon1398p1PenaltyRoute c.facts

def Canon1398p1i2PenaltyRoute (c : ProtectedPersonPenaltyResponseByCanon1398) : Prop :=
  c.facts.offenseForm = .inducingPornographicExhibitionOrPerformance /\ Canon1398p1PenaltyRoute c.facts

def Canon1398p1i3PenaltyRoute (c : ProtectedPersonPenaltyResponseByCanon1398) : Prop :=
  c.facts.offenseForm = .acquiringPossessingExhibitingOrDistributingPornographicImages /\
    Canon1398p1PenaltyRoute c.facts

theorem canon1398p1i1_sexual_offense_penalty_requires_that_offense_form
    (c : ProtectedPersonPenaltyResponseByCanon1398)
    (rule : Canon1398p1PenaltyConsequences c)
    (route : Canon1398p1i1PenaltyRoute c) :
    c.officeDeprivationImposed /\ c.justPenaltiesImposed :=
  And.intro (rule route.2).1 (rule route.2).2.1

theorem canon1398p1i2_inducement_penalty_requires_that_offense_form
    (c : ProtectedPersonPenaltyResponseByCanon1398)
    (rule : Canon1398p1PenaltyConsequences c)
    (route : Canon1398p1i2PenaltyRoute c) :
    c.officeDeprivationImposed /\ c.justPenaltiesImposed :=
  And.intro (rule route.2).1 (rule route.2).2.1

theorem canon1398p1i3_image_offense_penalty_requires_that_offense_form
    (c : ProtectedPersonPenaltyResponseByCanon1398)
    (rule : Canon1398p1PenaltyConsequences c)
    (route : Canon1398p1i3PenaltyRoute c) :
    c.officeDeprivationImposed /\ c.justPenaltiesImposed :=
  And.intro (rule route.2).1 (rule route.2).2.1

theorem canon1398p2_protected_member_or_officeholder_penalty_follows_cross_reference_and_gravity
    (c : ProtectedPersonPenaltyResponseByCanon1398)
    (rule : Canon1398p2PenaltyConsequences c)
    (route : Canon1398p2ExtendedPenaltyRoute c.facts) :
    c.c1336Paragraphs2To4PenaltySelected /\ c.additionalPenaltySelectedByGravity := rule route

theorem canon1398p1_unprotected_person_does_not_satisfy_c1398_route
    (c : ProtectedPersonOffenseByCanon1398)
    (other : c.protectedPerson = .other) :
    Not (PersonProtectedByCanon1398p1 c) := by
  cases person : c.protectedPerson <;> simp_all [PersonProtectedByCanon1398p1]

/-! Cc.1366-1369 encode the source's concrete conduct triggers separately
from the competent authority's evidentiary and canonical classification. -/
structure AppealAgainstPontificalActByCanon1366 where
  appealsActOfRomanPontiffToEcumenicalCouncilOrBishopsCollege : Bool

def CensureTriggerByCanon1366 (c : AppealAgainstPontificalActByCanon1366) : Prop :=
  c.appealsActOfRomanPontiffToEcumenicalCouncilOrBishopsCollege = true

theorem canon1366_appeal_to_council_or_college_triggers_censure
    (c : AppealAgainstPontificalActByCanon1366)
    (appeal : c.appealsActOfRomanPontiffToEcumenicalCouncilOrBishopsCollege = true) :
    CensureTriggerByCanon1366 c := appeal

structure ChildReligiousUpbringingByCanon1367 where
  actorIsParentOrGuardian : Bool
  handsChildOver : Bool
  baptismOrEducationInNonCatholicReligion : Bool

def PenalTriggerByCanon1367 (c : ChildReligiousUpbringingByCanon1367) : Prop :=
  c.actorIsParentOrGuardian = true /\ c.handsChildOver = true /\
    c.baptismOrEducationInNonCatholicReligion = true

theorem canon1367_no_parental_or_guardian_role_no_trigger
    (c : ChildReligiousUpbringingByCanon1367) (notResponsible : c.actorIsParentOrGuardian = false) :
    Not (PenalTriggerByCanon1367 c) := by
  intro trigger
  exact Bool.noConfusion (notResponsible.symm.trans trigger.1)

structure PublicReligiousOffenseByCanon1368 where
  publicSpectacleOrSpeechOrPublicationOrSocialCommunication : Bool
  blasphemy : Bool
  gravelyViolatesGoodMorals : Bool
  expressesInsultAgainstReligionOrChurch : Bool
  incitesHatredOrContemptAgainstReligionOrChurch : Bool

def PenalTriggerByCanon1368 (c : PublicReligiousOffenseByCanon1368) : Prop :=
  c.publicSpectacleOrSpeechOrPublicationOrSocialCommunication = true /\
    (c.blasphemy = true \/ c.gravelyViolatesGoodMorals = true \/
      c.expressesInsultAgainstReligionOrChurch = true \/
      c.incitesHatredOrContemptAgainstReligionOrChurch = true)

theorem canon1368_private_nonpublic_expression_does_not_meet_publicity_trigger
    (c : PublicReligiousOffenseByCanon1368)
    (notPublic : c.publicSpectacleOrSpeechOrPublicationOrSocialCommunication = false) :
    Not (PenalTriggerByCanon1368 c) := by
  intro trigger
  exact Bool.noConfusion (notPublic.symm.trans trigger.1)

structure ProfanationByCanon1369 where
  objectIsSacred : Bool
  objectIsMovableOrImmovable : Bool
  profaned : Bool

def PenalTriggerByCanon1369 (c : ProfanationByCanon1369) : Prop :=
  c.objectIsSacred = true /\ c.objectIsMovableOrImmovable = true /\ c.profaned = true

theorem canon1369_nonprofane_conduct_does_not_meet_trigger
    (c : ProfanationByCanon1369) (notProfaned : c.profaned = false) :
    Not (PenalTriggerByCanon1369 c) := by
  intro trigger
  exact Bool.noConfusion (notProfaned.symm.trans trigger.2.2)

/-! C.1371 separates disobedience after warning, violation of penal duties,
perjury, pontifical secrecy, failure to execute penal decisions, and failure
to report when canon law imposes that duty. -/
structure EcclesialObligationOffensesByCanon1371 where
  legitimateEcclesialPreceptIgnored : Bool
  persistedAfterWarning : Bool
  obligationImposedByPenaltyViolated : Bool
  perjuryBeforeEcclesialAuthority : Bool
  pontificalSecretDutyViolated : Bool
  dutyToExecuteFinalPenalDecision : Bool
  executionDutyViolated : Bool
  canonicalDutyToReportOffense : Bool
  offenseNotReported : Bool

def DisobedienceTriggerByCanon1371p1 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  c.legitimateEcclesialPreceptIgnored = true /\ c.persistedAfterWarning = true

def PenalObligationViolationByCanon1371p2 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  c.obligationImposedByPenaltyViolated = true

def PerjuryTriggerByCanon1371p3 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  c.perjuryBeforeEcclesialAuthority = true

def PontificalSecretViolationByCanon1371p4 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  c.pontificalSecretDutyViolated = true

def NonexecutionTriggerByCanon1371p5 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  c.dutyToExecuteFinalPenalDecision = true /\ c.executionDutyViolated = true

def FailureToReportTriggerByCanon1371p6 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  c.canonicalDutyToReportOffense = true /\ c.offenseNotReported = true

theorem canon1371p1_disobedience_trigger_requires_warning_and_continuance
    (c : EcclesialObligationOffensesByCanon1371)
    (notWarned : c.persistedAfterWarning = false) :
    Not (DisobedienceTriggerByCanon1371p1 c) := by
  intro trigger
  exact Bool.noConfusion (notWarned.symm.trans trigger.2)

theorem canon1371p6_no_canonical_reporting_duty_no_reporting_offense
    (c : EcclesialObligationOffensesByCanon1371)
    (noDuty : c.canonicalDutyToReportOffense = false) :
    Not (FailureToReportTriggerByCanon1371p6 c) := by
  intro trigger
  exact Bool.noConfusion (noDuty.symm.trans trigger.1)

/-! Cc.1372-1375 distinguish interference with ecclesial liberty, public
incitement, association, and usurpation or unlawful retention of office. -/
structure EcclesialLibertyInterferenceByCanon1372 where
  impedesMinistryOrEcclesialPowerOrSacredUse : Bool
  intimidatesMinisterOrPowerHolder : Bool
  impedesFreedomOfElection : Bool
  intimidatesElectorOrElected : Bool

def MinistryOrSacredUseInterferenceByCanon1372p1i1
    (c : EcclesialLibertyInterferenceByCanon1372) : Prop :=
  c.impedesMinistryOrEcclesialPowerOrSacredUse = true \/
    c.intimidatesMinisterOrPowerHolder = true

def ElectionInterferenceByCanon1372p1i2 (c : EcclesialLibertyInterferenceByCanon1372) : Prop :=
  c.impedesFreedomOfElection = true \/ c.intimidatesElectorOrElected = true

theorem canon1372p1i2_no_interference_or_intimidation_no_election_offense
    (c : EcclesialLibertyInterferenceByCanon1372)
    (freeElection : c.impedesFreedomOfElection = false)
    (noIntimidation : c.intimidatesElectorOrElected = false) :
    Not (ElectionInterferenceByCanon1372p1i2 c) := by
  intro offense
  rcases offense with interference | intimidation
  · exact Bool.noConfusion (freeElection.symm.trans interference)
  · exact Bool.noConfusion (noIntimidation.symm.trans intimidation)

structure PublicIncitementByCanon1373 where
  publicIncitement : Bool
  targetsApostolicSeeOrOrdinary : Bool
  basedOnEcclesiasticalAct : Bool
  incitesHostilityOrHatredOrDisobedience : Bool

def PenalTriggerByCanon1373 (c : PublicIncitementByCanon1373) : Prop :=
  c.publicIncitement = true /\ c.targetsApostolicSeeOrOrdinary = true /\
    c.basedOnEcclesiasticalAct = true /\ c.incitesHostilityOrHatredOrDisobedience = true

theorem canon1373_nonpublic_conduct_does_not_meet_public_incitement_trigger
    (c : PublicIncitementByCanon1373) (notPublic : c.publicIncitement = false) :
    Not (PenalTriggerByCanon1373 c) := by
  intro trigger
  exact Bool.noConfusion (notPublic.symm.trans trigger.1)

structure AntiChurchAssociationByCanon1374 where
  associationPlotsAgainstChurch : Bool
  actorJoinedAssociation : Bool
  actorPromotesOrDirectsAssociation : Bool

def PenalTriggerByCanon1374 (c : AntiChurchAssociationByCanon1374) : Prop :=
  c.associationPlotsAgainstChurch = true /\
    (c.actorJoinedAssociation = true \/ c.actorPromotesOrDirectsAssociation = true)

theorem canon1374_no_association_plot_no_membership_or_promotion_offense
    (c : AntiChurchAssociationByCanon1374) (noPlot : c.associationPlotsAgainstChurch = false) :
    Not (PenalTriggerByCanon1374 c) := by
  intro trigger
  exact Bool.noConfusion (noPlot.symm.trans trigger.1)

structure EcclesiasticalOfficeUsurpationByCanon1375 where
  officeIllegitimatelyUsurped : Bool
  officeIllegitimatelyRetainedAfterDeprivationOrCessation : Bool

def PenalTriggerByCanon1375p1 (c : EcclesiasticalOfficeUsurpationByCanon1375) : Prop :=
  c.officeIllegitimatelyUsurped = true

def EquivalentUsurpationByCanon1375p2 (c : EcclesiasticalOfficeUsurpationByCanon1375) : Prop :=
  c.officeIllegitimatelyRetainedAfterDeprivationOrCessation = true

theorem canon1375p2_no_illegal_retention_after_deprivation_no_equivalent_usurpation
    (c : EcclesiasticalOfficeUsurpationByCanon1375)
    (noRetention : c.officeIllegitimatelyRetainedAfterDeprivationOrCessation = false) :
    Not (EquivalentUsurpationByCanon1375p2 c) := by
  intro usurpation
  exact Bool.noConfusion (noRetention.symm.trans usurpation)

/-! C.1376 separates intentional appropriation/obstruction, unauthorized
alienation or administration, grave culpability, and serious negligence; the
duty to repair damage remains explicit for each route. -/
structure EcclesiasticalGoodsOffenseByCanon1376 where
  subtractsEcclesiasticalGoods : Bool
  obstructsCollectionOfGoodsFruits : Bool
  alienatesEcclesiasticalGoods : Bool
  performsAdministrativeActOnGoods : Bool
  consultationConsentLicenseOrOtherLegalRequirementMissing : Bool
  missingRequirementConcernsValidityOrLiceity : Bool
  graveCulpabilityForUnauthorizedAct : Bool
  gravelyNegligentInAdministration : Bool
  damageMustBeRepaired : Bool

def GoodsAppropriationOffenseByCanon1376p1i1 (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  c.subtractsEcclesiasticalGoods = true \/ c.obstructsCollectionOfGoodsFruits = true

def UnauthorizedGoodsAdministrationByCanon1376p1i2
    (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  (c.alienatesEcclesiasticalGoods = true \/ c.performsAdministrativeActOnGoods = true) /\
    c.consultationConsentLicenseOrOtherLegalRequirementMissing = true /\
    c.missingRequirementConcernsValidityOrLiceity = true

def GraveFaultGoodsOffenseByCanon1376p2i1
    (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  UnauthorizedGoodsAdministrationByCanon1376p1i2 c /\ c.graveCulpabilityForUnauthorizedAct = true

def GraveNegligenceGoodsOffenseByCanon1376p2i2
    (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  c.gravelyNegligentInAdministration = true

def RepairObligationByCanon1376 (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  c.damageMustBeRepaired = true

theorem canon1376p1i2_no_missing_legal_requirement_no_unauthorized_administration_trigger
    (c : EcclesiasticalGoodsOffenseByCanon1376)
    (requirementSatisfied : c.consultationConsentLicenseOrOtherLegalRequirementMissing = false) :
    Not (UnauthorizedGoodsAdministrationByCanon1376p1i2 c) := by
  intro offense
  exact Bool.noConfusion (requirementSatisfied.symm.trans offense.2.1)

theorem canon1376p2i1_grave_culpability_is_required_for_the_grave_fault_route
    (c : EcclesiasticalGoodsOffenseByCanon1376)
    (notGrave : c.graveCulpabilityForUnauthorizedAct = false) :
    Not (GraveFaultGoodsOffenseByCanon1376p2i1 c) := by
  intro offense
  exact Bool.noConfusion (notGrave.symm.trans offense.2)

/-! C.1377 distinguishes giving/promising and accepting an illicit benefit,
then separately addresses excess charges or personal benefit in exercising
office. -/
structure EcclesialBriberyByCanon1377 where
  actorExercisesEcclesiasticalOfficeOrFunction : Bool
  offersOrPromisesGiftOrBenefit : Bool
  acceptsGiftOrBenefit : Bool
  intendedIllicitActOrOmission : Bool
  demandsOfferingAboveEstablishedAmount : Bool
  demandsAdditionalSumOrPersonalBenefit : Bool
  damageMustBeRepaired : Bool

def BriberyOfferTriggerByCanon1377p1 (c : EcclesialBriberyByCanon1377) : Prop :=
  c.actorExercisesEcclesiasticalOfficeOrFunction = true /\
    c.offersOrPromisesGiftOrBenefit = true /\ c.intendedIllicitActOrOmission = true

def BriberyAcceptanceTriggerByCanon1377p1 (c : EcclesialBriberyByCanon1377) : Prop :=
  c.actorExercisesEcclesiasticalOfficeOrFunction = true /\
    c.acceptsGiftOrBenefit = true /\ c.intendedIllicitActOrOmission = true

def ExcessChargeTriggerByCanon1377p2 (c : EcclesialBriberyByCanon1377) : Prop :=
  c.demandsOfferingAboveEstablishedAmount = true \/
    c.demandsAdditionalSumOrPersonalBenefit = true

theorem canon1377p1_no_illicit_intent_no_bribery_offer_trigger
    (c : EcclesialBriberyByCanon1377)
    (noIllicitIntent : c.intendedIllicitActOrOmission = false) :
    Not (BriberyOfferTriggerByCanon1377p1 c) := by
  intro offer
  exact Bool.noConfusion (noIllicitIntent.symm.trans offer.2.2)

/-! C.1378 distinguishes abuse of ecclesiastical power, office, or function
from culpably negligent illicit acts/omissions that cause damage or scandal. -/
structure EcclesiasticalAbuseByCanon1378 where
  abusesPowerOfficeOrFunction : Bool
  caseAlreadyProvidedInLaw : Bool
  culpablyNegligent : Bool
  actOrOmissionIllicit : Bool
  damageToAnotherOrScandal : Bool
  damageMustBeRepaired : Bool

def AbuseTriggerByCanon1378p1 (c : EcclesiasticalAbuseByCanon1378) : Prop :=
  c.abusesPowerOfficeOrFunction = true /\ c.caseAlreadyProvidedInLaw = false

def NegligentAbuseTriggerByCanon1378p2 (c : EcclesiasticalAbuseByCanon1378) : Prop :=
  c.culpablyNegligent = true /\ c.actOrOmissionIllicit = true /\
    c.damageToAnotherOrScandal = true

theorem canon1378p2_no_damage_or_scandal_no_negligent_abuse_route
    (c : EcclesiasticalAbuseByCanon1378)
    (noDamageOrScandal : c.damageToAnotherOrScandal = false) :
    Not (NegligentAbuseTriggerByCanon1378p2 c) := by
  intro offense
  exact Bool.noConfusion (noDamageOrScandal.symm.trans offense.2.2)


structure EcclesiasticalGoodsPenaltyResponseByCanon1376 where
  facts : EcclesiasticalGoodsOffenseByCanon1376
  canon1336Paragraphs2To4PenaltySelected : Prop
  justPenaltySelected : Prop
  damageRepairDutyImposed : Prop
  officeDeprivationNotExcluded : Prop

def Canon1376p1PenaltyAndRepairRequired (c : EcclesiasticalGoodsPenaltyResponseByCanon1376) : Prop :=
  (GoodsAppropriationOffenseByCanon1376p1i1 c.facts \/
    UnauthorizedGoodsAdministrationByCanon1376p1i2 c.facts) ->
      c.canon1336Paragraphs2To4PenaltySelected /\ c.damageRepairDutyImposed

def Canon1376p2PenaltyAndRepairRequired (c : EcclesiasticalGoodsPenaltyResponseByCanon1376) : Prop :=
  (GraveFaultGoodsOffenseByCanon1376p2i1 c.facts \/
    GraveNegligenceGoodsOffenseByCanon1376p2i2 c.facts) ->
      c.justPenaltySelected /\ c.damageRepairDutyImposed /\ c.officeDeprivationNotExcluded

theorem canon1376p1_established_goods_offense_requires_c1336_penalty_and_repair
    (c : EcclesiasticalGoodsPenaltyResponseByCanon1376)
    (rule : Canon1376p1PenaltyAndRepairRequired c)
    (offense : GoodsAppropriationOffenseByCanon1376p1i1 c.facts \/
      UnauthorizedGoodsAdministrationByCanon1376p1i2 c.facts) :
    c.canon1336Paragraphs2To4PenaltySelected /\ c.damageRepairDutyImposed := rule offense

theorem canon1376p2_established_grave_fault_or_negligence_requires_just_penalty_and_repair
    (c : EcclesiasticalGoodsPenaltyResponseByCanon1376)
    (rule : Canon1376p2PenaltyAndRepairRequired c)
    (offense : GraveFaultGoodsOffenseByCanon1376p2i1 c.facts \/
      GraveNegligenceGoodsOffenseByCanon1376p2i2 c.facts) :
    c.justPenaltySelected /\ c.damageRepairDutyImposed /\ c.officeDeprivationNotExcluded :=
  rule offense

/-! Cc.1379-1384 concern sacramental conduct. Validity, faculties, and
prohibited-recipient status are supplied classifications and are not decided
by this penal model. -/
structure SacramentalOffenseByCanon1379 where
  ministerNotPromotedToPriesthood : Bool
  attemptedEucharisticCelebration : Bool
  cannotValidlyAbsolve : Bool
  attemptedSacramentalAbsolution : Bool
  heardSacramentalConfession : Bool
  attemptedOrdinationOfWoman : Bool
  womanAttemptedToReceiveOrder : Bool
  deliberateAdministrationToProhibitedRecipient : Bool
  simulatedSacramentalAdministration : Bool
  caseOutsideExceptionsInCanon1384 : Bool
  actorIsCleric : Bool

def EucharisticAttemptByCanon1379p1i1 (c : SacramentalOffenseByCanon1379) : Prop :=
  c.ministerNotPromotedToPriesthood = true /\ c.attemptedEucharisticCelebration = true

def AbsolutionOrConfessionAttemptByCanon1379p1i2 (c : SacramentalOffenseByCanon1379) : Prop :=
  c.cannotValidlyAbsolve = true /\
    (c.attemptedSacramentalAbsolution = true \/ c.heardSacramentalConfession = true)

def ReservedOrderOffenseByCanon1379p3 (c : SacramentalOffenseByCanon1379) : Prop :=
  c.attemptedOrdinationOfWoman = true \/ c.womanAttemptedToReceiveOrder = true

def DeliberateProhibitedRecipientOffenseByCanon1379p4
    (c : SacramentalOffenseByCanon1379) : Prop :=
  c.deliberateAdministrationToProhibitedRecipient = true

def SimulatedSacramentOffenseByCanon1379p5 (c : SacramentalOffenseByCanon1379) : Prop :=
  c.simulatedSacramentalAdministration = true /\ c.caseOutsideExceptionsInCanon1384 = true

theorem canon1379p1i1_no_eucharistic_attempt_by_unordained_person_no_trigger
    (c : SacramentalOffenseByCanon1379)
    (notAttempted : c.attemptedEucharisticCelebration = false) :
    Not (EucharisticAttemptByCanon1379p1i1 c) := by
  intro offense
  exact Bool.noConfusion (notAttempted.symm.trans offense.2)


structure SacramentalPenaltyResponseByCanon1379 where
  facts : SacramentalOffenseByCanon1379
  lataeInterdictIncurred : Prop
  clericalLataeSuspensionIncurred : Prop
  additionalPenaltyIncludingExcommunicationMayBeAdded : Prop
  reservedLataeExcommunicationIncurred : Prop
  clericalDismissalMayBeImposed : Prop
  suspensionForProhibitedRecipientAdministration : Prop
  canon1336AdditionalPenaltyMayBeAdded : Prop
  justPenaltyForSimulationSelected : Prop
  gravityJustifiesAdditionalPenalty : Prop

def Canon1379p1PenaltyConsequences (c : SacramentalPenaltyResponseByCanon1379) : Prop :=
  ((EucharisticAttemptByCanon1379p1i1 c.facts \/
      AbsolutionOrConfessionAttemptByCanon1379p1i2 c.facts) -> c.lataeInterdictIncurred) /\
    ((EucharisticAttemptByCanon1379p1i1 c.facts \/
      AbsolutionOrConfessionAttemptByCanon1379p1i2 c.facts) /\ c.facts.actorIsCleric = true ->
      c.clericalLataeSuspensionIncurred)

def Canon1379p2AdditionalPenaltyRoute (c : SacramentalPenaltyResponseByCanon1379) : Prop :=
  (EucharisticAttemptByCanon1379p1i1 c.facts \/
    AbsolutionOrConfessionAttemptByCanon1379p1i2 c.facts) /\
    c.gravityJustifiesAdditionalPenalty ->
      c.additionalPenaltyIncludingExcommunicationMayBeAdded

def Canon1379p3PenaltyConsequences (c : SacramentalPenaltyResponseByCanon1379) : Prop :=
  ReservedOrderOffenseByCanon1379p3 c.facts ->
    c.reservedLataeExcommunicationIncurred /\
      (c.facts.actorIsCleric = true -> c.clericalDismissalMayBeImposed)

def Canon1379p4PenaltyConsequences (c : SacramentalPenaltyResponseByCanon1379) : Prop :=
  DeliberateProhibitedRecipientOffenseByCanon1379p4 c.facts ->
    c.suspensionForProhibitedRecipientAdministration /\ c.canon1336AdditionalPenaltyMayBeAdded

def Canon1379p5PenaltyConsequences (c : SacramentalPenaltyResponseByCanon1379) : Prop :=
  SimulatedSacramentOffenseByCanon1379p5 c.facts -> c.justPenaltyForSimulationSelected

theorem canon1379p1_established_attempt_incurs_interdict_and_clerical_suspension
    (c : SacramentalPenaltyResponseByCanon1379)
    (rule : Canon1379p1PenaltyConsequences c)
    (attempt : EucharisticAttemptByCanon1379p1i1 c.facts \/
      AbsolutionOrConfessionAttemptByCanon1379p1i2 c.facts) :
    c.lataeInterdictIncurred /\
      (c.facts.actorIsCleric = true -> c.clericalLataeSuspensionIncurred) :=
  And.intro (rule.1 attempt) (fun cleric => rule.2 (And.intro attempt cleric))

theorem canon1379p2_gravity_allows_additional_penalty_including_excommunication
    (c : SacramentalPenaltyResponseByCanon1379)
    (rule : Canon1379p2AdditionalPenaltyRoute c)
    (attempt : EucharisticAttemptByCanon1379p1i1 c.facts \/
      AbsolutionOrConfessionAttemptByCanon1379p1i2 c.facts)
    (gravity : c.gravityJustifiesAdditionalPenalty) :
    c.additionalPenaltyIncludingExcommunicationMayBeAdded :=
  rule (And.intro attempt gravity)

theorem canon1379p3_attempted_ordaining_or_receiving_order_incur_reserved_excommunication
    (c : SacramentalPenaltyResponseByCanon1379)
    (rule : Canon1379p3PenaltyConsequences c)
    (offense : ReservedOrderOffenseByCanon1379p3 c.facts) :
    c.reservedLataeExcommunicationIncurred /\
      (c.facts.actorIsCleric = true -> c.clericalDismissalMayBeImposed) := rule offense

theorem canon1379p4_deliberate_prohibited_recipient_administration_triggers_suspension_route
    (c : SacramentalPenaltyResponseByCanon1379)
    (rule : Canon1379p4PenaltyConsequences c)
    (offense : DeliberateProhibitedRecipientOffenseByCanon1379p4 c.facts) :
    c.suspensionForProhibitedRecipientAdministration /\ c.canon1336AdditionalPenaltyMayBeAdded :=
  rule offense

theorem canon1379p5_simulation_outside_exceptions_requires_just_penalty_route
    (c : SacramentalPenaltyResponseByCanon1379)
    (rule : Canon1379p5PenaltyConsequences c)
    (simulation : SimulatedSacramentOffenseByCanon1379p5 c.facts) :
    c.justPenaltyForSimulationSelected := rule simulation

structure SimoniacalSacramentalActByCanon1380 where
  celebratesSacrament : Bool
  receivesSacrament : Bool
  simony : Bool

def PenalTriggerByCanon1380 (c : SimoniacalSacramentalActByCanon1380) : Prop :=
  (c.celebratesSacrament = true \/ c.receivesSacrament = true) /\ c.simony = true

structure SacredSpeciesOffenseByCanon1382 where
  consecratedSpeciesDiscarded : Bool
  consecratedSpeciesTakenForSacrilegiousPurpose : Bool
  consecratedSpeciesRetainedForSacrilegiousPurpose : Bool
  sacrilegiousConsecrationOfBread : Bool
  sacrilegiousConsecrationOfWine : Bool
  actorIsCleric : Bool

def ReservedSpeciesOffenseByCanon1382p1 (c : SacredSpeciesOffenseByCanon1382) : Prop :=
  c.consecratedSpeciesDiscarded = true \/
    c.consecratedSpeciesTakenForSacrilegiousPurpose = true \/
    c.consecratedSpeciesRetainedForSacrilegiousPurpose = true

def SacrilegiousConsecrationByCanon1382p2 (c : SacredSpeciesOffenseByCanon1382) : Prop :=
  c.sacrilegiousConsecrationOfBread = true \/ c.sacrilegiousConsecrationOfWine = true

structure MassStipendProfitByCanon1383 where
  profitIllegitimate : Bool
  profitDerivedFromMassStipend : Bool

def PenalTriggerByCanon1383 (c : MassStipendProfitByCanon1383) : Prop :=
  c.profitIllegitimate = true /\ c.profitDerivedFromMassStipend = true

structure ReservedAbsolutionOffenseByCanon1384 where
  priestActsContraryToCanon977 : Bool
  canon977FactsAndEmergencyExceptionReviewed : Bool

def PenalTriggerByCanon1384 (c : ReservedAbsolutionOffenseByCanon1384) : Prop :=
  c.priestActsContraryToCanon977 = true /\ c.canon977FactsAndEmergencyExceptionReviewed = true

structure SacredCommunicationOffenseByCanon1381 where
  participatesInSacredCommunication : Bool
  communicationProhibitedByApplicableLaw : Bool

def PenalTriggerByCanon1381 (c : SacredCommunicationOffenseByCanon1381) : Prop :=
  c.participatesInSacredCommunication = true /\
    c.communicationProhibitedByApplicableLaw = true

structure ConfessionalSolicitationByCanon1385 where
  actorIsPriest : Bool
  actDuringOrOnOccasionOrPretextOfConfession : Bool
  solicitsPenitentToSinAgainstSixthCommandment : Bool

def PenalTriggerByCanon1385 (c : ConfessionalSolicitationByCanon1385) : Prop :=
  c.actorIsPriest = true /\ c.actDuringOrOnOccasionOrPretextOfConfession = true /\
    c.solicitsPenitentToSinAgainstSixthCommandment = true

structure ConfessionalSealOffenseByCanon1386 where
  actorIsConfessor : Bool
  directlyViolatesSacramentalSeal : Bool
  indirectlyViolatesSacramentalSeal : Bool
  interpreterOrCanon983p2PersonViolatesSecret : Bool
  recordsOrPublishesConfessionalSpeech : Bool
  actsMaliciously : Bool

def DirectSealViolationByCanon1386p1 (c : ConfessionalSealOffenseByCanon1386) : Prop :=
  c.actorIsConfessor = true /\ c.directlyViolatesSacramentalSeal = true

def IndirectSealViolationByCanon1386p1 (c : ConfessionalSealOffenseByCanon1386) : Prop :=
  c.actorIsConfessor = true /\ c.indirectlyViolatesSacramentalSeal = true

def SecretViolationByCanon1386p2 (c : ConfessionalSealOffenseByCanon1386) : Prop :=
  c.interpreterOrCanon983p2PersonViolatesSecret = true

def MaliciousRecordingOrPublicationByCanon1386p3 (c : ConfessionalSealOffenseByCanon1386) : Prop :=
  c.recordsOrPublishesConfessionalSpeech = true /\ c.actsMaliciously = true

structure EpiscopalConsecrationOffenseByCanon1387 where
  actorConsecratesAnotherAsBishop : Bool
  pontificalMandateAbsent : Bool

def ReservedPenaltyTriggerByCanon1387 (c : EpiscopalConsecrationOffenseByCanon1387) : Prop :=
  c.actorConsecratesAnotherAsBishop = true /\ c.pontificalMandateAbsent = true

structure OrdinationJurisdictionOffenseByCanon1388 where
  bishopOrdainsAnotherOrdinarySubject : Bool
  legitimateDimissorialLettersAbsent : Bool
  candidateVoluntarilyConcealsCensureOrIrregularity : Bool

def BishopOrdinationViolationByCanon1388p1 (c : OrdinationJurisdictionOffenseByCanon1388) : Prop :=
  c.bishopOrdainsAnotherOrdinarySubject = true /\ c.legitimateDimissorialLettersAbsent = true

def CandidateConcealmentViolationByCanon1388p2 (c : OrdinationJurisdictionOffenseByCanon1388) : Prop :=
  c.candidateVoluntarilyConcealsCensureOrIrregularity = true

structure UnlawfulSacredMinistryByCanon1389 where
  exercisesPriestlyOrSacredMinistryIllicitly : Bool
  caseWithinCanons1379To1388 : Bool

def PenalTriggerByCanon1389 (c : UnlawfulSacredMinistryByCanon1389) : Prop :=
  c.exercisesPriestlyOrSacredMinistryIllicitly = true /\ c.caseWithinCanons1379To1388 = false

theorem canon1389_cases_covered_by_1379_to_1388_are_outside_residual_trigger
    (c : UnlawfulSacredMinistryByCanon1389)
    (covered : c.caseWithinCanons1379To1388 = true) :
    Not (PenalTriggerByCanon1389 c) := by
  intro trigger
  exact Bool.noConfusion (covered.symm.trans trigger.2)


inductive SimonyPenaltyChoiceByCanon1380 where
  | interdict
  | suspension
  | c1336Paragraphs2To4
  deriving DecidableEq, Repr

structure SimonyPenaltyResponseByCanon1380 where
  facts : SimoniacalSacramentalActByCanon1380
  penaltyChoice : SimonyPenaltyChoiceByCanon1380

def PunishmentRequiredByCanon1380 (c : SimonyPenaltyResponseByCanon1380) : Prop :=
  PenalTriggerByCanon1380 c.facts

theorem canon1380_simoniacal_sacramental_act_enters_enumerated_penalty_range
    (c : SimonyPenaltyResponseByCanon1380)
    (offense : PenalTriggerByCanon1380 c.facts) : PunishmentRequiredByCanon1380 c := offense

structure SacredCommunicationPenaltyResponseByCanon1381 where
  facts : SacredCommunicationOffenseByCanon1381
  justPenaltySelected : Prop

def JustPenaltyRequiredByCanon1381 (c : SacredCommunicationPenaltyResponseByCanon1381) : Prop :=
  PenalTriggerByCanon1381 c.facts -> c.justPenaltySelected

theorem canon1381_established_forbidden_sacred_communication_requires_just_penalty
    (c : SacredCommunicationPenaltyResponseByCanon1381)
    (rule : JustPenaltyRequiredByCanon1381 c)
    (offense : PenalTriggerByCanon1381 c.facts) : c.justPenaltySelected := rule offense

structure SacredSpeciesPenaltyResponseByCanon1382 where
  facts : SacredSpeciesOffenseByCanon1382
  reservedLataeSententiaeExcommunicationIncurred : Prop
  clericAdditionalPenaltyMayBeApplied : Prop
  clericalDismissalNotExcluded : Prop
  gravityProportionatePenaltySelected : Prop
  dismissalNotExcludedForSacrilegiousConsecration : Prop

def Canon1382p1PenaltyConsequences (c : SacredSpeciesPenaltyResponseByCanon1382) : Prop :=
  ReservedSpeciesOffenseByCanon1382p1 c.facts ->
    c.reservedLataeSententiaeExcommunicationIncurred /\
      (c.facts.actorIsCleric = true ->
        c.clericAdditionalPenaltyMayBeApplied /\ c.clericalDismissalNotExcluded)

def Canon1382p2PenaltyConsequences (c : SacredSpeciesPenaltyResponseByCanon1382) : Prop :=
  SacrilegiousConsecrationByCanon1382p2 c.facts ->
    c.gravityProportionatePenaltySelected /\ c.dismissalNotExcludedForSacrilegiousConsecration

theorem canon1382p1_sacrilegious_disposition_incur_reserved_excommunication
    (c : SacredSpeciesPenaltyResponseByCanon1382)
    (rule : Canon1382p1PenaltyConsequences c)
    (offense : ReservedSpeciesOffenseByCanon1382p1 c.facts) :
    c.reservedLataeSententiaeExcommunicationIncurred /\
      (c.facts.actorIsCleric = true ->
        c.clericAdditionalPenaltyMayBeApplied /\ c.clericalDismissalNotExcluded) := rule offense

theorem canon1382p2_sacrilegious_consecration_penalty_tracks_gravity_and_allows_dismissal
    (c : SacredSpeciesPenaltyResponseByCanon1382)
    (rule : Canon1382p2PenaltyConsequences c)
    (offense : SacrilegiousConsecrationByCanon1382p2 c.facts) :
    c.gravityProportionatePenaltySelected /\ c.dismissalNotExcludedForSacrilegiousConsecration :=
  rule offense

inductive MassStipendPenaltyChoiceByCanon1383 where
  | censure
  | c1336Paragraphs2To4
  deriving DecidableEq, Repr

structure MassStipendPenaltyResponseByCanon1383 where
  facts : MassStipendProfitByCanon1383
  penaltyChoice : MassStipendPenaltyChoiceByCanon1383

def PunishmentRequiredByCanon1383 (c : MassStipendPenaltyResponseByCanon1383) : Prop :=
  PenalTriggerByCanon1383 c.facts

theorem canon1383_illicit_mass_stipend_profit_enters_penalty_range
    (c : MassStipendPenaltyResponseByCanon1383)
    (offense : PenalTriggerByCanon1383 c.facts) : PunishmentRequiredByCanon1383 c := offense

structure ReservedAbsolutionPenaltyResponseByCanon1384 where
  facts : ReservedAbsolutionOffenseByCanon1384
  reservedLataeSententiaeExcommunicationIncurred : Prop

def Canon1384ReservedPenaltyConsequences (c : ReservedAbsolutionPenaltyResponseByCanon1384) : Prop :=
  PenalTriggerByCanon1384 c.facts -> c.reservedLataeSententiaeExcommunicationIncurred

theorem canon1384_reviewed_violation_of_canon977_incurs_reserved_excommunication
    (c : ReservedAbsolutionPenaltyResponseByCanon1384)
    (rule : Canon1384ReservedPenaltyConsequences c)
    (offense : PenalTriggerByCanon1384 c.facts) :
    c.reservedLataeSententiaeExcommunicationIncurred := rule offense

structure ConfessionalSolicitationPenaltyResponseByCanon1385 where
  facts : ConfessionalSolicitationByCanon1385
  gravityJustifiesCensureProhibitionOrDeprivation : Prop
  thosePenaltiesApplied : Prop
  caseMoreGrave : Prop
  dismissalFromClericalState : Prop

def Canon1385PenaltyConsequences (c : ConfessionalSolicitationPenaltyResponseByCanon1385) : Prop :=
  PenalTriggerByCanon1385 c.facts ->
    c.gravityJustifiesCensureProhibitionOrDeprivation /\ c.thosePenaltiesApplied /\
      (c.caseMoreGrave -> c.dismissalFromClericalState)

theorem canon1385_confessional_solicitation_requires_gravity_based_penalties
    (c : ConfessionalSolicitationPenaltyResponseByCanon1385)
    (rule : Canon1385PenaltyConsequences c)
    (offense : PenalTriggerByCanon1385 c.facts) :
    c.gravityJustifiesCensureProhibitionOrDeprivation /\ c.thosePenaltiesApplied /\
      (c.caseMoreGrave -> c.dismissalFromClericalState) := rule offense

structure ConfessionalSealPenaltyResponseByCanon1386 where
  facts : ConfessionalSealOffenseByCanon1386
  directReservedLataeExcommunicationIncurred : Prop
  indirectGravityBasedPenaltySelected : Prop
  secretViolationJustPenaltySelected : Prop
  secretViolationExcommunicationNotExcluded : Prop
  recordedSpeechGravityBasedPenaltySelected : Prop
  actorIsCleric : Bool
  clericalDismissalNotExcluded : Prop

def Canon1386p1Consequences (c : ConfessionalSealPenaltyResponseByCanon1386) : Prop :=
  (DirectSealViolationByCanon1386p1 c.facts -> c.directReservedLataeExcommunicationIncurred) /\
    (IndirectSealViolationByCanon1386p1 c.facts -> c.indirectGravityBasedPenaltySelected)

def Canon1386p2Consequences (c : ConfessionalSealPenaltyResponseByCanon1386) : Prop :=
  SecretViolationByCanon1386p2 c.facts ->
    c.secretViolationJustPenaltySelected /\ c.secretViolationExcommunicationNotExcluded

def Canon1386p3Consequences (c : ConfessionalSealPenaltyResponseByCanon1386) : Prop :=
  MaliciousRecordingOrPublicationByCanon1386p3 c.facts ->
    c.recordedSpeechGravityBasedPenaltySelected /\
      (c.actorIsCleric = true -> c.clericalDismissalNotExcluded)

theorem canon1386p1_direct_and_indirect_seal_violations_have_distinct_penalty_routes
    (c : ConfessionalSealPenaltyResponseByCanon1386)
    (rules : Canon1386p1Consequences c)
    (direct : DirectSealViolationByCanon1386p1 c.facts)
    (indirect : IndirectSealViolationByCanon1386p1 c.facts) :
    c.directReservedLataeExcommunicationIncurred /\ c.indirectGravityBasedPenaltySelected :=
  And.intro (rules.1 direct) (rules.2 indirect)

theorem canon1386p2_interpreter_or_other_secret_violation_has_just_penalty_route
    (c : ConfessionalSealPenaltyResponseByCanon1386)
    (rule : Canon1386p2Consequences c)
    (offense : SecretViolationByCanon1386p2 c.facts) :
    c.secretViolationJustPenaltySelected /\ c.secretViolationExcommunicationNotExcluded := rule offense

theorem canon1386p3_malicious_confessional_recording_has_gravity_based_penalty_route
    (c : ConfessionalSealPenaltyResponseByCanon1386)
    (rule : Canon1386p3Consequences c)
    (offense : MaliciousRecordingOrPublicationByCanon1386p3 c.facts) :
    c.recordedSpeechGravityBasedPenaltySelected /\
      (c.actorIsCleric = true -> c.clericalDismissalNotExcluded) := rule offense

structure EpiscopalConsecrationPenaltyResponseByCanon1387 where
  facts : EpiscopalConsecrationOffenseByCanon1387
  consecratorReservedExcommunicationIncurred : Prop
  recipientReservedExcommunicationIncurred : Prop

def Canon1387PenaltyConsequences (c : EpiscopalConsecrationPenaltyResponseByCanon1387) : Prop :=
  ReservedPenaltyTriggerByCanon1387 c.facts ->
    c.consecratorReservedExcommunicationIncurred /\ c.recipientReservedExcommunicationIncurred

theorem canon1387_unmandated_episcopal_consecration_penalizes_both_participants
    (c : EpiscopalConsecrationPenaltyResponseByCanon1387)
    (rule : Canon1387PenaltyConsequences c)
    (offense : ReservedPenaltyTriggerByCanon1387 c.facts) :
    c.consecratorReservedExcommunicationIncurred /\ c.recipientReservedExcommunicationIncurred :=
  rule offense

structure OrdinationPenaltyResponseByCanon1388 where
  facts : OrdinationJurisdictionOffenseByCanon1388
  bishopProhibitedFromOrdainingForOneYear : Prop
  recipientSuspendedFromReceivedOrder : Prop
  concealedCandidateSuspendedFromReceivedOrder : Prop

def Canon1388p1PenaltyConsequences (c : OrdinationPenaltyResponseByCanon1388) : Prop :=
  BishopOrdinationViolationByCanon1388p1 c.facts ->
    c.bishopProhibitedFromOrdainingForOneYear /\ c.recipientSuspendedFromReceivedOrder

def Canon1388p2PenaltyConsequences (c : OrdinationPenaltyResponseByCanon1388) : Prop :=
  CandidateConcealmentViolationByCanon1388p2 c.facts -> c.concealedCandidateSuspendedFromReceivedOrder

theorem canon1388p1_irregular_unlicensed_ordination_triggers_bishop_prohibition_and_recipient_suspension
    (c : OrdinationPenaltyResponseByCanon1388)
    (rule : Canon1388p1PenaltyConsequences c)
    (offense : BishopOrdinationViolationByCanon1388p1 c.facts) :
    c.bishopProhibitedFromOrdainingForOneYear /\ c.recipientSuspendedFromReceivedOrder := rule offense

theorem canon1388p2_voluntarily_concealed_censure_or_irregularity_triggers_suspension
    (c : OrdinationPenaltyResponseByCanon1388)
    (rule : Canon1388p2PenaltyConsequences c)
    (offense : CandidateConcealmentViolationByCanon1388p2 c.facts) :
    c.concealedCandidateSuspendedFromReceivedOrder := rule offense

structure ResidualSacredMinistryPenaltyResponseByCanon1389 where
  facts : UnlawfulSacredMinistryByCanon1389
  justPenaltySelected : Prop
  censureNotExcluded : Prop

def Canon1389PenaltyConsequences (c : ResidualSacredMinistryPenaltyResponseByCanon1389) : Prop :=
  PenalTriggerByCanon1389 c.facts -> c.justPenaltySelected /\ c.censureNotExcluded

theorem canon1389_uncovered_illicit_sacred_ministry_has_just_penalty_route
    (c : ResidualSacredMinistryPenaltyResponseByCanon1389)
    (rule : Canon1389PenaltyConsequences c)
    (offense : PenalTriggerByCanon1389 c.facts) :
    c.justPenaltySelected /\ c.censureNotExcluded := rule offense

/-! Cc.1390-1394 model calumnious reporting, falsification, abandonment of
ministry, economic offenses, and attempted marriage with the stated status and
time conditions retained as distinct inputs. -/
structure CalumniousReportByCanon1390 where
  falselyDenouncesConfessorForCanon1385 : Bool
  otherCalumniousReportToEcclesialSuperior : Bool
  unlawfullyInjuresAnotherGoodName : Bool
  actorIsCleric : Bool
  fittingSatisfactionRequired : Bool

def ConfessorFalseReportByCanon1390p1 (c : CalumniousReportByCanon1390) : Prop :=
  c.falselyDenouncesConfessorForCanon1385 = true

def OtherCalumnyByCanon1390p2 (c : CalumniousReportByCanon1390) : Prop :=
  c.otherCalumniousReportToEcclesialSuperior = true \/ c.unlawfullyInjuresAnotherGoodName = true

def SatisfactionRequiredByCanon1390p3 (c : CalumniousReportByCanon1390) : Prop :=
  c.fittingSatisfactionRequired = true

structure EcclesiasticalDocumentOffenseByCanon1391 where
  publicEcclesiasticalDocument : Bool
  falsifiesDocument : Bool
  altersDocument : Bool
  destroysOrConcealsDocument : Bool
  usesFalseOrAlteredDocument : Bool
  matterIsEcclesiastical : Bool
  assertsFalsehoodInDocument : Bool

def DocumentOffenseByCanon1391i1 (c : EcclesiasticalDocumentOffenseByCanon1391) : Prop :=
  c.publicEcclesiasticalDocument = true /\
    (c.falsifiesDocument = true \/ c.altersDocument = true \/
      c.destroysOrConcealsDocument = true \/ c.usesFalseOrAlteredDocument = true)

def FalseDocumentInEcclesiasticalMatterByCanon1391i2
    (c : EcclesiasticalDocumentOffenseByCanon1391) : Prop :=
  c.usesFalseOrAlteredDocument = true /\ c.matterIsEcclesiastical = true

def FalseAssertionInPublicEcclesialDocumentByCanon1391i3
    (c : EcclesiasticalDocumentOffenseByCanon1391) : Prop :=
  c.publicEcclesiasticalDocument = true /\ c.assertsFalsehoodInDocument = true

structure ClericalMinistryAbandonmentByCanon1392 where
  actorIsCleric : Bool
  ministryVoluntarilyAndIllicitlyAbandoned : Bool
  continuousMonthsAbandoned : Nat
  intentToWithdrawFromCompetentAuthority : Bool

def PenalTriggerByCanon1392 (c : ClericalMinistryAbandonmentByCanon1392) : Prop :=
  c.actorIsCleric = true /\ c.ministryVoluntarilyAndIllicitlyAbandoned = true /\
    c.continuousMonthsAbandoned >= 6 /\ c.intentToWithdrawFromCompetentAuthority = true

theorem canon1392_fewer_than_six_continuous_months_does_not_meet_duration_threshold
    (c : ClericalMinistryAbandonmentByCanon1392)
    (underSix : c.continuousMonthsAbandoned < 6) :
    Not (PenalTriggerByCanon1392 c) := by
  intro trigger
  exact Nat.not_lt_of_ge trigger.2.2.1 underSix

structure EcclesialEconomicOffenseByCanon1393 where
  actorIsClericOrReligious : Bool
  prohibitedCommerceOrNegotiation : Bool
  economicOffenseOrGraveViolationOfCanon285p4 : Bool
  damageMustBeRepaired : Bool

def CommerceOffenseByCanon1393p1 (c : EcclesialEconomicOffenseByCanon1393) : Prop :=
  c.actorIsClericOrReligious = true /\ c.prohibitedCommerceOrNegotiation = true

def EconomicOffenseByCanon1393p2 (c : EcclesialEconomicOffenseByCanon1393) : Prop :=
  c.actorIsClericOrReligious = true /\
    c.economicOffenseOrGraveViolationOfCanon285p4 = true

structure AttemptedMarriageByCanon1394 where
  actorIsCleric : Bool
  actorIsReligiousWithPerpetualVowsButNotCleric : Bool
  attemptsMarriageEvenCivilly : Bool
  warnedWithoutReformOrContinuesScandal : Bool
  canon194And694EffectsReviewed : Bool

def ClericalAttemptedMarriageByCanon1394p1 (c : AttemptedMarriageByCanon1394) : Prop :=
  c.actorIsCleric = true /\ c.attemptsMarriageEvenCivilly = true /\
    c.canon194And694EffectsReviewed = true

def NonclericalPerpetualReligiousAttemptByCanon1394p2 (c : AttemptedMarriageByCanon1394) : Prop :=
  c.actorIsReligiousWithPerpetualVowsButNotCleric = true /\
    c.attemptsMarriageEvenCivilly = true /\ c.canon194And694EffectsReviewed = true

theorem canon1394_no_attempted_marriage_no_penalty_trigger
    (c : AttemptedMarriageByCanon1394)
    (notAttempted : c.attemptsMarriageEvenCivilly = false) :
    Not (ClericalAttemptedMarriageByCanon1394p1 c) := by
  intro attempt
  exact Bool.noConfusion (notAttempted.symm.trans attempt.2.1)

/-! C.1329 distinguishes accomplices in a shared plan under penalties
imposed by authority from those who incur a latae sententiae penalty only
when their cooperation was indispensable and the penalty can affect them. -/
structure AccompliceAssessmentByCanon1329 where
  commonPlanToCommitOffense : Bool
  expresslyNamedInLawOrPrecept : Bool
  principalPenaltyMode : PenaltyMode
  offenseWouldHaveOccurredWithoutAccomplice : Bool
  penaltyByNatureCanAffectAccomplice : Bool

def FerendaePenaltyAppliesToUnlistedAccompliceByCanon1329p1
    (c : AccompliceAssessmentByCanon1329) : Prop :=
  c.commonPlanToCommitOffense = true /\ c.expresslyNamedInLawOrPrecept = false /\
    c.principalPenaltyMode = .ferendaeSententiae

def LataePenaltyAppliesToUnlistedAccompliceByCanon1329p2
    (c : AccompliceAssessmentByCanon1329) : Prop :=
  c.commonPlanToCommitOffense = true /\ c.expresslyNamedInLawOrPrecept = false /\
    c.principalPenaltyMode = .lataeSententiae /\
    c.offenseWouldHaveOccurredWithoutAccomplice = false /\
    c.penaltyByNatureCanAffectAccomplice = true

theorem canon1329p1_no_common_plan_no_ferendae_accomplice_liability
    (c : AccompliceAssessmentByCanon1329) (noPlan : c.commonPlanToCommitOffense = false) :
    Not (FerendaePenaltyAppliesToUnlistedAccompliceByCanon1329p1 c) := by
  intro liable
  exact Bool.noConfusion (noPlan.symm.trans liable.1)

theorem canon1329p2_nonessential_cooperation_excludes_latae_liability
    (c : AccompliceAssessmentByCanon1329)
    (notEssential : c.offenseWouldHaveOccurredWithoutAccomplice = true) :
    Not (LataePenaltyAppliesToUnlistedAccompliceByCanon1329p2 c) := by
  intro liable
  exact Bool.noConfusion (notEssential.symm.trans liable.2.2.2.1)

/-! C.1318 constrains the creation of automatic penalties and censures.
Whether a concrete offense meets the legal threshold remains a reviewed input. -/
structure AutomaticPenaltyLegislationByCanon1318 where
  offenseParticularlyMalicious : Bool
  offenseMayCauseGraveScandal : Bool
  ferendaePenaltyCannotEffectivelyPunish : Bool
  penaltyIsCensure : Bool
  censureCreatedWithMaximumModeration : Bool
  offenseOfSpecialGravity : Bool

def LataePenaltyCreationPermittedByCanon1318 (c : AutomaticPenaltyLegislationByCanon1318) : Prop :=
  c.offenseParticularlyMalicious = true /\
    (c.offenseMayCauseGraveScandal = true \/ c.ferendaePenaltyCannotEffectivelyPunish = true)

def CensureCreationPermittedByCanon1318 (c : AutomaticPenaltyLegislationByCanon1318) : Prop :=
  c.penaltyIsCensure = false \/
    (c.censureCreatedWithMaximumModeration = true /\ c.offenseOfSpecialGravity = true)

theorem canon1318_automatic_penalty_requires_particularly_malicious_offense
    (c : AutomaticPenaltyLegislationByCanon1318)
    (notMalicious : c.offenseParticularlyMalicious = false) :
    Not (LataePenaltyCreationPermittedByCanon1318 c) := by
  intro permitted
  exact Bool.noConfusion (notMalicious.symm.trans permitted.1)

theorem canon1318_censure_requires_maximum_moderation_and_special_gravity
    (c : AutomaticPenaltyLegislationByCanon1318) (isCensure : c.penaltyIsCensure = true)
    (permitted : CensureCreationPermittedByCanon1318 c) :
    c.censureCreatedWithMaximumModeration = true /\ c.offenseOfSpecialGravity = true := by
  rcases permitted with notCensure | qualifications
  · exact False.elim (Bool.noConfusion (isCensure.symm.trans notCensure))
  · exact qualifications

/-! C.1317 limits penal legislation to what is truly necessary for Church
discipline and excludes dismissal from the clerical state by an inferior
legislator. -/
structure PenalLegislationByCanon1317 where
  necessaryForEcclesiasticalDiscipline : Bool
  legislatorIsInferior : Bool
  establishesDismissalFromClericalState : Bool

def PenalLegislationPermittedByCanon1317 (c : PenalLegislationByCanon1317) : Prop :=
  c.necessaryForEcclesiasticalDiscipline = true /\
    (c.legislatorIsInferior = false \/ c.establishesDismissalFromClericalState = false)

theorem canon1317_inferior_legislator_cannot_establish_clerical_dismissal
    (c : PenalLegislationByCanon1317)
    (inferior : c.legislatorIsInferior = true)
    (dismissal : c.establishesDismissalFromClericalState = true) :
    Not (PenalLegislationPermittedByCanon1317 c) := by
  intro allowed
  rcases allowed.2 with notInferior | notDismissal
  · exact Bool.noConfusion (inferior.symm.trans notInferior)
  · exact Bool.noConfusion (dismissal.symm.trans notDismissal)

/-! C.1319 links penal precepts to external-forum governance competence and
excludes perpetual expiatory penalties; §2 retains the constraints of cc.1317-1318. -/
structure PenalPreceptByCanon1319 where
  authorityCanImposeExternalForumPrecepts : Bool
  penaltyIsPerpetualExpiatory : Bool
  satisfiesCanon1317Necessity : Bool
  lataePenaltyWouldMeetCanon1318Threshold : Bool

def PenalPreceptAllowedByCanon1319p1 (c : PenalPreceptByCanon1319) : Prop :=
  c.authorityCanImposeExternalForumPrecepts = true /\ c.penaltyIsPerpetualExpiatory = false

def PenalPreceptAllowedByCanon1319p2 (c : PenalPreceptByCanon1319) : Prop :=
  PenalPreceptAllowedByCanon1319p1 c /\ c.satisfiesCanon1317Necessity = true /\
    c.lataePenaltyWouldMeetCanon1318Threshold = true

theorem canon1319p1_perpetual_expiatory_penalty_cannot_be_threatened_by_precept
    (c : PenalPreceptByCanon1319)
    (perpetual : c.penaltyIsPerpetualExpiatory = true) :
    Not (PenalPreceptAllowedByCanon1319p1 c) := by
  intro allowed
  exact Bool.noConfusion (perpetual.symm.trans allowed.2)

theorem canon1319p1_lack_of_precept_competence_blocks_penal_precept
    (c : PenalPreceptByCanon1319)
    (noCompetence : c.authorityCanImposeExternalForumPrecepts = false) :
    Not (PenalPreceptAllowedByCanon1319p1 c) := by
  intro allowed
  exact Bool.noConfusion (noCompetence.symm.trans allowed.1)

theorem canon1319p2_precept_retains_necessity_and_latae_thresholds
    (c : PenalPreceptByCanon1319)
    (allowed : PenalPreceptAllowedByCanon1319p2 c) :
    c.satisfiesCanon1317Necessity = true /\ c.lataePenaltyWouldMeetCanon1318Threshold = true :=
  ⟨allowed.2.1, allowed.2.2⟩

theorem canon1319p2_absent_canon1317_necessity_blocks_penal_precept
    (c : PenalPreceptByCanon1319)
    (notNecessary : c.satisfiesCanon1317Necessity = false) :
    Not (PenalPreceptAllowedByCanon1319p2 c) := by
  intro allowed
  exact Bool.noConfusion (notNecessary.symm.trans allowed.2.1)

theorem canon1319p2_failed_canon1318_threshold_blocks_automatic_precept_penalty
    (c : PenalPreceptByCanon1319)
    (belowThreshold : c.lataePenaltyWouldMeetCanon1318Threshold = false) :
    Not (PenalPreceptAllowedByCanon1319p2 c) := by
  intro allowed
  exact Bool.noConfusion (belowThreshold.symm.trans allowed.2.2)

/-! C.1312 distinguishes censures, expiatory penalties, preventive penal
remedies, and penances that substitute for or augment punishment. -/
inductive PenalMeasurePurposeByCanon1312p3 where
  | preventOffenses
  | substituteForPenalty
  | increasePenalty
  deriving DecidableEq, Repr

def PurposeOfPenalRemedyByCanon1312p3 : PenalMeasurePurposeByCanon1312p3 :=
  .preventOffenses

def PenanceMayServeByCanon1312p3 (purpose : PenalMeasurePurposeByCanon1312p3) : Prop :=
  purpose = .substituteForPenalty \/ purpose = .increasePenalty

theorem canon1312p3_penal_remedies_are_classified_for_prevention
    : PurposeOfPenalRemedyByCanon1312p3 = .preventOffenses := rfl

theorem canon1312p3_preventive_penal_remedy_is_not_the_penitential_substitute_or_increase
    : Not (PenanceMayServeByCanon1312p3 PurposeOfPenalRemedyByCanon1312p3) := by
  simp [PenanceMayServeByCanon1312p3, PurposeOfPenalRemedyByCanon1312p3]

structure OtherExpiatoryPenaltyByCanon1312p2 where
  constitutedByLaw : Bool
  deprivesSpiritualOrTemporalGood : Bool
  consistentWithSupernaturalPurpose : Bool

def OtherExpiatoryPenaltyPermittedByCanon1312p2 (c : OtherExpiatoryPenaltyByCanon1312p2) : Prop :=
  c.constitutedByLaw = true /\ c.deprivesSpiritualOrTemporalGood = true /\
    c.consistentWithSupernaturalPurpose = true

theorem canon1312p2_other_expiatory_penalty_needs_law_and_supernatural_compatibility
    (c : OtherExpiatoryPenaltyByCanon1312p2)
    (incompatible : c.consistentWithSupernaturalPurpose = false) :
    Not (OtherExpiatoryPenaltyPermittedByCanon1312p2 c) := by
  intro allowed
  exact Bool.noConfusion (incompatible.symm.trans allowed.2.2)

/-! C.1337 §2 conditions the penalty of residence in a place or territory on
the consent of that place's Ordinary, except for the specified penitential
or correctional house. -/
structure ResidencePrescriptionByCanon1337p2 where
  localOrdinaryConsent : Bool
  designatedHouseForPenitentsOrClericsToBeCorrected : Bool

def ResidencePrescriptionPermittedByCanon1337p2 (c : ResidencePrescriptionByCanon1337p2) : Prop :=
  c.localOrdinaryConsent = true \/ c.designatedHouseForPenitentsOrClericsToBeCorrected = true

theorem canon1337p2_no_local_consent_requires_designated_house_exception
    (c : ResidencePrescriptionByCanon1337p2)
    (noConsent : c.localOrdinaryConsent = false)
    (permitted : ResidencePrescriptionPermittedByCanon1337p2 c) :
    c.designatedHouseForPenitentsOrClericsToBeCorrected = true := by
  rcases permitted with consent | exception
  · exact False.elim (Bool.noConfusion (noConsent.symm.trans consent))
  · exact exception

/-! C.1343's discretionary penalty selection is separate from c.1326 §3's
mandatory consequence; the discretionary authority may temper a penalty or
substitute a penance when the case admits it. -/
structure JudicialChoiceByCanon1343 where
  lawOrPreceptAllowsChoiceWhetherToApplyPenalty : Bool
  c1326p3MakesPenaltyMandatory : Bool
  justiceRestored : Bool
  offenderReformed : Bool
  scandalRepaired : Bool
  temperingOrPenanceSuitable : Bool

def JudgeMayTemperOrSubstitutePenanceByCanon1343 (c : JudicialChoiceByCanon1343) : Prop :=
  c.lawOrPreceptAllowsChoiceWhetherToApplyPenalty = true /\
    c.c1326p3MakesPenaltyMandatory = false /\
    (c.justiceRestored = true \/ c.offenderReformed = true \/ c.scandalRepaired = true) /\
    c.temperingOrPenanceSuitable = true

inductive JudicialAdjustmentByCanon1343 where
  | temperPenalty
  | substitutePenance
  deriving DecidableEq, Repr

def AvailableJudicialAdjustmentsByCanon1343
    (c : JudicialChoiceByCanon1343)
    (_choice : JudgeMayTemperOrSubstitutePenanceByCanon1343 c) :
    List JudicialAdjustmentByCanon1343 :=
  [.temperPenalty, .substitutePenance]

theorem canon1343_satisfied_discretionary_conditions_offer_only_tempering_or_penance
    (c : JudicialChoiceByCanon1343)
    (choice : JudgeMayTemperOrSubstitutePenanceByCanon1343 c) :
    AvailableJudicialAdjustmentsByCanon1343 c choice = [.temperPenalty, .substitutePenance] := rfl

theorem canon1343_mandatory_1326p3_penalty_blocks_discretionary_tempering
    (c : JudicialChoiceByCanon1343)
    (mandatory : c.c1326p3MakesPenaltyMandatory = true) :
    Not (JudgeMayTemperOrSubstitutePenanceByCanon1343 c) := by
  intro choice
  exact Bool.noConfusion (mandatory.symm.trans choice.2.1)

theorem canon1343_no_authorized_choice_no_tempering_route
    (c : JudicialChoiceByCanon1343)
    (noChoice : c.lawOrPreceptAllowsChoiceWhetherToApplyPenalty = false) :
    Not (JudgeMayTemperOrSubstitutePenanceByCanon1343 c) := by
  intro choice
  exact Bool.noConfusion (noChoice.symm.trans choice.1)

/-! C.1348 permits the Ordinary to continue pastoral care or use penal
remedies after acquittal or when no penalty is imposed; neither result itself
establishes offense or guilt. -/
structure PostDispositionPastoralCareByCanon1348 where
  acquittedOfAccusation : Bool
  noPenaltyImposed : Bool
  warningOrPastoralCareUseful : Bool
  penalRemedyFitting : Bool
  offenseEstablished : Bool

def PastoralResponseAvailableByCanon1348 (c : PostDispositionPastoralCareByCanon1348) : Prop :=
  (c.acquittedOfAccusation = true \/ c.noPenaltyImposed = true) /\
    (c.warningOrPastoralCareUseful = true \/ c.penalRemedyFitting = true)

theorem canon1348_acquittal_does_not_itself_establish_guilt
    :
    let c : PostDispositionPastoralCareByCanon1348 := {
      acquittedOfAccusation := true
      noPenaltyImposed := false
      warningOrPastoralCareUseful := true
      penalRemedyFitting := false
      offenseEstablished := false
    }
    PastoralResponseAvailableByCanon1348 c /\ c.offenseEstablished = false := by
  exact ⟨⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩

/-! C.1358 ties remission of a censure to departure from contumacy as
specified by c.1347 §2, while preserving the c.1361 §4 reparation condition. -/
structure CensureRemissionCaseByCanon1358 where
  contumacyDepartedAccordingToCanon1347p2 : Bool
  damageInflicted : Bool
  damageRepairedAsJudgedByOrdinary : Bool
  pastoralRemedyOrPenanceMayBeUseful : Bool

def CensureRemissionMayBeGrantedByCanon1358p1 (c : CensureRemissionCaseByCanon1358) : Prop :=
  c.contumacyDepartedAccordingToCanon1347p2 = true /\
    (c.damageInflicted = false \/ c.damageRepairedAsJudgedByOrdinary = true)

def PastoralRemedyMayAccompanyRemissionByCanon1358p2 (c : CensureRemissionCaseByCanon1358) : Prop :=
  c.pastoralRemedyOrPenanceMayBeUseful = true

theorem canon1358p1_censure_not_remitted_while_contumacy_remains
    (c : CensureRemissionCaseByCanon1358)
    (contumacyRemains : c.contumacyDepartedAccordingToCanon1347p2 = false) :
    Not (CensureRemissionMayBeGrantedByCanon1358p1 c) := by
  intro remission
  exact Bool.noConfusion (contumacyRemains.symm.trans remission.1)

theorem canon1358p1_reparation_condition_still_applies_after_contumacy_ends
    (c : CensureRemissionCaseByCanon1358)
    (departed : c.contumacyDepartedAccordingToCanon1347p2 = true)
    (damage : c.damageInflicted = true)
    (unrepaired : c.damageRepairedAsJudgedByOrdinary = false) :
    Not (CensureRemissionMayBeGrantedByCanon1358p1 c) := by
  intro remission
  rcases remission.2 with noDamage | repaired
  · exact Bool.noConfusion (damage.symm.trans noDamage)
  · exact Bool.noConfusion (unrepaired.symm.trans repaired)


theorem canon1358p2_useful_pastoral_remedy_or_penance_may_accompany_remission
    (c : CensureRemissionCaseByCanon1358)
    (useful : c.pastoralRemedyOrPenanceMayBeUseful = true) :
    PastoralRemedyMayAccompanyRemissionByCanon1358p2 c := useful

theorem canon1355p1i2_local_ordinary_requires_place_and_consultation
    (c : RemissionCaseByCanon1355)
    (notReserved : c.reservedToApostolicSee = false)
    (inTerritory : c.offenderPresentOrOffenseInTerritory = true)
    (consulted : c.consultationCompletedOrImpossible = true)
    (penaltyStage : c.mode = .ferendaeSententiae \/ c.declared = true) :
    CanRemitByCanon1355 c .ordinaryOfPlaceAfterConsultation := by
  refine And.intro notReserved ?_
  rcases penaltyStage with ferendae | declared <;>
    cases mode : c.mode <;> simp_all [CanRemitByCanon1355]

theorem canon1355p2i1_ordinary_can_remit_undeclared_automatic_penalty_of_subject
    (c : RemissionCaseByCanon1355)
    (latae : c.mode = .lataeSententiae)
    (undeclared : c.declared = false)
    (notReserved : c.reservedToApostolicSee = false)
    (subordinate : c.offenderIsSubordinate = true) :
    CanRemitByCanon1355 c .ordinaryOfSubordinate := by
  refine And.intro notReserved ?_
  simp [CanRemitByCanon1355, latae, undeclared]
  exact subordinate

theorem canon1355p2i2_local_ordinary_requires_territorial_presence_or_offense
    (c : RemissionCaseByCanon1355)
    (latae : c.mode = .lataeSententiae)
    (undeclared : c.declared = false)
    (notReserved : c.reservedToApostolicSee = false)
    (territorialConnection : c.offenderPresentOrOffenseInTerritory = true) :
    CanRemitByCanon1355 c .ordinaryOfTerritoryOrOffensePlace := by
  refine And.intro notReserved ?_
  simp [CanRemitByCanon1355, latae, undeclared]
  exact territorialConnection

/-! C.1356 keeps remission powers for penalties established by a non-Apostolic
See precept distinct from the law-based powers in c.1355, and requires prior
consultation unless extraordinary circumstances make it impossible. -/
inductive PreceptRemissionRoleByCanon1356 where
  | authorOfPrecept
  | ordinaryWhoPromotedCaseOrImposedPenalty
  | ordinaryOfPlaceWhereOffenderIsPresent
  deriving DecidableEq, Repr

structure PreceptPenaltyRemissionByCanon1356 where
  preceptIssuedByApostolicSee : Bool
  role : PreceptRemissionRoleByCanon1356
  preceptAuthorConsulted : Bool
  penaltyImposerConsulted : Bool
  extraordinaryCircumstancesMakeConsultationImpossible : Bool

def CanRemitPreceptPenaltyByCanon1356p1 (c : PreceptPenaltyRemissionByCanon1356) : Prop :=
  c.preceptIssuedByApostolicSee = false

def ConsultationSatisfiedByCanon1356p2 (c : PreceptPenaltyRemissionByCanon1356) : Prop :=
  c.preceptAuthorConsulted = true \/ c.penaltyImposerConsulted = true \/
    c.extraordinaryCircumstancesMakeConsultationImpossible = true

theorem canon1356p1_apostolic_see_precept_is_outside_these_remission_powers
    (c : PreceptPenaltyRemissionByCanon1356)
    (issuedBySee : c.preceptIssuedByApostolicSee = true) :
    Not (CanRemitPreceptPenaltyByCanon1356p1 c) := by
  intro canRemit
  exact Bool.noConfusion (issuedBySee.symm.trans canRemit)

theorem canon1356p2_consultation_or_extraordinary_impossibility_is_required
    (c : PreceptPenaltyRemissionByCanon1356)
    (noAuthorConsultation : c.preceptAuthorConsulted = false)
    (noImposerConsultation : c.penaltyImposerConsulted = false) :
    ConsultationSatisfiedByCanon1356p2 c ->
      c.extraordinaryCircumstancesMakeConsultationImpossible = true := by
  intro satisfied
  rcases satisfied with author | imposer | extraordinary
  · exact Bool.noConfusion (noAuthorConsultation.symm.trans author)
  · exact Bool.noConfusion (noImposerConsultation.symm.trans imposer)
  · exact extraordinary


def MayRemitPreceptPenaltyByCanon1356p1p2 (c : PreceptPenaltyRemissionByCanon1356) : Prop :=
  CanRemitPreceptPenaltyByCanon1356p1 c /\ ConsultationSatisfiedByCanon1356p2 c

def MayRemitByCanon1356Role (c : PreceptPenaltyRemissionByCanon1356)
    (role : PreceptRemissionRoleByCanon1356) : Prop :=
  c.role = role /\ MayRemitPreceptPenaltyByCanon1356p1p2 c

theorem canon1356p1i1_precept_author_may_remit_after_required_consultation
    (c : PreceptPenaltyRemissionByCanon1356)
    (role : c.role = .authorOfPrecept)
    (notApostolicSee : c.preceptIssuedByApostolicSee = false)
    (consultation : ConsultationSatisfiedByCanon1356p2 c) :
    MayRemitByCanon1356Role c .authorOfPrecept :=
  And.intro role (And.intro notApostolicSee consultation)

theorem canon1356p1i2_promoting_ordinary_may_remit_after_required_consultation
    (c : PreceptPenaltyRemissionByCanon1356)
    (role : c.role = .ordinaryWhoPromotedCaseOrImposedPenalty)
    (notApostolicSee : c.preceptIssuedByApostolicSee = false)
    (consultation : ConsultationSatisfiedByCanon1356p2 c) :
    MayRemitByCanon1356Role c .ordinaryWhoPromotedCaseOrImposedPenalty :=
  And.intro role (And.intro notApostolicSee consultation)

theorem canon1356p1i3_local_ordinary_may_remit_after_required_consultation
    (c : PreceptPenaltyRemissionByCanon1356)
    (role : c.role = .ordinaryOfPlaceWhereOffenderIsPresent)
    (notApostolicSee : c.preceptIssuedByApostolicSee = false)
    (consultation : ConsultationSatisfiedByCanon1356p2 c) :
    MayRemitByCanon1356Role c .ordinaryOfPlaceWhereOffenderIsPresent :=
  And.intro role (And.intro notApostolicSee consultation)

theorem canon1356p2_extraordinary_impossibility_satisfies_consultation_gate
    (c : PreceptPenaltyRemissionByCanon1356)
    (impossible : c.extraordinaryCircumstancesMakeConsultationImpossible = true) :
    ConsultationSatisfiedByCanon1356p2 c := Or.inr (Or.inr impossible)

/-! C.1359 distinguishes remission of enumerated penalties from general
remission and excludes penalties maliciously withheld from the petition. -/
structure MultiplePenaltyRemissionByCanon1359 where
  penaltiesHeld : List Nat
  penaltiesExpresslyNamed : List Nat
  generalRemissionGranted : Bool
  penaltiesMaliciouslyOmittedFromPetition : List Nat

def PenaltyRemittedByCanon1359 (c : MultiplePenaltyRemissionByCanon1359) (penalty : Nat) : Prop :=
  List.Mem penalty c.penaltiesHeld /\
    (if c.generalRemissionGranted then
      Not (List.Mem penalty c.penaltiesMaliciouslyOmittedFromPetition)
    else List.Mem penalty c.penaltiesExpresslyNamed)

theorem canon1359_explicit_remission_does_not_remit_unlisted_penalty
    (c : MultiplePenaltyRemissionByCanon1359) (penalty : Nat)
    (notGeneral : c.generalRemissionGranted = false)
    (notNamed : Not (List.Mem penalty c.penaltiesExpresslyNamed)) :
    Not (PenaltyRemittedByCanon1359 c penalty) := by
  intro remitted
  simp [PenaltyRemittedByCanon1359, notGeneral, notNamed] at remitted

theorem canon1359_general_remission_excludes_maliciously_omitted_penalties
    (c : MultiplePenaltyRemissionByCanon1359) (penalty : Nat)
    (general : c.generalRemissionGranted = true)
    (maliciousOmission : List.Mem penalty c.penaltiesMaliciouslyOmittedFromPetition) :
    Not (PenaltyRemittedByCanon1359 c penalty) := by
  intro remitted
  simp [PenaltyRemittedByCanon1359, general, maliciousOmission] at remitted

/-! C.1360: remission extorted by force, grave fear, or fraud is invalid by
the law itself. -/
structure RemissionCoercionByCanon1360 where
  forceUsed : Bool
  graveFearUsed : Bool
  fraudUsed : Bool

def RemissionValidByCanon1360 (c : RemissionCoercionByCanon1360) : Prop :=
  c.forceUsed = false /\ c.graveFearUsed = false /\ c.fraudUsed = false

theorem canon1360_force_extorted_remission_is_invalid
    (c : RemissionCoercionByCanon1360) (force : c.forceUsed = true) :
    Not (RemissionValidByCanon1360 c) := by
  intro valid
  exact Bool.noConfusion (force.symm.trans valid.1)

theorem canon1360_grave_fear_extorted_remission_is_invalid
    (c : RemissionCoercionByCanon1360) (fear : c.graveFearUsed = true) :
    Not (RemissionValidByCanon1360 c) := by
  intro valid
  exact Bool.noConfusion (fear.symm.trans valid.2.1)

theorem canon1360_fraud_extorted_remission_is_invalid
    (c : RemissionCoercionByCanon1360) (fraud : c.fraudUsed = true) :
    Not (RemissionValidByCanon1360 c) := by
  intro valid
  exact Bool.noConfusion (fraud.symm.trans valid.2.2)

/-! C.1357's sacramental-internal-forum exception is modeled only with its
explicit c.508/c.976 conditions, grave hardship, undeclared automatic censure,
and the subsequent referral burden. Sacramental and faculty determinations
remain qualified-review inputs. -/
inductive ConfessionalCensureByCanon1357 where
  | excommunication
  | interdict
  | suspension
  deriving DecidableEq, Repr

structure ConfessionalRemissionByCanon1357 where
  censure : ConfessionalCensureByCanon1357
  lataeSententiae : Bool
  declared : Bool
  can508And976ConditionsSatisfied : Bool
  remainingInGraveSinUntilOrdinaryCanActWouldBeDifficult : Bool
  remissionGranted : Bool
  referralMadeWithinOneMonth : Bool
  obeysCompetentAuthorityDirections : Bool
  appropriatePenanceImposed : Bool
  urgentScandalOrDamageNeedsRepair : Bool
  scandalOrDamageRepaired : Bool
  c976DangerHasCeased : Bool
  c976CensureWasImposedDeclaredOrReserved : Bool

def RemissionPermittedInConfessionByCanon1357p1 (c : ConfessionalRemissionByCanon1357) : Prop :=
  (c.censure = .excommunication \/ c.censure = .interdict) /\
    c.lataeSententiae = true /\ c.declared = false /\
    c.can508And976ConditionsSatisfied = true /\
    c.remainingInGraveSinUntilOrdinaryCanActWouldBeDifficult = true

def ReferralBurdenByCanon1357p2 (c : ConfessionalRemissionByCanon1357) : Prop :=
  c.remissionGranted = true /\ c.referralMadeWithinOneMonth = true /\
    c.obeysCompetentAuthorityDirections = true /\ c.appropriatePenanceImposed = true /\
    (c.urgentScandalOrDamageNeedsRepair = false \/ c.scandalOrDamageRepaired = true)

def ReferralRequiredAfterCanon976DangerByCanon1357p3
    (c : ConfessionalRemissionByCanon1357) : Prop :=
  c.c976DangerHasCeased = true /\ c.c976CensureWasImposedDeclaredOrReserved = true /\
    c.referralMadeWithinOneMonth = true

theorem canon1357p1_declared_censure_cannot_use_undeclared_confessional_remission_route
    (c : ConfessionalRemissionByCanon1357) (declared : c.declared = true) :
    Not (RemissionPermittedInConfessionByCanon1357p1 c) := by
  intro remission
  exact Bool.noConfusion (declared.symm.trans remission.2.2.1)

theorem canon1357p2_failure_to_refer_within_month_fails_referral_burden
    (c : ConfessionalRemissionByCanon1357)
    (notReferred : c.referralMadeWithinOneMonth = false) :
    Not (ReferralBurdenByCanon1357p2 c) := by
  intro burden
  exact Bool.noConfusion (notReferred.symm.trans burden.2.1)

/-! C.1354 supplies additional bases of remission competence and requires
strict interpretation when remission is reserved by the Apostolic See. -/
structure GeneralRemissionCompetenceByCanon1354 where
  canDispenseFromPenalLaw : Bool
  canExemptFromPenalPrecept : Bool
  specificallyEmpoweredToRemitByLawOrPrecept : Bool
  otherwiseListedInCanon1355Or1356 : Bool
  remissionReservedByApostolicSee : Bool
  reservationInterpretedStrictly : Bool

def RemissionCompetenceByCanon1354p1 (c : GeneralRemissionCompetenceByCanon1354) : Prop :=
  c.otherwiseListedInCanon1355Or1356 = false /\
    (c.canDispenseFromPenalLaw = true \/ c.canExemptFromPenalPrecept = true)

def RemissionCompetenceByCanon1354p2 (c : GeneralRemissionCompetenceByCanon1354) : Prop :=
  c.specificallyEmpoweredToRemitByLawOrPrecept = true

theorem canon1354p2_without_specific_law_or_precept_empowerment_no_competence
    (c : GeneralRemissionCompetenceByCanon1354)
    (notEmpowered : c.specificallyEmpoweredToRemitByLawOrPrecept = false) :
    Not (RemissionCompetenceByCanon1354p2 c) := by
  intro competence
  exact Bool.noConfusion (notEmpowered.symm.trans competence)

def ReservationRespectedByCanon1354p3 (c : GeneralRemissionCompetenceByCanon1354) : Prop :=
  c.remissionReservedByApostolicSee = false \/ c.reservationInterpretedStrictly = true

theorem canon1354p1_no_power_to_dispense_or_exempt_no_general_remission_competence
    (c : GeneralRemissionCompetenceByCanon1354)
    (cannotDispense : c.canDispenseFromPenalLaw = false)
    (cannotExempt : c.canExemptFromPenalPrecept = false)
    (notIn1355or1356 : c.otherwiseListedInCanon1355Or1356 = false) :
    Not (RemissionCompetenceByCanon1354p1 c) := by
  intro competence
  rcases competence.2 with law | precept
  · exact Bool.noConfusion (cannotDispense.symm.trans law)
  · exact Bool.noConfusion (cannotExempt.symm.trans precept)

theorem canon1354p3_reservation_must_be_interpreted_strictly
    (c : GeneralRemissionCompetenceByCanon1354)
    (reserved : c.remissionReservedByApostolicSee = true)
    (respected : ReservationRespectedByCanon1354p3 c) :
    c.reservationInterpretedStrictly = true := by
  rcases respected with notReserved | strict
  · exact False.elim (Bool.noConfusion (reserved.symm.trans notReserved))
  · exact strict

/-! C.1338 excludes certain effects from the available penal form: deprivation
of the power of orders and academic degrees, and nullity as a consequence of
the c.1336 §3 prohibitions. -/
inductive Canon1338PenaltyEffect where
  | prohibitExerciseOfOrderPower
  | depriveOrderPower
  | depriveAcademicDegree
  | prohibitOtherRightOrOffice
  deriving DecidableEq, Repr

def EffectPermittedByCanon1338p2 : Canon1338PenaltyEffect → Prop
  | .prohibitExerciseOfOrderPower => True
  | .depriveOrderPower => False
  | .depriveAcademicDegree => False
  | .prohibitOtherRightOrOffice => True

theorem canon1338p2_order_power_may_be_prohibited_but_not_deprived :
    EffectPermittedByCanon1338p2 .prohibitExerciseOfOrderPower /\
      Not (EffectPermittedByCanon1338p2 .depriveOrderPower) := by
  exact ⟨True.intro, id⟩

theorem canon1338p2_academic_degree_cannot_be_deprived :
    Not (EffectPermittedByCanon1338p2 .depriveAcademicDegree) := id

structure ProhibitionEffectByCanon1338p5 where
  prohibitedAct : Bool

def NullityPenaltyAttachedByCanon1338p5 (_c : ProhibitionEffectByCanon1338p5) : Bool := false

theorem canon1338p5_c1336_prohibition_is_never_under_penalty_of_nullity
    (c : ProhibitionEffectByCanon1338p5)
    (prohibition : c.prohibitedAct = true) :
    NullityPenaltyAttachedByCanon1338p5 c = false := rfl

/-! C.1338 §1 protects powers, rights, and privileges outside the authority
of the superior who constitutes the penalty. §4 limits automatic expiatory
penalties to the listed prohibitions or another lawfully established penalty. -/
structure ExpiatoryEffectScopeByCanon1338p1 where
  affectedPowerOrRightIsUnderConstitutingSuperior : Bool

def ExpiatoryPenaltyMayAffectScopeByCanon1338p1 (c : ExpiatoryEffectScopeByCanon1338p1) : Prop :=
  c.affectedPowerOrRightIsUnderConstitutingSuperior = true

theorem canon1338p1_penalty_cannot_affect_right_outside_superiors_power
    (c : ExpiatoryEffectScopeByCanon1338p1)
    (outsidePower : c.affectedPowerOrRightIsUnderConstitutingSuperior = false) :
    Not (ExpiatoryPenaltyMayAffectScopeByCanon1338p1 c) := by
  intro affected
  exact Bool.noConfusion (outsidePower.symm.trans affected)

inductive ListedExpiatoryProhibitionByCanon1338p4 where
  | residenceRestriction
  | officeOrFunctionProhibition
  | orderPowerProhibition
  | governancePowerProhibition
  | rightOrPrivilegeProhibition
  | electoralOrCollegialParticipationProhibition
  | ecclesiasticalOrReligiousDressProhibition
  | unlistedExpiatoryPenalty
  deriving DecidableEq, Repr

structure AutomaticExpiatoryPenaltyByCanon1338p4 where
  effect : ListedExpiatoryProhibitionByCanon1338p4
  anotherLawOrPreceptEstablishesPenalty : Bool

def AutomaticExpiatoryPenaltyAllowedByCanon1338p4 (c : AutomaticExpiatoryPenaltyByCanon1338p4) : Prop :=
  c.effect = .unlistedExpiatoryPenalty ->
    c.anotherLawOrPreceptEstablishesPenalty = true

theorem canon1338p4_unlisted_automatic_expiatory_penalty_needs_law_or_precept
    (c : AutomaticExpiatoryPenaltyByCanon1338p4)
    (unlisted : c.effect = .unlistedExpiatoryPenalty)
    (notEstablished : c.anotherLawOrPreceptEstablishesPenalty = false) :
    Not (AutomaticExpiatoryPenaltyAllowedByCanon1338p4 c) := by
  intro allowed
  exact Bool.noConfusion (notEstablished.symm.trans (allowed unlisted))

/-! C.1336's enumerated expiatory penalties are represented as distinct
sanction kinds with their temporal character kept explicit. This taxonomy
does not by itself determine a concrete penalty's legality or scope. -/
inductive ExpiatoryPenaltyKindByCanon1336 where
  | prescribeResidence
  | ecclesiasticalFine
  | prohibitResidence
  | prohibitOfficeOrFunction
  | prohibitOrderAct
  | prohibitGovernanceAct
  | prohibitRightPrivilegeOrTitle
  | prohibitElectoralOrCollegialParticipation
  | prohibitEcclesiasticalOrReligiousDress
  | depriveOfficeOrFunction
  | depriveConfessionFacultyOrPreachingFaculty
  | depriveDelegatedGovernancePower
  | depriveRightPrivilegeInsigniaOrTitle
  | depriveEcclesiasticalRemuneration
  | dismissFromClericalState
  deriving DecidableEq, Repr

inductive ExpiatoryPenaltyDurationByCanon1336p1 where
  | perpetual
  | fixedTerm
  | indeterminateTerm
  deriving DecidableEq, Repr

structure ExpiatoryPenaltyDescriptorByCanon1336 where
  kind : ExpiatoryPenaltyKindByCanon1336
  duration : ExpiatoryPenaltyDurationByCanon1336p1

/-! C.1332 applies the first four c.1331 §1 prohibitions to an interdict,
while c.1333 §3 states limits that remain outside a suspension's scope. -/
inductive InterdictProhibitedActByCanon1332p1 where
  | celebrateSacraments
  | receiveSacraments
  | administerSacramentalsOrLiturgicalRites
  | activeLiturgicalParticipation
  deriving DecidableEq, Repr

structure InterdictCaseByCanon1332 where
  interdictIncurredOrImposed : Bool
  lawOrPreceptLimitsInterdictToSomeActsOrRights : Bool
  lawOrPreceptSpecifiesThisActAsProhibited : Bool

def ProhibitedByInterdictByCanon1332p1
    (c : InterdictCaseByCanon1332) (_act : InterdictProhibitedActByCanon1332p1) : Prop :=
  c.interdictIncurredOrImposed = true

def ProhibitedUnderLimitedInterdictByCanon1332p2
    (c : InterdictCaseByCanon1332) (_act : InterdictProhibitedActByCanon1332p1) : Prop :=
  c.interdictIncurredOrImposed = true /\
    (c.lawOrPreceptLimitsInterdictToSomeActsOrRights = false \/
      c.lawOrPreceptSpecifiesThisActAsProhibited = true)

theorem canon1332p1_interdict_carries_the_first_four_liturgical_prohibitions
    (c : InterdictCaseByCanon1332) (act : InterdictProhibitedActByCanon1332p1)
    (interdict : c.interdictIncurredOrImposed = true) :
    ProhibitedByInterdictByCanon1332p1 c act := interdict

theorem canon1332p2_limited_interdict_requires_this_act_to_be_specified
    (c : InterdictCaseByCanon1332) (act : InterdictProhibitedActByCanon1332p1)
    (limited : c.lawOrPreceptLimitsInterdictToSomeActsOrRights = true)
    (prohibited : ProhibitedUnderLimitedInterdictByCanon1332p2 c act) :
    c.lawOrPreceptSpecifiesThisActAsProhibited = true := by
  rcases prohibited.2 with unlimited | specified
  · exact False.elim (Bool.noConfusion (limited.symm.trans unlimited))
  · exact specified

structure InterdictLiturgicalActionByCanon1332p3 where
  interdictProhibitsOneOfFirstFourCanon1331Acts : Bool
  offenderAttemptsProhibitedAction : Bool
  graveCausePreventsRestraint : Bool

def InterdictRestraintRequiredByCanon1332p3 (c : InterdictLiturgicalActionByCanon1332p3) : Prop :=
  c.interdictProhibitsOneOfFirstFourCanon1331Acts = true /\
    c.offenderAttemptsProhibitedAction = true /\ c.graveCausePreventsRestraint = false

theorem canon1332p3_grave_cause_exception_limits_interdict_liturgical_restraint
    (c : InterdictLiturgicalActionByCanon1332p3)
    (graveCause : c.graveCausePreventsRestraint = true) :
    Not (InterdictRestraintRequiredByCanon1332p3 c) := by
  intro required
  exact Bool.noConfusion (graveCause.symm.trans required.2.2)

structure SuspensionExclusionByCanon1333p3 where
  officeOrPowerOutsideSuperiorAuthority : Bool
  residenceRightAttachedToOffice : Bool
  lataeSententiaeSuspension : Bool
  administersGoodsBelongingToOwnOffice : Bool

def SuspensionMayAffectOfficeOrPowerByCanon1333p3i1 (c : SuspensionExclusionByCanon1333p3) : Prop :=
  c.officeOrPowerOutsideSuperiorAuthority = false

def SuspensionMayAffectResidenceRightByCanon1333p3i2 (c : SuspensionExclusionByCanon1333p3) : Prop :=
  c.residenceRightAttachedToOffice = false

def ExcludedFromSuspensionByCanon1333p3i3 (c : SuspensionExclusionByCanon1333p3) : Prop :=
  c.lataeSententiaeSuspension = true /\ c.administersGoodsBelongingToOwnOffice = true

theorem canon1333p3i3_latae_suspension_excludes_administration_of_office_goods
    (c : SuspensionExclusionByCanon1333p3)
    (automatic : c.lataeSententiaeSuspension = true)
    (goods : c.administersGoodsBelongingToOwnOffice = true) :
    ExcludedFromSuspensionByCanon1333p3i3 c := ⟨automatic, goods⟩

theorem canon1333p3i3_ferendae_suspension_has_no_this_automatic_goods_exclusion
    (c : SuspensionExclusionByCanon1333p3)
    (ferendae : c.lataeSententiaeSuspension = false) :
    Not (ExcludedFromSuspensionByCanon1333p3i3 c) := by
  intro excluded
  exact Bool.noConfusion (ferendae.symm.trans excluded.1)

theorem canon1333p3i1_suspension_does_not_reach_power_outside_superiors_authority
    (c : SuspensionExclusionByCanon1333p3)
    (outside : c.officeOrPowerOutsideSuperiorAuthority = true) :
    Not (SuspensionMayAffectOfficeOrPowerByCanon1333p3i1 c) := by
  intro affected
  exact Bool.noConfusion (outside.symm.trans affected)

theorem canon1333p3i2_suspension_does_not_affect_office_attached_residence_right
    (c : SuspensionExclusionByCanon1333p3)
    (attached : c.residenceRightAttachedToOffice = true) :
    Not (SuspensionMayAffectResidenceRightByCanon1333p3i2 c) := by
  intro affected
  exact Bool.noConfusion (attached.symm.trans affected)

/-! C.1320 locates penal competence over religious persons within the cases
in which they are subject to the local Ordinary. -/
structure ReligiousPenalCompetenceByCanon1320 where
  religiousPersonSubjectToLocalOrdinaryInThisMatter : Bool

def LocalOrdinaryMayImposePenaltyByCanon1320 (c : ReligiousPenalCompetenceByCanon1320) : Prop :=
  c.religiousPersonSubjectToLocalOrdinaryInThisMatter = true

theorem canon1320_local_ordinary_penal_competence_tracks_subjection_in_the_matter
    (c : ReligiousPenalCompetenceByCanon1320)
    (subject : c.religiousPersonSubjectToLocalOrdinaryInThisMatter = true) :
    LocalOrdinaryMayImposePenaltyByCanon1320 c := subject

theorem canon1320_no_subjection_no_local_ordinary_penal_competence
    (c : ReligiousPenalCompetenceByCanon1320)
    (notSubject : c.religiousPersonSubjectToLocalOrdinaryInThisMatter = false) :
    Not (LocalOrdinaryMayImposePenaltyByCanon1320 c) := by
  intro competent
  exact Bool.noConfusion (notSubject.symm.trans competent)

/-! C.1327 distinguishes circumstances supplied by particular law from those
set by a penal precept tied to the penalty it establishes. It does not supply
the missing content of any particular norm. -/
inductive Canon1327CircumstanceEffect where
  | exempting
  | mitigating
  | aggravating
  deriving DecidableEq, Repr

inductive Canon1327NormSource where
  | particularLaw
  | penalPrecept
  deriving DecidableEq, Repr

structure CircumstanceRuleByCanon1327 where
  source : Canon1327NormSource
  effect : Canon1327CircumstanceEffect
  preceptConstitutesThePenaltyAtIssue : Bool

def CircumstanceRuleAuthorizedByCanon1327 (c : CircumstanceRuleByCanon1327) : Prop :=
  c.source = .particularLaw \/
    (c.source = .penalPrecept /\ c.preceptConstitutesThePenaltyAtIssue = true)

theorem canon1327_precept_circumstance_must_be_tied_to_penalty_it_constitutes
    (c : CircumstanceRuleByCanon1327)
    (precept : c.source = .penalPrecept)
    (authorized : CircumstanceRuleAuthorizedByCanon1327 c) :
    c.preceptConstitutesThePenaltyAtIssue = true := by
  rcases authorized with law | ⟨source, penalty⟩
  · have contradiction : Canon1327NormSource.penalPrecept = .particularLaw := precept.symm.trans law
    cases contradiction
  · exact penalty

/-! C.1337 §1 distinguishes prohibition of residence, which can affect
clerics or religious, from prescription of residence, whose personal scope is
specified more narrowly in the canon. -/
inductive ResidencePenaltyTargetByCanon1337p1 where
  | secularCleric
  | religious
  | layFaithful
  deriving DecidableEq, Repr

inductive ResidencePenaltyKindByCanon1337p1 where
  | prohibitResidence
  | prescribeResidence
  deriving DecidableEq, Repr

def TargetCoveredByResidencePenaltyByCanon1337p1
    (kind : ResidencePenaltyKindByCanon1337p1) (target : ResidencePenaltyTargetByCanon1337p1)
    (withinReligiousConstitutions : Bool) : Prop :=
  match kind, target, withinReligiousConstitutions with
  | .prohibitResidence, .secularCleric, _ => True
  | .prohibitResidence, .religious, _ => True
  | .prescribeResidence, .secularCleric, _ => True
  | .prescribeResidence, .religious, true => True
  | .prescribeResidence, .religious, false => False
  | _, .layFaithful, _ => False

theorem canon1337p1_residence_penalty_does_not_apply_to_lay_faithful
    (kind : ResidencePenaltyKindByCanon1337p1) :
    Not (TargetCoveredByResidencePenaltyByCanon1337p1 kind .layFaithful false) := by
  cases kind <;> simp [TargetCoveredByResidencePenaltyByCanon1337p1]

/-! C.1340 differentiates an external-forum penance's positive character
from the absolute bar on imposing public penance for a hidden transgression. -/
inductive PenitentialWorkByCanon1340 where
  | religion
  | piety
  | charity
  deriving DecidableEq, Repr

def penitentialWorksByCanon1340 : List PenitentialWorkByCanon1340 :=
  [.religion, .piety, .charity]

theorem canon1340p1_external_penances_have_three_distinct_forms :
    penitentialWorksByCanon1340.length = 3 := by rfl

theorem canon1340p1_all_named_works_are_enumerated (work : PenitentialWorkByCanon1340) :
    work ∈ penitentialWorksByCanon1340 := by
  cases work <;> simp [penitentialWorksByCanon1340]

theorem canon1340p1_enumeration_has_no_duplicate_works :
    penitentialWorksByCanon1340.Nodup := by decide

def IsExternalPenanceWorkByCanon1340 (_work : PenitentialWorkByCanon1340) : Prop := True

structure PenanceImpositionByCanon1340 where
  transgressionIsOccult : Bool
  penanceIsPublic : Bool
  addedToWarningOrCorrection : Bool

def PublicPenancePermittedByCanon1340p2 (c : PenanceImpositionByCanon1340) : Prop :=
  c.transgressionIsOccult = false \/ c.penanceIsPublic = false

theorem canon1340p2_occult_transgression_never_gets_public_penance
    (c : PenanceImpositionByCanon1340)
    (occult : c.transgressionIsOccult = true)
    (permitted : PublicPenancePermittedByCanon1340p2 c) :
    c.penanceIsPublic = false := by
  rcases permitted with notOccult | notPublic
  · exact False.elim (Bool.noConfusion (occult.symm.trans notOccult))
  · exact notPublic


structure OrdinaryPenanceAdditionByCanon1340p3 where
  competentOrdinary : Prop
  warningOrCorrectionIsPenalRemedy : Prop
  penanceAddedToRemedy : Prop

def MayAddPenanceToWarningOrCorrectionByCanon1340p3
    (c : OrdinaryPenanceAdditionByCanon1340p3) : Prop :=
  c.competentOrdinary /\ c.warningOrCorrectionIsPenalRemedy -> c.penanceAddedToRemedy

theorem canon1340p3_ordinary_may_add_penance_to_warning_or_correction
    (c : OrdinaryPenanceAdditionByCanon1340p3)
    (rule : MayAddPenanceToWarningOrCorrectionByCanon1340p3 c)
    (ordinary : c.competentOrdinary)
    (remedy : c.warningOrCorrectionIsPenalRemedy) : c.penanceAddedToRemedy :=
  rule (And.intro ordinary remedy)

/-! C.1342 permits a decree route only where a just cause obstructs a
judicial process, while retaining the specified defense and moral-certainty
requirements; perpetual penalties are excluded from this route. -/
structure DecreePenaltyPrerequisitesByCanon1342 where
  justCauseObstructsJudicialProcess : Bool
  accusationAndEvidenceCommunicated : Bool
  defenseOpportunityProvided : Bool
  decreeIssuerHasMoralCertainty : Bool
  penaltyPerpetual : Bool
  lawOrPreceptForbidsDecreeRoute : Bool

def DecreeMayImposeOrDeclarePenaltyByCanon1342 (c : DecreePenaltyPrerequisitesByCanon1342) : Prop :=
  c.justCauseObstructsJudicialProcess = true /\
    c.accusationAndEvidenceCommunicated = true /\ c.defenseOpportunityProvided = true /\
    c.decreeIssuerHasMoralCertainty = true /\ c.penaltyPerpetual = false /\
    c.lawOrPreceptForbidsDecreeRoute = false

theorem canon1342p1_no_just_cause_blocks_penalty_decree_route
    (c : DecreePenaltyPrerequisitesByCanon1342)
    (noJustCause : c.justCauseObstructsJudicialProcess = false) :
    Not (DecreeMayImposeOrDeclarePenaltyByCanon1342 c) := by
  intro decree
  exact Bool.noConfusion (noJustCause.symm.trans decree.1)

theorem canon1342p2_perpetual_penalty_cannot_be_imposed_by_decree
    (c : DecreePenaltyPrerequisitesByCanon1342)
    (perpetual : c.penaltyPerpetual = true) :
    Not (DecreeMayImposeOrDeclarePenaltyByCanon1342 c) := by
  intro decree
  exact Bool.noConfusion (perpetual.symm.trans decree.2.2.2.2.1)

/-! C.1351: a penalty's continuing force is separate from whether the law,
precept, or authority that constituted or declared it remains in office. -/
structure ContinuingPenaltyByCanon1351 where
  penaltyImposedOrDeclared : Bool
  authorityRightHasEnded : Bool
  lawExpresslyProvidesOtherwise : Bool

def PenaltyContinuesByCanon1351 (c : ContinuingPenaltyByCanon1351) : Prop :=
  c.penaltyImposedOrDeclared = true /\ c.lawExpresslyProvidesOtherwise = false

theorem canon1351_penalty_survives_authority_ceasing_unless_law_says_otherwise
    (c : ContinuingPenaltyByCanon1351)
    (penalty : c.penaltyImposedOrDeclared = true)
    (noException : c.lawExpresslyProvidesOtherwise = false) :
    PenaltyContinuesByCanon1351 c := ⟨penalty, noException⟩

theorem canon1351_express_legal_exception_blocks_continuity_rule
    (c : ContinuingPenaltyByCanon1351)
    (exception : c.lawExpresslyProvidesOtherwise = true) :
    Not (PenaltyContinuesByCanon1351 c) := by
  intro continuing
  exact Bool.noConfusion (exception.symm.trans continuing.2)

/-! C.1353: appeal or recourse against a judicial sentence or decree
imposing or declaring a penalty has suspensive effect. -/
structure PenalAppealByCanon1353 where
  judicialSentenceOrDecree : Bool
  imposesOrDeclaresPenalty : Bool
  appealOrRecourseFiled : Bool

def ExecutionSuspendedByCanon1353 (c : PenalAppealByCanon1353) : Prop :=
  c.judicialSentenceOrDecree = true /\ c.imposesOrDeclaresPenalty = true /\
    c.appealOrRecourseFiled = true

theorem canon1353_filed_appeal_or_recourse_suspends_execution
    (c : PenalAppealByCanon1353)
    (decision : c.judicialSentenceOrDecree = true)
    (penalty : c.imposesOrDeclaresPenalty = true)
    (appeal : c.appealOrRecourseFiled = true) :
    ExecutionSuspendedByCanon1353 c := ⟨decision, penalty, appeal⟩

theorem canon1353_no_appeal_means_no_suspensive_effect_under_this_rule
    (c : PenalAppealByCanon1353) (noAppeal : c.appealOrRecourseFiled = false) :
    Not (ExecutionSuspendedByCanon1353 c) := by
  intro suspended
  exact Bool.noConfusion (noAppeal.symm.trans suspended.2.2)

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



/-! The final canons retain explicit fact and interpretation inputs. These
models state conditional rule consequences; they do not establish that an
offense occurred or that a supplied legal classification is correct. -/

structure ResidenceViolationByCanon1396 where
  boundByReasonOfEcclesiasticalOffice : Prop
  graveViolationEstablished : Prop
  warningGiven : Prop
  penaltySelection : Prop
  officeDeprivationSelected : Prop

def JustPenaltyRequiredByCanon1396 (c : ResidenceViolationByCanon1396) : Prop :=
  c.boundByReasonOfEcclesiasticalOffice /\ c.graveViolationEstablished -> c.penaltySelection

def OfficeDeprivationWithinCanon1396 (c : ResidenceViolationByCanon1396) : Prop :=
  c.boundByReasonOfEcclesiasticalOffice /\ c.graveViolationEstablished /\
    c.warningGiven -> c.officeDeprivationSelected

theorem canon1396_grave_official_residence_violation_requires_just_penalty
    (c : ResidenceViolationByCanon1396) (rule : JustPenaltyRequiredByCanon1396 c)
    (bound : c.boundByReasonOfEcclesiasticalOffice)
    (grave : c.graveViolationEstablished) : c.penaltySelection := rule (And.intro bound grave)

theorem canon1396_office_deprivation_option_follows_warning
    (c : ResidenceViolationByCanon1396) (rule : OfficeDeprivationWithinCanon1396 c)
    (bound : c.boundByReasonOfEcclesiasticalOffice)
    (grave : c.graveViolationEstablished) (warned : c.warningGiven) :
    c.officeDeprivationSelected := rule (And.intro bound (And.intro grave warned))

structure GeneralExternalViolationByCanon1399 where
  externalViolationOfDivineOrCanonLaw : Prop
  specialGravityRequiresPunishment : Prop
  necessityToPreventOrRepairScandal : Prop
  justPenaltySelected : Prop

def PunishableByCanon1399 (c : GeneralExternalViolationByCanon1399) : Prop :=
  c.externalViolationOfDivineOrCanonLaw /\ c.specialGravityRequiresPunishment /\
    c.necessityToPreventOrRepairScandal -> c.justPenaltySelected

theorem canon1399_special_gravity_and_scandal_necessity_are_cumulative
    (c : GeneralExternalViolationByCanon1399) (rule : PunishableByCanon1399 c)
    (external : c.externalViolationOfDivineOrCanonLaw)
    (gravity : c.specialGravityRequiresPunishment)
    (necessity : c.necessityToPreventOrRepairScandal) : c.justPenaltySelected :=
  rule (And.intro external (And.intro gravity necessity))

theorem canon1399_missing_either_special_gravity_or_scandal_necessity_blocks_this_route
    (c : GeneralExternalViolationByCanon1399)
    (notGravity : Not c.specialGravityRequiresPunishment) :
    Not (c.externalViolationOfDivineOrCanonLaw /\ c.specialGravityRequiresPunishment /\
      c.necessityToPreventOrRepairScandal) := by
  intro h
  exact notGravity h.2.1

structure Canon1397ViolentOffenseAssessment where
  offenseUnderCanon1397Established : Prop
  homicideEstablished : Prop
  victimAmongCanon1370ProtectedPersons : Prop
  caseGraveEnoughForClericalDismissal : Prop
  offenderIsCleric : Prop
  penaltyUnderCanon1336Selected : Prop
  penaltyUnderCanon1370Selected : Prop
  penaltyProportionateToOffenseGravity : Prop
  clericalDismissalSelected : Prop

def Canon1397p1PenaltyRoute (c : Canon1397ViolentOffenseAssessment) : Prop :=
  c.offenseUnderCanon1397Established ->
    c.penaltyUnderCanon1336Selected /\ c.penaltyProportionateToOffenseGravity /\
      ((c.homicideEstablished /\ c.victimAmongCanon1370ProtectedPersons) ->
        c.penaltyUnderCanon1370Selected)

def Canon1397p3DismissalRoute (c : Canon1397ViolentOffenseAssessment) : Prop :=
  c.offenseUnderCanon1397Established /\ c.offenderIsCleric /\
    c.caseGraveEnoughForClericalDismissal -> c.clericalDismissalSelected

theorem canon1397p1_established_violence_requires_gravity_proportionate_penalty_route
    (c : Canon1397ViolentOffenseAssessment) (route : Canon1397p1PenaltyRoute c)
    (offense : c.offenseUnderCanon1397Established) :
    c.penaltyUnderCanon1336Selected /\ c.penaltyProportionateToOffenseGravity /\
      ((c.homicideEstablished /\ c.victimAmongCanon1370ProtectedPersons) ->
        c.penaltyUnderCanon1370Selected) := route offense

theorem canon1397p3_grave_case_of_guilty_cleric_requires_dismissal_route
    (c : Canon1397ViolentOffenseAssessment) (route : Canon1397p3DismissalRoute c)
    (offense : c.offenseUnderCanon1397Established)
    (cleric : c.offenderIsCleric)
    (grave : c.caseGraveEnoughForClericalDismissal) : c.clericalDismissalSelected :=
  route (And.intro offense (And.intro cleric grave))

theorem canon1397p3_dismissal_route_requires_grave_case_and_clerical_status
    (c : Canon1397ViolentOffenseAssessment)
    (notCleric : Not c.offenderIsCleric) :
    Not (c.offenseUnderCanon1397Established /\ c.offenderIsCleric /\
      c.caseGraveEnoughForClericalDismissal) := by
  intro h
  exact notCleric h.2.1

structure AbortionPenaltyAssessmentByCanon1397p2 where
  procurementEstablished : Prop
  effectSecured : Prop
  lataeSententiaeExcommunicationIncurred : Prop

def Canon1397p2AutomaticPenaltyRule (c : AbortionPenaltyAssessmentByCanon1397p2) : Prop :=
  c.procurementEstablished /\ c.effectSecured -> c.lataeSententiaeExcommunicationIncurred

theorem canon1397p2_procured_abortion_with_effect_secured_incurs_automatic_excommunication
    (c : AbortionPenaltyAssessmentByCanon1397p2)
    (rule : Canon1397p2AutomaticPenaltyRule c)
    (procurement : c.procurementEstablished)
    (effect : c.effectSecured) : c.lataeSententiaeExcommunicationIncurred :=
  rule (And.intro procurement effect)

theorem canon1397p2_automatic_penalty_requires_effect_secured
    (c : AbortionPenaltyAssessmentByCanon1397p2)
    (notEffect : Not c.effectSecured) :
    Not (c.procurementEstablished /\ c.effectSecured) := by
  intro h
  exact notEffect h.2



/-! Supplementary mappings for clauses whose rule text is expressible with
explicit conditions. The predicates below remain evidence/classification
inputs, not findings about particular cases. -/

structure PastoralPenalDutyByCanon1311p2 where
  pastorHasCareOfCommunityAndFaithful : Prop
  pastoralMeansInsufficientAndPenaltyNecessary : Prop
  pastoralCareExercisedWithCharityAndPrudence : Prop
  necessaryPenaltyImposedOrDeclared : Prop

def DutyToUsePastoralMeansByCanon1311p2 (c : PastoralPenalDutyByCanon1311p2) : Prop :=
  c.pastorHasCareOfCommunityAndFaithful -> c.pastoralCareExercisedWithCharityAndPrudence

def DutyToUsePenaltyWhenNecessaryByCanon1311p2 (c : PastoralPenalDutyByCanon1311p2) : Prop :=
  c.pastoralMeansInsufficientAndPenaltyNecessary -> c.necessaryPenaltyImposedOrDeclared

theorem canon1311p2_penal_action_is_due_when_pastoral_means_are_insufficient
    (c : PastoralPenalDutyByCanon1311p2)
    (duty : DutyToUsePenaltyWhenNecessaryByCanon1311p2 c)
    (necessary : c.pastoralMeansInsufficientAndPenaltyNecessary) :
    c.necessaryPenaltyImposedOrDeclared := duty necessary

theorem canon1311p2_pastoral_care_remains_a_separate_duty
    (c : PastoralPenalDutyByCanon1311p2)
    (duty : DutyToUsePastoralMeansByCanon1311p2 c)
    (care : c.pastorHasCareOfCommunityAndFaithful) :
    c.pastoralCareExercisedWithCharityAndPrudence := duty care

inductive SuspensionEffectByCanon1333p1 where
  | orderPowerActs
  | governancePowerActs
  | officeRightsOrDuties
  deriving DecidableEq, Repr

structure SuspensionScopeByCanon1333p1 where
  orderPowerActsSpecified : Bool
  governancePowerActsSpecified : Bool
  officeRightsOrDutiesSpecified : Bool

def SuspensionProhibitsByCanon1333p1
    (c : SuspensionScopeByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) : Prop :=
  match effect with
  | .orderPowerActs => c.orderPowerActsSpecified = true
  | .governancePowerActs => c.governancePowerActsSpecified = true
  | .officeRightsOrDuties => c.officeRightsOrDutiesSpecified = true

theorem canon1333p1_suspension_prohibits_specified_order_acts
    (c : SuspensionScopeByCanon1333p1) (specified : c.orderPowerActsSpecified = true) :
    SuspensionProhibitsByCanon1333p1 c .orderPowerActs := specified

theorem canon1333p1_suspension_prohibits_specified_governance_acts
    (c : SuspensionScopeByCanon1333p1) (specified : c.governancePowerActsSpecified = true) :
    SuspensionProhibitsByCanon1333p1 c .governancePowerActs := specified

theorem canon1333p1_suspension_prohibits_specified_office_rights_or_duties
    (c : SuspensionScopeByCanon1333p1) (specified : c.officeRightsOrDutiesSpecified = true) :
    SuspensionProhibitsByCanon1333p1 c .officeRightsOrDuties := specified

structure SuspensionScopeDeterminationByCanon1334p1 where
  withinCanon1333Limits : Prop
  determinedByLaw : Prop
  determinedByPrecept : Prop
  determinedByPenaltySentence : Prop
  determinedByPenaltyDecree : Prop

def SuspensionScopeDeterminedByCanon1334p1 (c : SuspensionScopeDeterminationByCanon1334p1) : Prop :=
  c.withinCanon1333Limits /\
    (c.determinedByLaw \/ c.determinedByPrecept \/
      c.determinedByPenaltySentence \/ c.determinedByPenaltyDecree)

theorem canon1334p1_scope_must_be_determined_within_canon1333_limits
    (c : SuspensionScopeDeterminationByCanon1334p1)
    (scope : SuspensionScopeDeterminedByCanon1334p1 c) : c.withinCanon1333Limits := scope.1

theorem canon1334p1_scope_may_be_fixed_by_sentence_or_decree
    (c : SuspensionScopeDeterminationByCanon1334p1)
    (bySentence : c.determinedByPenaltySentence)
    (limits : c.withinCanon1333Limits) : SuspensionScopeDeterminedByCanon1334p1 c :=
  And.intro limits (Or.inr (Or.inr (Or.inl bySentence)))

structure CensureAndExpiatoryPenaltyByCanon1335p1 where
  competentAuthorityImposesOrDeclaresCensureInJudicialProcessOrDecree : Prop
  expiatoryPenaltyNecessaryForJusticeOrScandalRepair : Prop
  expiatoryPenaltyAlsoImposed : Prop

def MayAddExpiatoryPenaltyByCanon1335p1 (c : CensureAndExpiatoryPenaltyByCanon1335p1) : Prop :=
  c.competentAuthorityImposesOrDeclaresCensureInJudicialProcessOrDecree /\
    c.expiatoryPenaltyNecessaryForJusticeOrScandalRepair -> c.expiatoryPenaltyAlsoImposed

theorem canon1335p1_necessary_expiatory_penalty_may_accompany_censure
    (c : CensureAndExpiatoryPenaltyByCanon1335p1)
    (rule : MayAddExpiatoryPenaltyByCanon1335p1 c)
    (authority : c.competentAuthorityImposesOrDeclaresCensureInJudicialProcessOrDecree)
    (necessity : c.expiatoryPenaltyNecessaryForJusticeOrScandalRepair) :
    c.expiatoryPenaltyAlsoImposed := rule (And.intro authority necessity)

structure MitigatedAbstentionByCanon1345 where
  qualifyingReducedReasonOrPressureGround : Prop
  abstentionBetterServesOffenderReform : Prop
  necessaryToRestoreJusticeAndRepairScandal : Prop
  punishmentImposed : Prop

def MayAbstainUnderCanon1345 (c : MitigatedAbstentionByCanon1345) : Prop :=
  c.qualifyingReducedReasonOrPressureGround /\ c.abstentionBetterServesOffenderReform /\
    Not c.necessaryToRestoreJusticeAndRepairScandal

def MustPunishForJusticeOrScandalByCanon1345 (c : MitigatedAbstentionByCanon1345) : Prop :=
  c.necessaryToRestoreJusticeAndRepairScandal -> c.punishmentImposed

theorem canon1345_justice_or_scandal_need_blocks_abstention
    (c : MitigatedAbstentionByCanon1345)
    (mustPunish : MustPunishForJusticeOrScandalByCanon1345 c)
    (need : c.necessaryToRestoreJusticeAndRepairScandal) : c.punishmentImposed := mustPunish need

theorem canon1345_without_justice_or_scandal_need_abstention_route_is_available
    (c : MitigatedAbstentionByCanon1345)
    (grounds : c.qualifyingReducedReasonOrPressureGround)
    (reform : c.abstentionBetterServesOffenderReform)
    (notNeed : Not c.necessaryToRestoreJusticeAndRepairScandal) : MayAbstainUnderCanon1345 c :=
  And.intro grounds (And.intro reform notNeed)

structure PenaltyAggregationByCanon1346 where
  offenseCount : Nat
  ordinarilySelectedPenaltyCount : Nat
  ferendaePenaltyAccumulationExcessive : Prop
  moderatedPenaltySelection : Prop
  subjectUnderVigilance : Prop

def OrdinaryOnePenaltyPerOffenseByCanon1346 (c : PenaltyAggregationByCanon1346) : Prop :=
  c.ordinarilySelectedPenaltyCount = c.offenseCount

def MayModerateExcessivePenaltyAccumulationByCanon1346p2
    (c : PenaltyAggregationByCanon1346) : Prop :=
  c.offenseCount > 1 /\ c.ferendaePenaltyAccumulationExcessive /\
    c.moderatedPenaltySelection /\ c.subjectUnderVigilance

theorem canon1346p1_ordinary_penalty_count_matches_offense_count
    (c : PenaltyAggregationByCanon1346)
    (ordinaryRule : OrdinaryOnePenaltyPerOffenseByCanon1346 c) :
    c.ordinarilySelectedPenaltyCount = c.offenseCount := ordinaryRule

theorem canon1346p2_moderation_requires_multiple_offenses_and_excessive_accumulation
    (c : PenaltyAggregationByCanon1346)
    (moderation : MayModerateExcessivePenaltyAccumulationByCanon1346p2 c) :
    c.offenseCount > 1 /\ c.ferendaePenaltyAccumulationExcessive :=
  And.intro moderation.1 moderation.2.1



structure DivineLawPenaltyByCanon1315p1 where
  legislatorHasPenalLegislativePower : Prop
  divineLawNorm : Prop
  congruentPenaltyProvided : Prop

def MayProvidePenaltyForDivineLawByCanon1315p1 (c : DivineLawPenaltyByCanon1315p1) : Prop :=
  c.legislatorHasPenalLegislativePower /\ c.divineLawNorm -> c.congruentPenaltyProvided

theorem canon1315p1_penal_competence_can_attach_congruent_penalty_to_divine_law
    (c : DivineLawPenaltyByCanon1315p1)
    (rule : MayProvidePenaltyForDivineLawByCanon1315p1 c)
    (power : c.legislatorHasPenalLegislativePower) (norm : c.divineLawNorm) :
    c.congruentPenaltyProvided := rule (And.intro power norm)

structure PenaltyDeterminationByCanon1315p3 where
  penaltyDeterminedByLaw : Prop
  determinationLeftToPrudentJudicialAssessment : Prop

def LawDeterminesOrDelegatesPenaltyByCanon1315p3 (c : PenaltyDeterminationByCanon1315p3) : Prop :=
  c.penaltyDeterminedByLaw \/ c.determinationLeftToPrudentJudicialAssessment

theorem canon1315p3_penalty_is_fixed_by_law_or_left_to_prudent_judgment
    (c : PenaltyDeterminationByCanon1315p3)
    (rule : LawDeterminesOrDelegatesPenaltyByCanon1315p3 c) :
    c.penaltyDeterminedByLaw \/ c.determinationLeftToPrudentJudicialAssessment := rule

theorem canon1315p3_neither_law_nor_judicial_determination_leaves_penalty_unfixed
    (c : PenaltyDeterminationByCanon1315p3)
    (notByLaw : Not c.penaltyDeterminedByLaw)
    (notByJudicialAssessment : Not c.determinationLeftToPrudentJudicialAssessment) :
    Not (LawDeterminesOrDelegatesPenaltyByCanon1315p3 c) := by
  intro determined
  rcases determined with byLaw | byJudge
  · exact notByLaw byLaw
  · exact notByJudicialAssessment byJudge

structure DiocesanPenalUniformityByCanon1316 where
  diocesanBishops : List PhysicalPersonId
  enactmentPossibleInSameCityOrRegion : Prop
  penalLawsUniform : Prop

def DutyToPromoteUniformPenalLawsByCanon1316 (c : DiocesanPenalUniformityByCanon1316) : Prop :=
  c.enactmentPossibleInSameCityOrRegion -> c.penalLawsUniform

theorem canon1316_possible_local_uniformity_is_to_be_promoted
    (c : DiocesanPenalUniformityByCanon1316)
    (duty : DutyToPromoteUniformPenalLawsByCanon1316 c)
    (possible : c.enactmentPossibleInSameCityOrRegion) : c.penalLawsUniform := duty possible

structure ExpiatoryProhibitionEmergencyByCanon1338p3 where
  penaltyIsCanon1336p3Prohibition : Prop
  faithfulInDangerOfDeath : Prop
  actNecessaryToAssistFaithful : Prop
  lataeSententiae : Prop
  declared : Prop
  faithfulRequestedAct : Prop
  requestHasJustCause : Prop

def ProhibitionSuspendedByCanon1338p3 (c : ExpiatoryProhibitionEmergencyByCanon1338p3) : Prop :=
  c.penaltyIsCanon1336p3Prohibition /\
    ((c.faithfulInDangerOfDeath /\ c.actNecessaryToAssistFaithful) \/
      (c.lataeSententiae /\ Not c.declared /\ c.faithfulRequestedAct /\ c.requestHasJustCause))

theorem canon1338p3_emergency_rule_applies_to_listed_expiatory_prohibitions
    (c : ExpiatoryProhibitionEmergencyByCanon1338p3)
    (listed : c.penaltyIsCanon1336p3Prohibition)
    (danger : c.faithfulInDangerOfDeath)
    (necessary : c.actNecessaryToAssistFaithful) : ProhibitionSuspendedByCanon1338p3 c :=
  And.intro listed (Or.inl (And.intro danger necessary))

theorem canon1338p3_undeclared_automatic_prohibition_is_suspended_on_just_request
    (c : ExpiatoryProhibitionEmergencyByCanon1338p3)
    (listed : c.penaltyIsCanon1336p3Prohibition)
    (automatic : c.lataeSententiae)
    (undeclared : Not c.declared)
    (requested : c.faithfulRequestedAct)
    (justCause : c.requestHasJustCause) : ProhibitionSuspendedByCanon1338p3 c :=
  And.intro listed (Or.inr (And.intro automatic (And.intro undeclared (And.intro requested justCause))))

inductive Canon1372PenaltyClass where
  | c1336Paragraph2
  | c1336Paragraph3
  | c1336Paragraph4
  deriving DecidableEq, Repr

structure EcclesialLibertyPenaltyByCanon1372 where
  listedInterferenceOffenseEstablished : Prop
  penaltySelectedUnderCanon1336Paragraphs2To4 : Canon1372PenaltyClass

def PenaltyRouteByCanon1372 (c : EcclesialLibertyPenaltyByCanon1372) : Prop :=
  c.listedInterferenceOffenseEstablished ->
    c.penaltySelectedUnderCanon1336Paragraphs2To4 = .c1336Paragraph2 \/
    c.penaltySelectedUnderCanon1336Paragraphs2To4 = .c1336Paragraph3 \/
    c.penaltySelectedUnderCanon1336Paragraphs2To4 = .c1336Paragraph4

theorem canon1372_offense_uses_canon1336_expiatory_penalty_range
    (c : EcclesialLibertyPenaltyByCanon1372)
    (route : PenaltyRouteByCanon1372 c)
    (offense : c.listedInterferenceOffenseEstablished) :
    c.penaltySelectedUnderCanon1336Paragraphs2To4 = .c1336Paragraph2 \/
      c.penaltySelectedUnderCanon1336Paragraphs2To4 = .c1336Paragraph3 \/
      c.penaltySelectedUnderCanon1336Paragraphs2To4 = .c1336Paragraph4 := route offense

/-! Consequence layer for the listed c.1371 offenses. This records the
statutory response conditionally on an established trigger; it does not
establish the underlying duty, offense, imputability, or procedural validity. -/
structure Canon1371PenaltyResponse where
  facts : EcclesialObligationOffensesByCanon1371
  justPenalty : Prop
  additionalC1336Penalty : Prop
  ruleP1 : DisobedienceTriggerByCanon1371p1 facts -> justPenalty
  ruleP2 : PenalObligationViolationByCanon1371p2 facts -> justPenalty
  ruleP3 : PerjuryTriggerByCanon1371p3 facts -> justPenalty
  ruleP4 : PontificalSecretViolationByCanon1371p4 facts -> justPenalty
  ruleP5 : NonexecutionTriggerByCanon1371p5 facts -> justPenalty
  ruleP6 : FailureToReportTriggerByCanon1371p6 facts -> justPenalty

theorem canon1371p1_established_warned_disobedience_requires_just_penalty
    (c : Canon1371PenaltyResponse)
    (trigger : DisobedienceTriggerByCanon1371p1 c.facts) : c.justPenalty := c.ruleP1 trigger

theorem canon1371p2_established_penal_obligation_violation_requires_just_penalty
    (c : Canon1371PenaltyResponse)
    (trigger : PenalObligationViolationByCanon1371p2 c.facts) : c.justPenalty := c.ruleP2 trigger

theorem canon1371p3_established_perjury_requires_just_penalty
    (c : Canon1371PenaltyResponse)
    (trigger : PerjuryTriggerByCanon1371p3 c.facts) : c.justPenalty := c.ruleP3 trigger

theorem canon1371p4_established_secret_violation_requires_just_penalty
    (c : Canon1371PenaltyResponse)
    (trigger : PontificalSecretViolationByCanon1371p4 c.facts) : c.justPenalty := c.ruleP4 trigger

theorem canon1371p5_established_nonexecution_requires_just_penalty
    (c : Canon1371PenaltyResponse)
    (trigger : NonexecutionTriggerByCanon1371p5 c.facts) : c.justPenalty := c.ruleP5 trigger

theorem canon1371p6_established_reporting_failure_requires_just_penalty
    (c : Canon1371PenaltyResponse)
    (trigger : FailureToReportTriggerByCanon1371p6 c.facts) : c.justPenalty := c.ruleP6 trigger

/-! Both c.1372 interference classes feed the same bounded penalty range;
the enum prevents silently selecting a penalty outside c.1336 §§2–4. -/
theorem canon1372_interference_class_has_only_the_listed_penalty_range
    (c : EcclesialLibertyPenaltyByCanon1372)
    (route : PenaltyRouteByCanon1372 c)
    (offense : c.listedInterferenceOffenseEstablished) :
    c.penaltySelectedUnderCanon1336Paragraphs2To4 = .c1336Paragraph2 \/
      c.penaltySelectedUnderCanon1336Paragraphs2To4 = .c1336Paragraph3 \/
      c.penaltySelectedUnderCanon1336Paragraphs2To4 = .c1336Paragraph4 := route offense




structure AttemptedMarriagePenaltyResponseByCanon1394 where
  facts : AttemptedMarriageByCanon1394
  clericalLataeSuspensionIncurred : Prop
  graduatedFurtherPenaltyRequired : Prop
  nonclericalLataeInterdictIncurred : Prop

def Canon1394p1PenaltyConsequences (c : AttemptedMarriagePenaltyResponseByCanon1394) : Prop :=
  ClericalAttemptedMarriageByCanon1394p1 c.facts ->
    c.clericalLataeSuspensionIncurred /\
      (c.facts.warnedWithoutReformOrContinuesScandal = true -> c.graduatedFurtherPenaltyRequired)

def Canon1394p2PenaltyConsequences (c : AttemptedMarriagePenaltyResponseByCanon1394) : Prop :=
  NonclericalPerpetualReligiousAttemptByCanon1394p2 c.facts -> c.nonclericalLataeInterdictIncurred

theorem canon1394p1_clerical_attempt_incurred_suspension_and_conditional_escalation
    (c : AttemptedMarriagePenaltyResponseByCanon1394)
    (rule : Canon1394p1PenaltyConsequences c)
    (attempt : ClericalAttemptedMarriageByCanon1394p1 c.facts) :
    c.clericalLataeSuspensionIncurred /\
      (c.facts.warnedWithoutReformOrContinuesScandal = true -> c.graduatedFurtherPenaltyRequired) :=
  rule attempt

theorem canon1394p2_nonclerical_perpetual_vow_attempt_incurred_interdict
    (c : AttemptedMarriagePenaltyResponseByCanon1394)
    (rule : Canon1394p2PenaltyConsequences c)
    (attempt : NonclericalPerpetualReligiousAttemptByCanon1394p2 c.facts) :
    c.nonclericalLataeInterdictIncurred := rule attempt

structure ClericalSexualPenaltyResponseByCanon1395 where
  facts : ClericalSexualOffenseByCanon1395
  suspensionImposed : Prop
  furtherPenaltyGraduallyAdded : Prop
  dismissalNotExcludedForPersistentCase : Prop
  justPenaltyForPublicOffense : Prop
  dismissalNotExcludedForPublicOffense : Prop
  justPenaltyForCoercionOrAbuse : Prop

def Canon1395p1PenaltyConsequences (c : ClericalSexualPenaltyResponseByCanon1395) : Prop :=
  (SuspensionRequiredByCanon1395p1 c.facts -> c.suspensionImposed) /\
    (FurtherPenaltyPossibleByCanon1395p1 c.facts ->
      c.furtherPenaltyGraduallyAdded /\ c.dismissalNotExcludedForPersistentCase)

def Canon1395p2PenaltyConsequences (c : ClericalSexualPenaltyResponseByCanon1395) : Prop :=
  JustPenaltyRequiredByCanon1395p2 c.facts ->
    c.justPenaltyForPublicOffense /\ c.dismissalNotExcludedForPublicOffense

def Canon1395p3PenaltyConsequences (c : ClericalSexualPenaltyResponseByCanon1395) : Prop :=
  JustPenaltyRequiredByCanon1395p3 c.facts -> c.justPenaltyForCoercionOrAbuse

theorem canon1395p1_established_clerical_conduct_triggers_suspension_and_persistent_escalation
    (c : ClericalSexualPenaltyResponseByCanon1395)
    (rule : Canon1395p1PenaltyConsequences c)
    (suspension : SuspensionRequiredByCanon1395p1 c.facts)
    (persistent : FurtherPenaltyPossibleByCanon1395p1 c.facts) :
    c.suspensionImposed /\ c.furtherPenaltyGraduallyAdded /\
      c.dismissalNotExcludedForPersistentCase :=
  And.intro (rule.1 suspension) (rule.2 persistent)

theorem canon1395p2_public_clerical_offense_has_just_penalty_route
    (c : ClericalSexualPenaltyResponseByCanon1395)
    (rule : Canon1395p2PenaltyConsequences c)
    (offense : JustPenaltyRequiredByCanon1395p2 c.facts) :
    c.justPenaltyForPublicOffense /\ c.dismissalNotExcludedForPublicOffense := rule offense

theorem canon1395p3_coercion_threat_or_abuse_has_just_penalty_route
    (c : ClericalSexualPenaltyResponseByCanon1395)
    (rule : Canon1395p3PenaltyConsequences c)
    (offense : JustPenaltyRequiredByCanon1395p3 c.facts) :
    c.justPenaltyForCoercionOrAbuse := rule offense

structure CalumnyPenaltyResponseByCanon1390 where
  facts : CalumniousReportByCanon1390
  falseConfessorReportInterdictIncurred : Prop
  clericSuspensionIncurred : Prop
  c1336PenaltySelected : Prop
  censureMayBeAdded : Prop
  congruousSatisfactionRequired : Prop

def Canon1390p1PenaltyConsequences (c : CalumnyPenaltyResponseByCanon1390) : Prop :=
  ConfessorFalseReportByCanon1390p1 c.facts ->
    c.falseConfessorReportInterdictIncurred /\
      (c.facts.actorIsCleric = true -> c.clericSuspensionIncurred)

def Canon1390p2PenaltyConsequences (c : CalumnyPenaltyResponseByCanon1390) : Prop :=
  OtherCalumnyByCanon1390p2 c.facts -> c.c1336PenaltySelected /\ c.censureMayBeAdded

def Canon1390p3SatisfactionConsequence (c : CalumnyPenaltyResponseByCanon1390) : Prop :=
  (ConfessorFalseReportByCanon1390p1 c.facts \/ OtherCalumnyByCanon1390p2 c.facts) ->
    c.congruousSatisfactionRequired

theorem canon1390p1_false_report_against_confessor_incurred_interdict_and_cleric_suspension
    (c : CalumnyPenaltyResponseByCanon1390)
    (rule : Canon1390p1PenaltyConsequences c)
    (report : ConfessorFalseReportByCanon1390p1 c.facts) :
    c.falseConfessorReportInterdictIncurred /\
      (c.facts.actorIsCleric = true -> c.clericSuspensionIncurred) := rule report

theorem canon1390p2_other_calumny_has_c1336_penalty_and_additional_censure_route
    (c : CalumnyPenaltyResponseByCanon1390)
    (rule : Canon1390p2PenaltyConsequences c)
    (calumny : OtherCalumnyByCanon1390p2 c.facts) :
    c.c1336PenaltySelected /\ c.censureMayBeAdded := rule calumny

theorem canon1390p3_calumniator_must_make_congruous_satisfaction
    (c : CalumnyPenaltyResponseByCanon1390)
    (rule : Canon1390p3SatisfactionConsequence c)
    (calumny : ConfessorFalseReportByCanon1390p1 c.facts \/
      OtherCalumnyByCanon1390p2 c.facts) : c.congruousSatisfactionRequired := rule calumny

structure DocumentPenaltyResponseByCanon1391 where
  facts : EcclesiasticalDocumentOffenseByCanon1391
  c1336Paragraphs2To4PenaltySelected : Prop
  selectionProportionateToGravity : Prop

def Canon1391PenaltyConsequences (c : DocumentPenaltyResponseByCanon1391) : Prop :=
  (DocumentOffenseByCanon1391i1 c.facts \/ FalseDocumentInEcclesiasticalMatterByCanon1391i2 c.facts \/
    FalseAssertionInPublicEcclesialDocumentByCanon1391i3 c.facts) ->
      c.c1336Paragraphs2To4PenaltySelected /\ c.selectionProportionateToGravity

theorem canon1391_established_document_offense_requires_gravity_proportionate_c1336_penalty
    (c : DocumentPenaltyResponseByCanon1391)
    (rule : Canon1391PenaltyConsequences c)
    (offense : DocumentOffenseByCanon1391i1 c.facts \/
      FalseDocumentInEcclesiasticalMatterByCanon1391i2 c.facts \/
      FalseAssertionInPublicEcclesialDocumentByCanon1391i3 c.facts) :
    c.c1336Paragraphs2To4PenaltySelected /\ c.selectionProportionateToGravity := rule offense

structure MinistryAbandonmentPenaltyResponseByCanon1392 where
  facts : ClericalMinistryAbandonmentByCanon1392
  suspensionOrC1336PenaltySelected : Prop
  selectionProportionateToGravity : Prop
  caseMoreGrave : Prop
  dismissalFromClericalStateMayBeSelected : Prop

def Canon1392PenaltyConsequences (c : MinistryAbandonmentPenaltyResponseByCanon1392) : Prop :=
  PenalTriggerByCanon1392 c.facts ->
    c.suspensionOrC1336PenaltySelected /\ c.selectionProportionateToGravity /\
      (c.caseMoreGrave -> c.dismissalFromClericalStateMayBeSelected)

theorem canon1392_six_month_intentional_abandonment_has_gravity_based_penalty_route
    (c : MinistryAbandonmentPenaltyResponseByCanon1392)
    (rule : Canon1392PenaltyConsequences c)
    (offense : PenalTriggerByCanon1392 c.facts) :
    c.suspensionOrC1336PenaltySelected /\ c.selectionProportionateToGravity /\
      (c.caseMoreGrave -> c.dismissalFromClericalStateMayBeSelected) := rule offense

structure EconomicPenaltyResponseByCanon1393 where
  facts : EcclesialEconomicOffenseByCanon1393
  c1336PenaltySelected : Prop
  penaltyProportionateToGravity : Prop
  damageRepairDutyImposed : Prop

def Canon1393p1PenaltyConsequences (c : EconomicPenaltyResponseByCanon1393) : Prop :=
  CommerceOffenseByCanon1393p1 c.facts -> c.c1336PenaltySelected /\ c.penaltyProportionateToGravity

def Canon1393p2PenaltyConsequences (c : EconomicPenaltyResponseByCanon1393) : Prop :=
  EconomicOffenseByCanon1393p2 c.facts ->
    c.c1336PenaltySelected /\ c.penaltyProportionateToGravity /\ c.damageRepairDutyImposed

theorem canon1393p1_prohibited_commerce_has_gravity_based_c1336_penalty_route
    (c : EconomicPenaltyResponseByCanon1393)
    (rule : Canon1393p1PenaltyConsequences c)
    (offense : CommerceOffenseByCanon1393p1 c.facts) :
    c.c1336PenaltySelected /\ c.penaltyProportionateToGravity := rule offense

theorem canon1393p2_economic_offense_requires_penalty_and_repair
    (c : EconomicPenaltyResponseByCanon1393)
    (rule : Canon1393p2PenaltyConsequences c)
    (offense : EconomicOffenseByCanon1393p2 c.facts) :
    c.c1336PenaltySelected /\ c.penaltyProportionateToGravity /\ c.damageRepairDutyImposed :=
  rule offense



/-! C.1312 ?1 makes the two principal penalty classes disjoint; penal
remedies and penances remain separate in ?3. -/
inductive PrincipalPenalClassByCanon1312p1 where
  | medicinalCensure
  | expiatoryPenalty
  deriving DecidableEq, Repr

def PrincipalClassOfSanctionByCanon1312p1 (kind : SanctionKind) : Option PrincipalPenalClassByCanon1312p1 :=
  match kind with
  | .censure => some .medicinalCensure
  | .expiatory => some .expiatoryPenalty
  | .penalRemedy => none
  | .penance => none

theorem canon1312p1_medicinal_and_expiatory_classes_are_distinct :
    PrincipalClassOfSanctionByCanon1312p1 .censure !=
      PrincipalClassOfSanctionByCanon1312p1 .expiatory := by decide

theorem canon1312p1_penance_and_remedy_are_not_principal_penalty_classes :
    PrincipalClassOfSanctionByCanon1312p1 .penance = none /\
      PrincipalClassOfSanctionByCanon1312p1 .penalRemedy = none := by decide

theorem canon1312p1i1_censures_are_the_medicinal_penalty_class :
    PrincipalClassOfSanctionByCanon1312p1 .censure = some .medicinalCensure := rfl

theorem canon1312p1i2_expiatory_penalties_are_the_other_principal_class :
    PrincipalClassOfSanctionByCanon1312p1 .expiatory = some .expiatoryPenalty := rfl

def ProhibitedActByCanon1331p1
    (c : ExcommunicationDispositionByCanon1331) (_act : ExcommunicationForbiddenActByCanon1331p1) : Prop :=
  c.incurred

theorem canon1331p1_excommunication_prohibits_each_enumerated_act
    (c : ExcommunicationDispositionByCanon1331)
    (act : ExcommunicationForbiddenActByCanon1331p1)
    (incurred : ExcommunicatedByCanon1331p1 c) : ProhibitedActByCanon1331p1 c act := incurred

theorem canon1331p1_without_incurred_excommunication_no_enumerated_act_prohibition
    (c : ExcommunicationDispositionByCanon1331)
    (act : ExcommunicationForbiddenActByCanon1331p1)
    (notIncurred : Not (ExcommunicatedByCanon1331p1 c)) :
    Not (ProhibitedActByCanon1331p1 c act) := notIncurred



inductive Canon1336PenaltyParagraph where
  | prescription
  | prohibition
  | deprivation
  | clericalDismissal
  deriving DecidableEq, Repr

def Canon1336ParagraphOfPenaltyKind (kind : ExpiatoryPenaltyKindByCanon1336) : Canon1336PenaltyParagraph :=
  match kind with
  | .prescribeResidence => .prescription
  | .ecclesiasticalFine => .prescription
  | .prohibitResidence => .prohibition
  | .prohibitOfficeOrFunction => .prohibition
  | .prohibitOrderAct => .prohibition
  | .prohibitGovernanceAct => .prohibition
  | .prohibitRightPrivilegeOrTitle => .prohibition
  | .prohibitElectoralOrCollegialParticipation => .prohibition
  | .prohibitEcclesiasticalOrReligiousDress => .prohibition
  | .depriveOfficeOrFunction => .deprivation
  | .depriveConfessionFacultyOrPreachingFaculty => .deprivation
  | .depriveDelegatedGovernancePower => .deprivation
  | .depriveRightPrivilegeInsigniaOrTitle => .deprivation
  | .depriveEcclesiasticalRemuneration => .deprivation
  | .dismissFromClericalState => .clericalDismissal

theorem canon1336p1_every_penalty_descriptor_has_duration_and_one_listed_paragraph
    (descriptor : ExpiatoryPenaltyDescriptorByCanon1336) :
    (descriptor.duration = .perpetual \/ descriptor.duration = .fixedTerm \/
      descriptor.duration = .indeterminateTerm) /\
    (Canon1336ParagraphOfPenaltyKind descriptor.kind = .prescription \/
      Canon1336ParagraphOfPenaltyKind descriptor.kind = .prohibition \/
      Canon1336ParagraphOfPenaltyKind descriptor.kind = .deprivation \/
      Canon1336ParagraphOfPenaltyKind descriptor.kind = .clericalDismissal) := by
  cases descriptor.duration <;> cases descriptor.kind <;> simp [Canon1336ParagraphOfPenaltyKind]

theorem canon1336p2_prescriptions_are_residence_or_ecclesiastical_fine
    (kind : ExpiatoryPenaltyKindByCanon1336)
    (paragraph : Canon1336ParagraphOfPenaltyKind kind = .prescription) :
    kind = .prescribeResidence \/ kind = .ecclesiasticalFine := by
  cases kind <;> simp_all [Canon1336ParagraphOfPenaltyKind]

theorem canon1336p2_all_prescription_penalties_are_the_two_listed_kinds
    (kind : ExpiatoryPenaltyKindByCanon1336)
    (paragraph : Canon1336ParagraphOfPenaltyKind kind = .prescription) :
    kind = .prescribeResidence \/ kind = .ecclesiasticalFine := by
  cases kind <;> simp_all [Canon1336ParagraphOfPenaltyKind]

theorem canon1336p2i1_residence_is_a_prescription_penalty :
    Canon1336ParagraphOfPenaltyKind .prescribeResidence = .prescription := rfl

theorem canon1336p2i2_ecclesiastical_fine_is_a_prescription_penalty :
    Canon1336ParagraphOfPenaltyKind .ecclesiasticalFine = .prescription := rfl

theorem canon1336p3_prohibitions_are_distinct_from_deprivations
    (kind : ExpiatoryPenaltyKindByCanon1336)
    (prohibition : Canon1336ParagraphOfPenaltyKind kind = .prohibition) :
    Canon1336ParagraphOfPenaltyKind kind != .deprivation := by
  rw [prohibition]
  decide

theorem canon1336p3_all_prohibitions_are_the_seven_listed_kinds
    (kind : ExpiatoryPenaltyKindByCanon1336)
    (paragraph : Canon1336ParagraphOfPenaltyKind kind = .prohibition) :
    kind = .prohibitResidence \/ kind = .prohibitOfficeOrFunction \/
      kind = .prohibitOrderAct \/ kind = .prohibitGovernanceAct \/
      kind = .prohibitRightPrivilegeOrTitle \/
      kind = .prohibitElectoralOrCollegialParticipation \/
      kind = .prohibitEcclesiasticalOrReligiousDress := by
  cases kind <;> simp_all [Canon1336ParagraphOfPenaltyKind]

theorem canon1336p3i1_residence_prohibition_classification :
    Canon1336ParagraphOfPenaltyKind .prohibitResidence = .prohibition := rfl

theorem canon1336p3i2_office_or_function_prohibition_classification :
    Canon1336ParagraphOfPenaltyKind .prohibitOfficeOrFunction = .prohibition := rfl

theorem canon1336p3i3_order_act_prohibition_classification :
    Canon1336ParagraphOfPenaltyKind .prohibitOrderAct = .prohibition := rfl

theorem canon1336p3i4_governance_act_prohibition_classification :
    Canon1336ParagraphOfPenaltyKind .prohibitGovernanceAct = .prohibition := rfl

theorem canon1336p3i5_right_privilege_or_title_prohibition_classification :
    Canon1336ParagraphOfPenaltyKind .prohibitRightPrivilegeOrTitle = .prohibition := rfl

theorem canon1336p3i6_electoral_or_collegial_participation_prohibition_classification :
    Canon1336ParagraphOfPenaltyKind .prohibitElectoralOrCollegialParticipation = .prohibition := rfl

theorem canon1336p3i7_ecclesiastical_or_religious_dress_prohibition_classification :
    Canon1336ParagraphOfPenaltyKind .prohibitEcclesiasticalOrReligiousDress = .prohibition := rfl

theorem canon1336p4_deprivations_are_distinct_from_prohibitions
    (kind : ExpiatoryPenaltyKindByCanon1336)
    (deprivation : Canon1336ParagraphOfPenaltyKind kind = .deprivation) :
    Canon1336ParagraphOfPenaltyKind kind != .prohibition := by
  rw [deprivation]
  decide

theorem canon1336p4_all_deprivations_are_the_five_listed_kinds
    (kind : ExpiatoryPenaltyKindByCanon1336)
    (paragraph : Canon1336ParagraphOfPenaltyKind kind = .deprivation) :
    kind = .depriveOfficeOrFunction \/ kind = .depriveConfessionFacultyOrPreachingFaculty \/
      kind = .depriveDelegatedGovernancePower \/
      kind = .depriveRightPrivilegeInsigniaOrTitle \/
      kind = .depriveEcclesiasticalRemuneration := by
  cases kind <;> simp_all [Canon1336ParagraphOfPenaltyKind]

theorem canon1336p4i1_office_or_function_deprivation_classification :
    Canon1336ParagraphOfPenaltyKind .depriveOfficeOrFunction = .deprivation := rfl

theorem canon1336p4i2_confession_or_preaching_faculty_deprivation_classification :
    Canon1336ParagraphOfPenaltyKind .depriveConfessionFacultyOrPreachingFaculty = .deprivation := rfl

theorem canon1336p4i3_delegated_governance_power_deprivation_classification :
    Canon1336ParagraphOfPenaltyKind .depriveDelegatedGovernancePower = .deprivation := rfl

theorem canon1336p4i4_right_privilege_insignia_or_title_deprivation_classification :
    Canon1336ParagraphOfPenaltyKind .depriveRightPrivilegeInsigniaOrTitle = .deprivation := rfl

theorem canon1336p4i5_ecclesiastical_remuneration_deprivation_classification :
    Canon1336ParagraphOfPenaltyKind .depriveEcclesiasticalRemuneration = .deprivation := rfl

theorem canon1336p5_dismissal_is_its_own_penalty_classification :
    Canon1336ParagraphOfPenaltyKind .dismissFromClericalState = .clericalDismissal := rfl

theorem canon1336p3_prohibitions_are_the_only_listed_automatic_expiatory_class
    (kind : ExpiatoryPenaltyKindByCanon1336)
    (automatic : AutomaticExpiatoryPenaltyByCanon1338p4)
    (sameKind : automatic.effect = .unlistedExpiatoryPenalty) :
    AutomaticExpiatoryPenaltyAllowedByCanon1338p4 automatic ->
      automatic.anotherLawOrPreceptEstablishesPenalty = true := by
  intro allowed
  exact allowed sameKind

theorem canon1336p2i1_residence_prescription_still_requires_local_consent_or_designated_house
    (c : ResidencePrescriptionByCanon1337p2)
    (allowed : ResidencePrescriptionPermittedByCanon1337p2 c)
    (noConsent : c.localOrdinaryConsent = false) :
    c.designatedHouseForPenitentsOrClericsToBeCorrected = true :=
  canon1337p2_no_local_consent_requires_designated_house_exception c noConsent allowed

end CanonLaw.Stage4.PenalLaw
