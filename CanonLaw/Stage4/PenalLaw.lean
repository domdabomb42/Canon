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
  gravelyImputable : Prop
  imputableExDolo : Prop
  imputableExCulpa : Prop
  contraryEvidenceRebuttingImputability : Prop

def ExternalViolationOccurredByCanon1321 (c : OffenseAssessment) : Prop :=
  c.actOccurred ∧ c.externalViolationOfLawOrPrecept

/-- Separate evidence-sensitive assessment used for procedural evaluation
and rebuttable presumptions. -/
def ExternalViolationEstablishedByCanon1321 (c : OffenseAssessment) : Prop :=
  c.actOccurred ∧ c.externalViolationOfLawOrPrecept ∧ c.evidenceEstablishesExternalViolation

/-- The exact legal fault classifications ex dolo and ex culpa are supplied
without identifying culpa with everyday factual negligence. -/
def GraveImputabilityByCanon1321 (c : OffenseAssessment) : Prop :=
  c.gravelyImputable ∧ (c.imputableExDolo ∨ c.imputableExCulpa)

def ImputabilityPresumedByCanon1321p4 (c : OffenseAssessment) : Prop :=
  ExternalViolationEstablishedByCanon1321 c ∧ ¬ c.contraryEvidenceRebuttingImputability

def SubstantivePunishmentThresholdByCanon1321p2 (c : OffenseAssessment) : Prop :=
  ExternalViolationOccurredByCanon1321 c ∧ GraveImputabilityByCanon1321 c

/-- Additional evidentiary screen for adjudicative callers, without treating
proof of violation as an independent element of the substantive offense. -/
def AdjudicativePunishmentScreenByCanon1321p2 (c : OffenseAssessment) : Prop :=
  SubstantivePunishmentThresholdByCanon1321p2 c ∧ c.evidenceEstablishesExternalViolation

theorem canon1321p2_punishment_requires_actual_external_violation_and_grave_imputability
    (c : OffenseAssessment) (threshold : SubstantivePunishmentThresholdByCanon1321p2 c) :
    ExternalViolationOccurredByCanon1321 c ∧ GraveImputabilityByCanon1321 c := threshold

theorem canon1321p2_external_violation_without_grave_imputability_below_threshold
    (c : OffenseAssessment) (notGrave : ¬ c.gravelyImputable) :
    ¬ SubstantivePunishmentThresholdByCanon1321p2 c :=
  fun threshold => notGrave threshold.2.1

theorem canon1321p2_no_violation_proof_blocks_separate_adjudicative_screen
    (c : OffenseAssessment) (notProved : ¬ c.evidenceEstablishesExternalViolation) :
    ¬ AdjudicativePunishmentScreenByCanon1321p2 c :=
  fun screen => notProved screen.2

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

/-! The 1983 c.1321 has three paragraphs. Its first paragraph corresponds
to the revised grave-imputability rule, its second to the revised liability
rule, and its third to the revised rebuttable presumption. These statements
reuse the factual types but retain their original paragraph identities. -/
def SubstantivePunishmentThresholdByOriginalCanon1321p1 (c : OffenseAssessment) : Prop :=
  ExternalViolationOccurredByCanon1321 c ∧ GraveImputabilityByCanon1321 c

def AdjudicativePunishmentScreenByOriginalCanon1321p1 (c : OffenseAssessment) : Prop :=
  SubstantivePunishmentThresholdByOriginalCanon1321p1 c ∧ c.evidenceEstablishesExternalViolation

theorem canon1321p1_1983_actual_external_violation_and_grave_fault_required
    (c : OffenseAssessment) (threshold : SubstantivePunishmentThresholdByOriginalCanon1321p1 c) :
    ExternalViolationOccurredByCanon1321 c ∧ GraveImputabilityByCanon1321 c :=
  threshold

theorem canon1321p1_1983_external_violation_without_grave_fault_below_threshold
    (c : OffenseAssessment) (notGrave : ¬ c.gravelyImputable) :
    ¬ SubstantivePunishmentThresholdByOriginalCanon1321p1 c :=
  fun threshold => notGrave threshold.2.1

theorem canon1321p1_1983_no_violation_proof_blocks_separate_adjudicative_screen
    (c : OffenseAssessment) (notProved : ¬ c.evidenceEstablishesExternalViolation) :
    ¬ AdjudicativePunishmentScreenByOriginalCanon1321p1 c :=
  fun screen => notProved screen.2

def BoundByOriginalCanon1321p2 (c : PenaltyLiabilityByCanon1321p3) : Prop :=
  BoundByPenaltyByCanon1321p3 c

theorem canon1321p2_1983_deliberate_violation_binds_prescribed_penalty
    (c : PenaltyLiabilityByCanon1321p3)
    (prescribed : c.penaltyPrescribedByLawOrPrecept = true)
    (deliberate : c.violationDeliberate = true) :
    BoundByOriginalCanon1321p2 c := ⟨prescribed, Or.inl deliberate⟩

theorem canon1321p2_1983_negligence_without_exception_not_bound
    (c : PenaltyLiabilityByCanon1321p3)
    (notDeliberate : c.violationDeliberate = false)
    (noException : c.lawOrPreceptProvidesPenaltyForSuchOmission = false) :
    ¬ BoundByOriginalCanon1321p2 c := by
  intro bound
  rcases bound.2 with deliberate | exception
  · exact Bool.noConfusion (notDeliberate.symm.trans deliberate)
  · exact Bool.noConfusion (noException.symm.trans exception.2)

def OriginalCanon1321p3Presumption (c : OffenseAssessment) : Prop :=
  ExternalViolationEstablishedByCanon1321 c ∧
    ¬ c.contraryEvidenceRebuttingImputability

theorem canon1321p3_1983_external_violation_gives_rebuttable_presumption
    (c : OffenseAssessment)
    (violation : ExternalViolationEstablishedByCanon1321 c)
    (noContraryEvidence : ¬ c.contraryEvidenceRebuttingImputability) :
    OriginalCanon1321p3Presumption c := ⟨violation, noContraryEvidence⟩

theorem canon1321p3_1983_contrary_evidence_blocks_presumption
    (c : OffenseAssessment)
    (contraryEvidence : c.contraryEvidenceRebuttingImputability) :
    ¬ OriginalCanon1321p3Presumption c := by
  intro presumed
  exact presumed.2 contraryEvidence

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

/-! The original 1983 c.1311 is one unnumbered clause. Its right to coerce is
modeled as a permission concerning a Christian faithful offender. No actual
sanction, culpability finding, or procedure follows from this constructor. -/

structure Canon1311OriginalCoercionCase where
  actorIsChristianFaithful : Bool
  offenseCommitted : Bool

inductive OriginalPenalCoercionRightByCanon1311
    (c : Canon1311OriginalCoercionCase) : Prop where
  | forFaithfulOffender :
      c.actorIsChristianFaithful = true → c.offenseCommitted = true →
        OriginalPenalCoercionRightByCanon1311 c

theorem canon1311_1983_church_has_penal_coercion_right_for_faithful_offender
    (c : Canon1311OriginalCoercionCase)
    (faithful : c.actorIsChristianFaithful = true)
    (offense : c.offenseCommitted = true) :
    OriginalPenalCoercionRightByCanon1311 c :=
  .forFaithfulOffender faithful offense

theorem canon1311_1983_no_offense_blocks_this_penal_coercion_right
    (c : Canon1311OriginalCoercionCase)
    (noOffense : c.offenseCommitted = false) :
    ¬ OriginalPenalCoercionRightByCanon1311 c := by
  intro right
  cases right with
  | forFaithfulOffender _ offense =>
      exact Bool.noConfusion (noOffense.symm.trans offense)

theorem canon1311_1983_nonfaithful_actor_is_outside_this_right
    (c : Canon1311OriginalCoercionCase)
    (notFaithful : c.actorIsChristianFaithful = false) :
    ¬ OriginalPenalCoercionRightByCanon1311 c := by
  intro right
  cases right with
  | forFaithfulOffender faithful _ =>
      exact Bool.noConfusion (notFaithful.symm.trans faithful)

/-! C.1315 distinguishes the ordinary legislator's penalization of divine
law from the bounded acts available to an inferior legislator. -/
structure PenalLegislationByCanon1317 where
  necessaryForEcclesiasticalDiscipline : Bool
  legislatorIsInferior : Bool
  establishesDismissalFromClericalState : Bool

def PenalLegislationPermittedByCanon1317 (c : PenalLegislationByCanon1317) : Prop :=
  c.necessaryForEcclesiasticalDiscipline = true /\
    (c.legislatorIsInferior = false \/ c.establishesDismissalFromClericalState = false)

inductive LowerPenalLegislativeActByCanon1315p2 where
  | penalizeSuperiorLawWithinCompetence
  | addPenaltyToUniversalLaw
  | determineUniversalPenalty
  | makeUniversalPenaltyObligatory
  deriving DecidableEq, Repr

structure LowerPenalLegislatorByCanon1315p2 where
  act : LowerPenalLegislativeActByCanon1315p2
  isLowerLegislator : Bool
  canon1317TakenIntoAccount : Bool
  territorialAndPersonalCompetenceRespected : Bool
  superiorAuthorityIssuedLaw : Bool
  proposedPenaltyCongruent : Bool
  universalLawHasPenaltyForOffense : Bool
  universalPenaltyIndeterminate : Bool
  universalPenaltyFacultative : Bool
  proposedCrossAxisAlterationQualified : Bool
  proposedPenaltyNecessaryForDiscipline : Bool
  proposedPenaltyEstablishesClericalDismissal : Bool

-- The heading supplies the actor and the explicit c.1317 consultation
-- requirement for every item. Its legal judgment remains a supplied input.
def LowerLegislatorActAllowedByCanon1315p2 (c : LowerPenalLegislatorByCanon1315p2) : Prop :=
  c.isLowerLegislator = true ∧ c.canon1317TakenIntoAccount = true ∧
    PenalLegislationPermittedByCanon1317
      ⟨c.proposedPenaltyNecessaryForDiscipline, c.isLowerLegislator,
        c.proposedPenaltyEstablishesClericalDismissal⟩ ∧
    match c.act with
    | .penalizeSuperiorLawWithinCompetence =>
        c.territorialAndPersonalCompetenceRespected = true ∧
          c.superiorAuthorityIssuedLaw = true ∧ c.proposedPenaltyCongruent = true
    | .addPenaltyToUniversalLaw => c.universalLawHasPenaltyForOffense = true
    | .determineUniversalPenalty =>
        c.universalLawHasPenaltyForOffense = true ∧
          (c.universalPenaltyIndeterminate = true ∨
            (c.universalPenaltyFacultative = true ∧ c.proposedCrossAxisAlterationQualified = true))
    | .makeUniversalPenaltyObligatory =>
        c.universalLawHasPenaltyForOffense = true ∧
          (c.universalPenaltyFacultative = true ∨
            (c.universalPenaltyIndeterminate = true ∧ c.proposedCrossAxisAlterationQualified = true))

theorem canon1315p2_all_items_require_lower_legislator_and_canon1317_consideration
    (c : LowerPenalLegislatorByCanon1315p2)
    (allowed : LowerLegislatorActAllowedByCanon1315p2 c) :
    c.isLowerLegislator = true ∧ c.canon1317TakenIntoAccount = true :=
  ⟨allowed.1, allowed.2.1⟩

theorem canon1315p2i1_inferior_legislator_cannot_exceed_territorial_or_personal_competence
    (c : LowerPenalLegislatorByCanon1315p2)
    (act : c.act = .penalizeSuperiorLawWithinCompetence)
    (outsideCompetence : c.territorialAndPersonalCompetenceRespected = false)
    (allowed : LowerLegislatorActAllowedByCanon1315p2 c) :
    False := by
  cases hAct : c.act <;> simp_all [LowerLegislatorActAllowedByCanon1315p2]

theorem canon1315p2i1_power_to_reinforce_superior_law_requires_congruent_penalty
    (c : LowerPenalLegislatorByCanon1315p2)
    (act : c.act = .penalizeSuperiorLawWithinCompetence)
    (allowed : LowerLegislatorActAllowedByCanon1315p2 c) :
    c.superiorAuthorityIssuedLaw = true ∧ c.proposedPenaltyCongruent = true := by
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

theorem canon1315p2i3_no_universal_penalty_blocks_either_alteration
    (c : LowerPenalLegislatorByCanon1315p2)
    (act : c.act = .determineUniversalPenalty ∨ c.act = .makeUniversalPenaltyObligatory)
    (absent : c.universalLawHasPenaltyForOffense = false) :
    ¬ LowerLegislatorActAllowedByCanon1315p2 c := by
  intro allowed
  cases hAct : c.act <;> simp_all [LowerLegislatorActAllowedByCanon1315p2]

theorem canon1315p2i3_make_obligatory_uses_source_disjunction
    (c : LowerPenalLegislatorByCanon1315p2)
    (act : c.act = .makeUniversalPenaltyObligatory)
    (allowed : LowerLegislatorActAllowedByCanon1315p2 c) :
    c.universalLawHasPenaltyForOffense = true ∧
      (c.universalPenaltyFacultative = true ∨
        (c.universalPenaltyIndeterminate = true ∧ c.proposedCrossAxisAlterationQualified = true)) := by
  cases hAct : c.act <;> simp_all [LowerLegislatorActAllowedByCanon1315p2]

theorem canon1315p2i3_determination_uses_source_disjunction
    (c : LowerPenalLegislatorByCanon1315p2)
    (act : c.act = .determineUniversalPenalty)
    (allowed : LowerLegislatorActAllowedByCanon1315p2 c) :
    c.universalLawHasPenaltyForOffense = true ∧
      (c.universalPenaltyIndeterminate = true ∨
        (c.universalPenaltyFacultative = true ∧ c.proposedCrossAxisAlterationQualified = true)) := by
  cases hAct : c.act <;> simp_all [LowerLegislatorActAllowedByCanon1315p2]

theorem canon1315p2_same_proposed_penalty_passes_canon1317
    (c : LowerPenalLegislatorByCanon1315p2)
    (allowed : LowerLegislatorActAllowedByCanon1315p2 c) :
    PenalLegislationPermittedByCanon1317
      ⟨c.proposedPenaltyNecessaryForDiscipline, c.isLowerLegislator,
        c.proposedPenaltyEstablishesClericalDismissal⟩ :=
  allowed.2.2.1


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
  expressAutomaticLawText : Prop
  expressAutomaticPreceptText : Prop
  -- All applicable offense conditions, including any exemption or
  -- mitigation relevant to incurrence, are supplied legal/factual inputs.
  offenseConditionsMet : Prop
  penaltyImposedByCompetentAuthority : Prop
  penaltyFormallyDeclared : Prop
  penaltyRemitted : Prop

def ExpressAutomaticTextByCanon1314 (p : PenaltyDisposition) : Prop :=
  p.expressAutomaticLawText ∨ p.expressAutomaticPreceptText

def AutomaticPenaltyRouteByCanon1314 (p : PenaltyDisposition) : Prop :=
  p.mode = .lataeSententiae ∧ ExpressAutomaticTextByCanon1314 p ∧
    p.offenseConditionsMet

def ImposedPenaltyRouteByCanon1314 (p : PenaltyDisposition) : Prop :=
  p.mode = .ferendaeSententiae ∧ ¬ ExpressAutomaticTextByCanon1314 p ∧
    p.offenseConditionsMet ∧ p.penaltyImposedByCompetentAuthority

-- Historical incurrence from the supplied conditions. Declaration and
-- subsequent remission remain separate events, not premises of incurrence.
def PenaltyIncurredByCanon1314 (p : PenaltyDisposition) : Prop :=
  AutomaticPenaltyRouteByCanon1314 p ∨ ImposedPenaltyRouteByCanon1314 p

def automaticallyIncurredUndeclaredPenalty : PenaltyDisposition where
  mode := .lataeSententiae
  expressAutomaticLawText := True
  expressAutomaticPreceptText := False
  offenseConditionsMet := True
  penaltyImposedByCompetentAuthority := False
  penaltyFormallyDeclared := False
  penaltyRemitted := False

theorem canon1314_automatic_incurrence_and_later_declaration_are_distinct :
    PenaltyIncurredByCanon1314 automaticallyIncurredUndeclaredPenalty ∧
      Not automaticallyIncurredUndeclaredPenalty.penaltyFormallyDeclared := by
  exact ⟨Or.inl ⟨rfl, Or.inl True.intro, True.intro⟩, id⟩

theorem canon1314_express_law_or_precept_and_offense_gives_automatic_incurrence
    (p : PenaltyDisposition) (mode : p.mode = .lataeSententiae)
    (express : ExpressAutomaticTextByCanon1314 p)
    (offense : p.offenseConditionsMet) :
    PenaltyIncurredByCanon1314 p :=
  Or.inl ⟨mode, express, offense⟩

theorem canon1314_express_automatic_text_cannot_use_ordinary_route
    (p : PenaltyDisposition) (express : ExpressAutomaticTextByCanon1314 p) :
    ¬ ImposedPenaltyRouteByCanon1314 p := by
  intro route
  exact route.2.1 express

/-! The original c.1314 says "plerumque" and places the express-text test
after its description of automatic incurrence. These historical rules share
the penalty-mode type while retaining the original textual identity. -/
def OriginalPenaltyModeByCanon1314 (expressAutomaticText : Bool) : PenaltyMode :=
  if expressAutomaticText then .lataeSententiae else .ferendaeSententiae

theorem canon1314_1983_express_text_selects_automatic_mode
    (express : expressAutomaticText = true) :
    OriginalPenaltyModeByCanon1314 expressAutomaticText = .lataeSententiae := by
  simp [OriginalPenaltyModeByCanon1314, express]

theorem canon1314_1983_without_express_text_ordinary_imposed_mode_applies
    (notExpress : expressAutomaticText = false) :
    OriginalPenaltyModeByCanon1314 expressAutomaticText = .ferendaeSententiae := by
  simp [OriginalPenaltyModeByCanon1314, notExpress]

theorem canon1314_1983_imposed_mode_requires_imposition
    (p : PenaltyDisposition)
    (route : ImposedPenaltyRouteByCanon1314 p) :
    p.penaltyImposedByCompetentAuthority := route.2.2.2

theorem canon1314_1983_automatic_incurrence_from_offense_and_express_text
    (p : PenaltyDisposition) (mode : p.mode = .lataeSententiae)
    (express : ExpressAutomaticTextByCanon1314 p)
    (offense : p.offenseConditionsMet) :
    PenaltyIncurredByCanon1314 p :=
  Or.inl ⟨mode, express, offense⟩

theorem canon1314_1983_missing_imposition_blocks_ordinary_incurrence
    (p : PenaltyDisposition) (mode : p.mode = .ferendaeSententiae)
    (notImposed : ¬ p.penaltyImposedByCompetentAuthority) :
    ¬ PenaltyIncurredByCanon1314 p := by
  intro incurred
  rcases incurred with automatic | imposed
  · exact PenaltyMode.noConfusion (mode.symm.trans automatic.1)
  · exact notImposed imposed.2.2.2

/-! C.1313 lex mitior: the selection rule is parameterized by a reviewed
favorability comparison. The kernel does not decide which law is more
favorable in a concrete penal case. -/
inductive LexMitiorFavorability where
  | earlierMoreFavorable
  | laterMoreFavorable
  | equallyFavorable
  | unreviewed
  deriving DecidableEq, Repr

structure LexMitiorAssessment where
  earlierLaw : VersionId
  laterLaw : VersionId
  offensePrecedesChange : Bool
  favorability : LexMitiorFavorability

-- This is the strict-choice rule for a change after the offense, not a
-- legislative-applicability decision for other temporal situations.
def ApplicablePenalLawByCanon1313p1 (c : LexMitiorAssessment) : Option VersionId :=
  if c.offensePrecedesChange then
    match c.favorability with
    | .earlierMoreFavorable => some c.earlierLaw
    | .laterMoreFavorable => some c.laterLaw
    | .equallyFavorable => none
    | .unreviewed => none
  else none

theorem canon1313p1_selects_later_law_when_reviewed_as_more_favorable
    (c : LexMitiorAssessment) (afterOffense : c.offensePrecedesChange = true)
    (favorable : c.favorability = .laterMoreFavorable) :
    ApplicablePenalLawByCanon1313p1 c = some c.laterLaw := by
  simp [ApplicablePenalLawByCanon1313p1, afterOffense, favorable]

theorem canon1313p1_selects_earlier_law_when_reviewed_as_more_favorable
    (c : LexMitiorAssessment) (afterOffense : c.offensePrecedesChange = true)
    (favorable : c.favorability = .earlierMoreFavorable) :
    ApplicablePenalLawByCanon1313p1 c = some c.earlierLaw := by
  simp [ApplicablePenalLawByCanon1313p1, afterOffense, favorable]

theorem canon1313p1_does_not_select_later_law_without_favorability_finding
    (c : LexMitiorAssessment) (unreviewed : c.favorability = .unreviewed) :
    ApplicablePenalLawByCanon1313p1 c = none := by
  simp [ApplicablePenalLawByCanon1313p1, unreviewed]

theorem canon1313p1_equal_favorability_has_no_strict_choice
    (c : LexMitiorAssessment) (equal : c.favorability = .equallyFavorable) :
    ApplicablePenalLawByCanon1313p1 c = none := by
  simp [ApplicablePenalLawByCanon1313p1, equal]

theorem canon1313p1_no_change_after_offense_has_no_selection
    (c : LexMitiorAssessment) (notAfterOffense : c.offensePrecedesChange = false) :
    ApplicablePenalLawByCanon1313p1 c = none := by
  simp [ApplicablePenalLawByCanon1313p1, notAfterOffense]

-- Effective and assessment instants are supplied on the same ordered
-- timeline. This identifies the cessation ground from the later law only.
structure Canon1313p2AbolitionCase where
  laterLawAbolishesPriorLaw : Bool
  laterLawAbolishesPenalty : Bool
  laterLawEffectiveAt : Nat
  assessedAt : Nat

def PenaltyCessationGroundByCanon1313p2 (c : Canon1313p2AbolitionCase) : Prop :=
  (c.laterLawAbolishesPriorLaw = true ∨ c.laterLawAbolishesPenalty = true) ∧
    c.laterLawEffectiveAt ≤ c.assessedAt

theorem canon1313p2_abolition_of_law_gives_cessation_at_effective_instant
    (c : Canon1313p2AbolitionCase)
    (abolished : c.laterLawAbolishesPriorLaw = true)
    (effective : c.laterLawEffectiveAt = c.assessedAt) :
    PenaltyCessationGroundByCanon1313p2 c :=
  ⟨Or.inl abolished, Nat.le_of_eq effective⟩

theorem canon1313p2_abolition_of_penalty_gives_cessation_at_effective_instant
    (c : Canon1313p2AbolitionCase)
    (abolished : c.laterLawAbolishesPenalty = true)
    (effective : c.laterLawEffectiveAt = c.assessedAt) :
    PenaltyCessationGroundByCanon1313p2 c :=
  ⟨Or.inr abolished, Nat.le_of_eq effective⟩

theorem canon1313p2_before_effective_instant_no_cessation_ground_from_change
    (c : Canon1313p2AbolitionCase)
    (before : c.assessedAt < c.laterLawEffectiveAt) :
    ¬ PenaltyCessationGroundByCanon1313p2 c := by
  intro ground
  exact (Nat.not_le_of_gt before) ground.2

theorem canon1313p2_without_either_abolition_no_cessation_ground_from_change
    (c : Canon1313p2AbolitionCase)
    (lawRemains : c.laterLawAbolishesPriorLaw = false)
    (penaltyRemains : c.laterLawAbolishesPenalty = false) :
    ¬ PenaltyCessationGroundByCanon1313p2 c := by
  intro ground
  rcases ground.1 with law | penalty
  · exact Bool.noConfusion (lawRemains.symm.trans law)
  · exact Bool.noConfusion (penaltyRemains.symm.trans penalty)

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

/-! Additional c.1323 grounds retain their factual and legal qualifiers; a
single generic "excuse" flag would erase distinctions in the source. -/
structure InculpableIgnoranceByCanon1323i2 where
  unawareOfViolation : Bool
  inadvertenceAboutViolation : Bool
  errorAboutViolation : Bool
  stateWithoutFault : Bool

def IgnoranceExemptionByCanon1323i2 (c : InculpableIgnoranceByCanon1323i2) : Prop :=
  (c.unawareOfViolation = true ∨ c.inadvertenceAboutViolation = true ∨
    c.errorAboutViolation = true) ∧ c.stateWithoutFault = true

theorem canon1323i2_inadvertence_or_error_without_fault_exempts
    (c : InculpableIgnoranceByCanon1323i2)
    (state : c.unawareOfViolation = true ∨ c.inadvertenceAboutViolation = true ∨
      c.errorAboutViolation = true)
    (withoutFault : c.stateWithoutFault = true) :
    IgnoranceExemptionByCanon1323i2 c := ⟨state, withoutFault⟩

theorem canon1323i2_faulty_ignorance_does_not_meet_the_exemption
    (c : InculpableIgnoranceByCanon1323i2)
    (fault : c.stateWithoutFault = false) :
    ¬ IgnoranceExemptionByCanon1323i2 c := by
  intro exempt
  exact Bool.noConfusion (exempt.2.symm.trans fault)

structure PhysicalForceOrFortuitousEventByCanon1323i3 where
  actedUnderPhysicalForce : Bool
  actedDueToFortuitousEvent : Bool
  couldNotForeseeEvent : Bool
  couldNotAvoidAfterForeseeing : Bool

def ForceOrFortuitousExemptionByCanon1323i3
    (c : PhysicalForceOrFortuitousEventByCanon1323i3) : Prop :=
  c.actedUnderPhysicalForce = true \/
    (c.actedDueToFortuitousEvent = true /\
      (c.couldNotForeseeEvent = true \/ c.couldNotAvoidAfterForeseeing = true))

theorem canon1323i3_foreseeable_event_alone_is_not_the_accident_route
    (c : PhysicalForceOrFortuitousEventByCanon1323i3)
    (noForce : c.actedUnderPhysicalForce = false) (foreseeable : c.couldNotForeseeEvent = false)
    (avoidable : c.couldNotAvoidAfterForeseeing = false) :
    Not (ForceOrFortuitousExemptionByCanon1323i3 c) := by
  intro exemption
  rcases exemption with force | ⟨_, unseeable | unavoidable⟩
  · exact Bool.noConfusion (noForce.symm.trans force)
  · exact Bool.noConfusion (foreseeable.symm.trans unseeable)
  · exact Bool.noConfusion (avoidable.symm.trans unavoidable)

structure NecessityOrGraveFearByCanon1323i4 where
  actedUnderAbsolutelyGraveFear : Bool
  actedUnderRelativelyGraveFear : Bool
  actedOutOfNecessity : Bool
  actedOutOfGraveInconvenience : Bool
  actIntrinsicallyEvil : Bool
  actTendsToHarmSouls : Bool

def QualifyingPressureByCanon1323i4 (c : NecessityOrGraveFearByCanon1323i4) : Prop :=
  c.actedUnderAbsolutelyGraveFear = true ∨ c.actedUnderRelativelyGraveFear = true ∨
    c.actedOutOfNecessity = true ∨ c.actedOutOfGraveInconvenience = true

def NecessityExemptionByCanon1323i4 (c : NecessityOrGraveFearByCanon1323i4) : Prop :=
  QualifyingPressureByCanon1323i4 c ∧
    c.actIntrinsicallyEvil = false ∧ c.actTendsToHarmSouls = false

theorem canon1323i4_grave_pressure_exemption_keeps_both_exclusions
    (c : NecessityOrGraveFearByCanon1323i4)
    (pressure : QualifyingPressureByCanon1323i4 c)
    (notIntrinsicallyEvil : c.actIntrinsicallyEvil = false)
    (noSoulHarm : c.actTendsToHarmSouls = false) :
    NecessityExemptionByCanon1323i4 c := ⟨pressure, notIntrinsicallyEvil, noSoulHarm⟩

theorem canon1323i4_intrinsic_evil_falls_outside_exception
    (c : NecessityOrGraveFearByCanon1323i4)
    (intrinsicallyEvil : c.actIntrinsicallyEvil = true) :
    ¬ NecessityExemptionByCanon1323i4 c := by
  intro exemption
  exact Bool.noConfusion (exemption.2.1.symm.trans intrinsicallyEvil)

structure LegitimateDefenseByCanon1323i5 where
  actedForLawfulSelfDefense : Bool
  actedForLawfulDefenseOfAnother : Bool
  againstUnjustAggressor : Bool
  dueModerationObserved : Bool

def DefenseExemptionByCanon1323i5 (c : LegitimateDefenseByCanon1323i5) : Prop :=
  (c.actedForLawfulSelfDefense = true ∨ c.actedForLawfulDefenseOfAnother = true) ∧
    c.againstUnjustAggressor = true ∧ c.dueModerationObserved = true

theorem canon1323i5_excessive_defense_is_outside_this_exemption
    (c : LegitimateDefenseByCanon1323i5)
    (notModerate : c.dueModerationObserved = false) :
    ¬ DefenseExemptionByCanon1323i5 c := by
  intro exemption
  exact Bool.noConfusion (notModerate.symm.trans exemption.2.2)

example : Not (IgnoranceExemptionByCanon1323i2 ⟨true, false, false, false⟩) := by
  exact canon1323i2_faulty_ignorance_does_not_meet_the_exemption _ rfl
example : Not (ForceOrFortuitousExemptionByCanon1323i3 ⟨false, true, false, false⟩) := by
  exact canon1323i3_foreseeable_event_alone_is_not_the_accident_route _ rfl rfl rfl
example : Not (NecessityExemptionByCanon1323i4 ⟨true, false, false, false, true, false⟩) := by
  exact canon1323i4_intrinsic_evil_falls_outside_exception _ rfl
example : Not (DefenseExemptionByCanon1323i5 ⟨true, false, true, false⟩) := by
  exact canon1323i5_excessive_defense_is_outside_this_exemption _ rfl

/-! C.1331 distinguishes the first-stage effects of excommunication from the
additional effects that require imposition or declaration. -/
structure ExcommunicationDispositionByCanon1331 where
  mode : PenaltyMode
  currentlyBoundByExcommunication : Prop
  imposed : Prop
  declared : Prop

def ExcommunicatedByCanon1331p1 (c : ExcommunicationDispositionByCanon1331) : Prop :=
  c.currentlyBoundByExcommunication

def AdditionalEffectsByCanon1331p2 (c : ExcommunicationDispositionByCanon1331) : Prop :=
  ExcommunicatedByCanon1331p1 c ∧
    ((c.mode = .ferendaeSententiae ∧ c.imposed) ∨
      (c.mode = .lataeSententiae ∧ c.declared))

theorem canon1331p2_additional_effects_require_imposition_or_declaration
    (c : ExcommunicationDispositionByCanon1331)
    (effects : AdditionalEffectsByCanon1331p2 c) :
    (c.mode = .ferendaeSententiae ∧ c.imposed) ∨
      (c.mode = .lataeSententiae ∧ c.declared) :=
  effects.2

theorem canon1331p2_2021_current_excommunication_and_paired_public_route
    (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c)
    (route : (c.mode = .ferendaeSententiae ∧ c.imposed) ∨
      (c.mode = .lataeSententiae ∧ c.declared)) :
    AdditionalEffectsByCanon1331p2 c :=
  ⟨bound, route⟩

theorem canon1331p2_2021_no_current_excommunication_no_public_stage_effect
    (c : ExcommunicationDispositionByCanon1331)
    (notBound : ¬ ExcommunicatedByCanon1331p1 c) :
    ¬ AdditionalEffectsByCanon1331p2 c := by
  intro effects
  exact notBound effects.1

inductive ExcommunicationForbiddenActByCanon1331p1 : Type where
  | celebrateEucharisticSacrifice
  | celebrateOtherSacrament
  | receiveSacraments
  | administerSacramental
  | celebrateOtherLiturgicalWorshipCeremony
  | activeParticipationInPreviouslyListedCelebration
  | exerciseEcclesiasticalOffice
  | exerciseEcclesiasticalDuty
  | exerciseEcclesiasticalMinistry
  | exerciseEcclesiasticalFunction
  | performGovernanceAct
  deriving DecidableEq, Repr

def ProhibitedActByCanon1331p1
    (c : ExcommunicationDispositionByCanon1331) (_act : ExcommunicationForbiddenActByCanon1331p1) : Prop :=
  ExcommunicatedByCanon1331p1 c

structure GovernanceActCaseByCanon1331p2i2 where
  disposition : ExcommunicationDispositionByCanon1331
  actAtIssue : ExcommunicationForbiddenActByCanon1331p1
  actAtIssueWasPerformed : Prop
  actAtIssueIllicitUnderRevisedP1Item6 : Prop

def GovernanceActInvalidByCanon1331p2i2
    (c : GovernanceActCaseByCanon1331p2i2) : Prop :=
  AdditionalEffectsByCanon1331p2 c.disposition ∧ c.actAtIssue = .performGovernanceAct ∧
    c.actAtIssueWasPerformed ∧ c.actAtIssueIllicitUnderRevisedP1Item6

theorem canon1331p2i2_governance_invalidity_requires_public_stage_and_governance_act
    (c : GovernanceActCaseByCanon1331p2i2)
    (h : GovernanceActInvalidByCanon1331p2i2 c) :
    AdditionalEffectsByCanon1331p2 c.disposition ∧ c.actAtIssue = .performGovernanceAct :=
  ⟨h.1, h.2.1⟩

theorem canon1331p2i2_2021_actual_illicit_governance_act_invalid_under_public_stage
    (c : GovernanceActCaseByCanon1331p2i2)
    (stage : AdditionalEffectsByCanon1331p2 c.disposition)
    (governance : c.actAtIssue = .performGovernanceAct)
    (performed : c.actAtIssueWasPerformed)
    (illicit : c.actAtIssueIllicitUnderRevisedP1Item6) :
    GovernanceActInvalidByCanon1331p2i2 c :=
  ⟨stage, governance, performed, illicit⟩

theorem canon1331p2i2_2021_missing_actual_illicit_act_blocks_this_invalidity_ground
    (c : GovernanceActCaseByCanon1331p2i2)
    (missing : c.actAtIssue ≠ .performGovernanceAct ∨
      ¬ c.actAtIssueWasPerformed ∨ ¬ c.actAtIssueIllicitUnderRevisedP1Item6) :
    ¬ GovernanceActInvalidByCanon1331p2i2 c := by
  intro invalid
  rcases missing with otherAct | notPerformed | notIllicit
  · exact otherAct invalid.2.1
  · exact notPerformed invalid.2.2.1
  · exact notIllicit invalid.2.2.2

def UnannouncedLataeExcommunication : ExcommunicationDispositionByCanon1331 where
  mode := .lataeSententiae
  currentlyBoundByExcommunication := True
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
    (act : ExcommunicationForbiddenActByCanon1331p1)
    (performed illicit : Prop) :
    ¬ GovernanceActInvalidByCanon1331p2i2
      ⟨UnannouncedLataeExcommunication, act, performed, illicit⟩ := by
  intro invalid
  exact canon1331_undeclared_automatic_excommunication_has_no_additional_effects.2 invalid.1

/-! C.1331 §2's additional effects require the public stage stated in that
paragraph. They address liturgical restraint, privileges, ecclesiastical
remuneration, and eligibility for ecclesiastical titles. -/
def ExcommunicationActUnderFirstFourItemsByCanon1331
    (act : ExcommunicationForbiddenActByCanon1331p1) : Prop :=
  match act with
  | .celebrateEucharisticSacrifice | .celebrateOtherSacrament | .receiveSacraments
  | .administerSacramental | .celebrateOtherLiturgicalWorshipCeremony
  | .activeParticipationInPreviouslyListedCelebration => True
  | _ => False

structure ExcommunicationPublicEffectsByCanon1331p2 where
  disposition : ExcommunicationDispositionByCanon1331
  proposedAct : ExcommunicationForbiddenActByCanon1331p1
  wishesToPerformThisAct : Prop
  graveCauseObstructsRequiredResponse : Prop

def MustBeRestrainedOrCeaseLiturgicalActByCanon1331p2i1
    (c : ExcommunicationPublicEffectsByCanon1331p2) : Prop :=
  AdditionalEffectsByCanon1331p2 c.disposition ∧
    ExcommunicationActUnderFirstFourItemsByCanon1331 c.proposedAct ∧
    ProhibitedActByCanon1331p1 c.disposition c.proposedAct ∧
    c.wishesToPerformThisAct ∧ ¬ c.graveCauseObstructsRequiredResponse

structure PriorPrivilegeCaseByCanon1331p2i3 where
  disposition : ExcommunicationDispositionByCanon1331
  privilegeAtIssuePreviouslyGranted : Prop

def PreviouslyGrantedPrivilegeEnjoymentProhibitedByCanon1331p2i3
    (c : PriorPrivilegeCaseByCanon1331p2i3) : Prop :=
  AdditionalEffectsByCanon1331p2 c.disposition ∧ c.privilegeAtIssuePreviouslyGranted

theorem canon1331p2i3_2021_previously_granted_privilege_enjoyment_prohibited
    (c : PriorPrivilegeCaseByCanon1331p2i3)
    (stage : AdditionalEffectsByCanon1331p2 c.disposition)
    (priorGrant : c.privilegeAtIssuePreviouslyGranted) :
    PreviouslyGrantedPrivilegeEnjoymentProhibitedByCanon1331p2i3 c :=
  ⟨stage, priorGrant⟩

theorem canon1331p2i3_2021_no_prior_grant_no_prohibition_under_this_item
    (c : PriorPrivilegeCaseByCanon1331p2i3)
    (notGranted : ¬ c.privilegeAtIssuePreviouslyGranted) :
    ¬ PreviouslyGrantedPrivilegeEnjoymentProhibitedByCanon1331p2i3 c := by
  intro prohibited
  exact notGranted prohibited.2

structure EcclesiasticalRemunerationCaseByCanon1331p2i4 where
  disposition : ExcommunicationDispositionByCanon1331
  remunerationAtIssueHeldInVirtueOfTitle : Prop
  titleAtIssueMerelyEcclesiastical : Prop

def RemunerationNotAcquiredByCanon1331p2i4
    (c : EcclesiasticalRemunerationCaseByCanon1331p2i4) : Prop :=
  AdditionalEffectsByCanon1331p2 c.disposition ∧
    c.remunerationAtIssueHeldInVirtueOfTitle ∧ c.titleAtIssueMerelyEcclesiastical

theorem canon1331p2i4_2021_title_based_remuneration_not_acquired
    (c : EcclesiasticalRemunerationCaseByCanon1331p2i4)
    (stage : AdditionalEffectsByCanon1331p2 c.disposition)
    (titleBased : c.remunerationAtIssueHeldInVirtueOfTitle)
    (merelyEcclesiastical : c.titleAtIssueMerelyEcclesiastical) :
    RemunerationNotAcquiredByCanon1331p2i4 c :=
  ⟨stage, titleBased, merelyEcclesiastical⟩

theorem canon1331p2i4_2021_no_qualifying_title_no_nonacquisition_under_item
    (c : EcclesiasticalRemunerationCaseByCanon1331p2i4)
    (outside : ¬ c.remunerationAtIssueHeldInVirtueOfTitle ∨ ¬ c.titleAtIssueMerelyEcclesiastical) :
    ¬ RemunerationNotAcquiredByCanon1331p2i4 c := by
  intro nonacquisition
  rcases outside with noTitleBasis | notMerelyEcclesiastical
  · exact noTitleBasis nonacquisition.2.1
  · exact notMerelyEcclesiastical nonacquisition.2.2

inductive AcquisitionKindByCanon1331p2i5 where
  | office
  | duty
  | ministry
  | function
  | right
  | privilege
  | honorificTitle
  | unrelatedObject
  deriving DecidableEq

def AcquisitionKindListedByCanon1331p2i5 (kind : AcquisitionKindByCanon1331p2i5) : Prop :=
  kind = .office ∨ kind = .duty ∨ kind = .ministry ∨ kind = .function ∨
    kind = .right ∨ kind = .privilege ∨ kind = .honorificTitle

def IneligibleForAcquisitionByCanon1331p2i5 (c : ExcommunicationDispositionByCanon1331)
    (kind : AcquisitionKindByCanon1331p2i5) : Prop :=
  AdditionalEffectsByCanon1331p2 c ∧ AcquisitionKindListedByCanon1331p2i5 kind

theorem canon1331p2i5_2021_ineligible_for_each_listed_acquisition
    (c : ExcommunicationDispositionByCanon1331) (kind : AcquisitionKindByCanon1331p2i5)
    (stage : AdditionalEffectsByCanon1331p2 c)
    (listed : AcquisitionKindListedByCanon1331p2i5 kind) :
    IneligibleForAcquisitionByCanon1331p2i5 c kind :=
  ⟨stage, listed⟩

theorem canon1331p2i5_2021_unrelated_acquisition_outside_this_incapacity
    (c : ExcommunicationDispositionByCanon1331) :
    ¬ IneligibleForAcquisitionByCanon1331p2i5 c .unrelatedObject := by
  simp [IneligibleForAcquisitionByCanon1331p2i5, AcquisitionKindListedByCanon1331p2i5]

theorem canon1331p2i1_2021_wishes_to_contravene_first_four_items_requires_response
    (c : ExcommunicationPublicEffectsByCanon1331p2)
    (stage : AdditionalEffectsByCanon1331p2 c.disposition)
    (listed : ExcommunicationActUnderFirstFourItemsByCanon1331 c.proposedAct)
    (prohibited : ProhibitedActByCanon1331p1 c.disposition c.proposedAct)
    (wishes : c.wishesToPerformThisAct)
    (noGraveCause : ¬ c.graveCauseObstructsRequiredResponse) :
    MustBeRestrainedOrCeaseLiturgicalActByCanon1331p2i1 c :=
  ⟨stage, listed, prohibited, wishes, noGraveCause⟩

theorem canon1331p2i1_grave_cause_limits_liturgical_restraint_duty
    (c : ExcommunicationPublicEffectsByCanon1331p2)
    (graveCause : c.graveCauseObstructsRequiredResponse) :
    ¬ MustBeRestrainedOrCeaseLiturgicalActByCanon1331p2i1 c := by
  intro mustStop
  exact mustStop.2.2.2.2 graveCause

theorem canon1331p2i1_2021_act_outside_first_four_items_no_response_duty
    (c : ExcommunicationPublicEffectsByCanon1331p2)
    (outside : ¬ ExcommunicationActUnderFirstFourItemsByCanon1331 c.proposedAct) :
    ¬ MustBeRestrainedOrCeaseLiturgicalActByCanon1331p2i1 c := by
  intro mustStop
  exact outside mustStop.2.1

/-! Original c.1331 §1 groups the first-stage prohibitions into three items.
Section 2 adds five effects only when the excommunication is imposed or
declared. The catalogue keeps invalidity distinct from a prohibition. -/
inductive OriginalExcommunicationProhibitionByCanon1331p1 where
  | ministerialParticipationInWorshipCelebration
  | sacramentAndSacramentalCelebrationOrSacramentReception
  | ecclesiasticalOfficeMinistryFunctionOrGovernance
  deriving DecidableEq, Repr

def OriginalExcommunicationProhibitsByCanon1331p1
    (c : ExcommunicationDispositionByCanon1331)
    (_act : OriginalExcommunicationProhibitionByCanon1331p1) : Prop :=
  ExcommunicatedByCanon1331p1 c

theorem canon1331p1_1983_all_three_catalogue_groups_follow_excommunication
    (c : ExcommunicationDispositionByCanon1331)
    (incurred : ExcommunicatedByCanon1331p1 c)
    (act : OriginalExcommunicationProhibitionByCanon1331p1) :
    OriginalExcommunicationProhibitsByCanon1331p1 c act := incurred

theorem canon1331p1_1983_without_current_excommunication_no_catalogue_prohibition
    (c : ExcommunicationDispositionByCanon1331)
    (act : OriginalExcommunicationProhibitionByCanon1331p1)
    (notBound : Not (ExcommunicatedByCanon1331p1 c)) :
    Not (OriginalExcommunicationProhibitsByCanon1331p1 c act) :=
  notBound

inductive OriginalWorshipCelebrationKindByCanon1331p1i1 where
  | eucharisticSacrifice
  | otherWorshipCeremony
  | unrelatedActivity
  deriving DecidableEq

structure OriginalWorshipParticipationByCanon1331p1i1 where
  celebration : OriginalWorshipCelebrationKindByCanon1331p1i1
  ministerialParticipationInThisCelebration : Prop

def OriginalMinisterialParticipationWithinSourceScopeByCanon1331p1i1
    (participation : OriginalWorshipParticipationByCanon1331p1i1) : Prop :=
  participation.ministerialParticipationInThisCelebration ∧
    (participation.celebration = .eucharisticSacrifice ∨
      participation.celebration = .otherWorshipCeremony)

def OriginalMinisterialParticipationProhibitedByCanon1331p1i1
    (c : ExcommunicationDispositionByCanon1331)
    (participation : OriginalWorshipParticipationByCanon1331p1i1) : Prop :=
  ExcommunicatedByCanon1331p1 c ∧
    OriginalMinisterialParticipationWithinSourceScopeByCanon1331p1i1 participation

theorem canon1331p1i1_1983_ministerial_participation_in_worship_prohibited
    (c : ExcommunicationDispositionByCanon1331)
    (participation : OriginalWorshipParticipationByCanon1331p1i1)
    (bound : ExcommunicatedByCanon1331p1 c)
    (ministerial : participation.ministerialParticipationInThisCelebration)
    (worship : participation.celebration = .eucharisticSacrifice ∨
      participation.celebration = .otherWorshipCeremony) :
    OriginalMinisterialParticipationProhibitedByCanon1331p1i1 c participation :=
  ⟨bound, ministerial, worship⟩

theorem canon1331p1i1_1983_nonministerial_participation_outside_this_prohibition
    (c : ExcommunicationDispositionByCanon1331)
    (participation : OriginalWorshipParticipationByCanon1331p1i1)
    (nonMinisterial : ¬ participation.ministerialParticipationInThisCelebration) :
    ¬ OriginalMinisterialParticipationProhibitedByCanon1331p1i1 c participation := by
  intro prohibited
  exact nonMinisterial prohibited.2.1

inductive OriginalSacramentalActByCanon1331p1i2 where
  | celebrateSacrament
  | celebrateSacramental
  | receiveSacrament
  | receiveSacramental
  deriving DecidableEq

def OriginalSacramentalActWithinSourceScopeByCanon1331p1i2
    (act : OriginalSacramentalActByCanon1331p1i2) : Prop :=
  act = .celebrateSacrament ∨ act = .celebrateSacramental ∨ act = .receiveSacrament

def OriginalSacramentalActProhibitedByCanon1331p1i2
    (c : ExcommunicationDispositionByCanon1331)
    (act : OriginalSacramentalActByCanon1331p1i2) : Prop :=
  ExcommunicatedByCanon1331p1 c ∧ OriginalSacramentalActWithinSourceScopeByCanon1331p1i2 act

theorem canon1331p1i2_1983_sacramental_celebration_and_reception_prohibited
    (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    OriginalSacramentalActProhibitedByCanon1331p1i2 c .celebrateSacrament ∧
      OriginalSacramentalActProhibitedByCanon1331p1i2 c .celebrateSacramental ∧
      OriginalSacramentalActProhibitedByCanon1331p1i2 c .receiveSacrament :=
  ⟨⟨bound, Or.inl rfl⟩, ⟨bound, Or.inr (Or.inl rfl)⟩, ⟨bound, Or.inr (Or.inr rfl)⟩⟩

theorem canon1331p1i2_1983_receiving_sacramentals_outside_this_item
    (c : ExcommunicationDispositionByCanon1331) :
    ¬ OriginalSacramentalActProhibitedByCanon1331p1i2 c .receiveSacramental := by
  simp [OriginalSacramentalActProhibitedByCanon1331p1i2, OriginalSacramentalActWithinSourceScopeByCanon1331p1i2]

inductive OriginalOfficeOrGovernanceActByCanon1331p1i3 where
  | exerciseEcclesiasticalOffice
  | exerciseEcclesiasticalMinistry
  | exerciseEcclesiasticalFunction
  | performGovernanceAct
  | unrelatedAct
  deriving DecidableEq

def OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3
    (c : ExcommunicationDispositionByCanon1331)
    (act : OriginalOfficeOrGovernanceActByCanon1331p1i3) : Prop :=
  ExcommunicatedByCanon1331p1 c ∧
    (act = .exerciseEcclesiasticalOffice ∨ act = .exerciseEcclesiasticalMinistry ∨
      act = .exerciseEcclesiasticalFunction ∨ act = .performGovernanceAct)

theorem canon1331p1i3_1983_office_ministry_and_governance_prohibited
    (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3 c .exerciseEcclesiasticalOffice ∧
      OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3 c .exerciseEcclesiasticalMinistry ∧
      OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3 c .exerciseEcclesiasticalFunction ∧
      OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3 c .performGovernanceAct :=
  ⟨⟨bound, Or.inl rfl⟩, ⟨bound, Or.inr (Or.inl rfl)⟩,
    ⟨bound, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨bound, Or.inr (Or.inr (Or.inr rfl))⟩⟩

theorem canon1331p1i3_1983_unrelated_act_outside_this_prohibition
    (c : ExcommunicationDispositionByCanon1331) :
    ¬ OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3 c .unrelatedAct := by
  simp [OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3]

inductive OriginalExcommunicationPublicEffectByCanon1331p2 where
  | liturgicalRestraintOrCessation
  | governanceActInvalid
  | previouslyGrantedPrivilegeForbidden
  | ecclesiasticalDignityOfficeOrFunctionCannotValidlyAcquire
  | ecclesiasticalFruitsNotAcquiredAsOwn
  deriving DecidableEq, Repr

inductive OriginalChurchAcquisitionKindByCanon1331p2i4 where
  | dignity
  | office
  | otherFunction
  | unrelatedObject
  deriving DecidableEq

def OriginalChurchAcquisitionKindListedByCanon1331p2i4
    (kind : OriginalChurchAcquisitionKindByCanon1331p2i4) : Prop :=
  kind = .dignity ∨ kind = .office ∨ kind = .otherFunction

inductive OriginalFruitSourceKindByCanon1331p2i5 where
  | ecclesiasticalDignity
  | ecclesiasticalOffice
  | ecclesiasticalFunction
  | pension
  | unrelatedSource
  deriving DecidableEq

def OriginalFruitSourceQualifiesByCanon1331p2i5
    (kind : OriginalFruitSourceKindByCanon1331p2i5)
    (pensionHeldInChurch : Prop) : Prop :=
  kind = .ecclesiasticalDignity ∨ kind = .ecclesiasticalOffice ∨
    kind = .ecclesiasticalFunction ∨ (kind = .pension ∧ pensionHeldInChurch)

structure OriginalExcommunicationPublicCaseByCanon1331p2 where
  disposition : ExcommunicationDispositionByCanon1331
  proposedMinisterialParticipation : OriginalWorshipParticipationByCanon1331p1i1
  wishesToEngageInThisParticipation : Prop
  graveCauseObstructsRequiredResponse : Prop
  governanceActAtIssue : OriginalOfficeOrGovernanceActByCanon1331p1i3
  actAtIssueWasPerformed : Prop
  actAtIssueIllicitUnderOriginalP1Item3 : Prop
  privilegeAtIssuePreviouslyGranted : Prop
  acquisitionAtIssue : OriginalChurchAcquisitionKindByCanon1331p2i4
  acquisitionAtIssueInChurch : Prop
  fruitSourceAtIssue : OriginalFruitSourceKindByCanon1331p2i5
  fruitAtIssueArisesFromThisSource : Prop
  pensionAtIssueHeldByOffenderInChurch : Prop

structure LiturgicalRestraintOrCessationResponseByCanon1331p2i1 where
  offenderExcludedFromThisAct : Prop
  liturgicalActionDiscontinued : Prop

def LiturgicalRestraintOrCessationResponseSatisfiesAlternativeByCanon1331p2i1
    (response : LiturgicalRestraintOrCessationResponseByCanon1331p2i1) : Prop :=
  response.offenderExcludedFromThisAct ∨ response.liturgicalActionDiscontinued

/-- The historical lead-in uses the imposed-or-declared disjunction without
the explicit mode pairing of the revised text. Current binding status and
legal imposition or declaration are externally reviewed facts. -/
def OriginalAdditionalEffectsByCanon1331p2
    (c : ExcommunicationDispositionByCanon1331) : Prop :=
  ExcommunicatedByCanon1331p1 c ∧ (c.imposed ∨ c.declared)

theorem canon1331p2_1983_current_excommunication_and_either_public_route
    (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c)
    (either : c.imposed ∨ c.declared) :
    OriginalAdditionalEffectsByCanon1331p2 c :=
  ⟨bound, either⟩

theorem canon1331p2_1983_no_current_excommunication_no_public_stage_effect
    (c : ExcommunicationDispositionByCanon1331)
    (notBound : ¬ ExcommunicatedByCanon1331p1 c) :
    ¬ OriginalAdditionalEffectsByCanon1331p2 c := by
  intro stage
  exact notBound stage.1

def OriginalPublicEffectTriggeredByCanon1331p2
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (effect : OriginalExcommunicationPublicEffectByCanon1331p2) : Prop :=
  OriginalAdditionalEffectsByCanon1331p2 c.disposition ∧
    match effect with
    | .liturgicalRestraintOrCessation =>
        OriginalMinisterialParticipationProhibitedByCanon1331p1i1
          c.disposition c.proposedMinisterialParticipation ∧
          c.wishesToEngageInThisParticipation ∧ ¬ c.graveCauseObstructsRequiredResponse
    | .governanceActInvalid =>
        c.governanceActAtIssue = .performGovernanceAct ∧ c.actAtIssueWasPerformed ∧
          c.actAtIssueIllicitUnderOriginalP1Item3
    | .previouslyGrantedPrivilegeForbidden => c.privilegeAtIssuePreviouslyGranted
    | .ecclesiasticalDignityOfficeOrFunctionCannotValidlyAcquire =>
        c.acquisitionAtIssueInChurch ∧
          OriginalChurchAcquisitionKindListedByCanon1331p2i4 c.acquisitionAtIssue
    | .ecclesiasticalFruitsNotAcquiredAsOwn =>
        c.fruitAtIssueArisesFromThisSource ∧
          OriginalFruitSourceQualifiesByCanon1331p2i5
            c.fruitSourceAtIssue c.pensionAtIssueHeldByOffenderInChurch

theorem canon1331p2_1983_later_effects_require_imposition_or_declaration
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (effect : OriginalExcommunicationPublicEffectByCanon1331p2)
    (triggered : OriginalPublicEffectTriggeredByCanon1331p2 c effect) :
    OriginalAdditionalEffectsByCanon1331p2 c.disposition := triggered.1

theorem canon1331p2i1_1983_wishes_to_contravene_first_item_triggers_required_response
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (publicStage : OriginalAdditionalEffectsByCanon1331p2 c.disposition)
    (contrary : OriginalMinisterialParticipationProhibitedByCanon1331p1i1
      c.disposition c.proposedMinisterialParticipation)
    (wishes : c.wishesToEngageInThisParticipation)
    (noGraveCause : ¬ c.graveCauseObstructsRequiredResponse) :
    OriginalPublicEffectTriggeredByCanon1331p2 c .liturgicalRestraintOrCessation :=
  ⟨publicStage, contrary, wishes, noGraveCause⟩

theorem canon1331p2i1_1983_grave_cause_blocks_this_response_duty
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (grave : c.graveCauseObstructsRequiredResponse) :
    ¬ OriginalPublicEffectTriggeredByCanon1331p2 c .liturgicalRestraintOrCessation := by
  intro triggered
  exact triggered.2.2.2 grave

theorem canon1331p2i1_either_exclusion_or_cessation_satisfies_response_alternative
    (response : LiturgicalRestraintOrCessationResponseByCanon1331p2i1)
    (performed : response.offenderExcludedFromThisAct ∨ response.liturgicalActionDiscontinued) :
    LiturgicalRestraintOrCessationResponseSatisfiesAlternativeByCanon1331p2i1 response :=
  performed

theorem canon1331p2i2_1983_governance_invalidity_needs_public_stage
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (publicStage : OriginalAdditionalEffectsByCanon1331p2 c.disposition)
    (governance : c.governanceActAtIssue = .performGovernanceAct)
    (performed : c.actAtIssueWasPerformed)
    (illicitUnderSource : c.actAtIssueIllicitUnderOriginalP1Item3) :
    OriginalPublicEffectTriggeredByCanon1331p2 c .governanceActInvalid :=
  ⟨publicStage, governance, performed, illicitUnderSource⟩

theorem canon1331p2i2_1983_no_actual_illicit_governance_act_no_invalidity_ground
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (missing : c.governanceActAtIssue ≠ .performGovernanceAct ∨
      ¬ c.actAtIssueWasPerformed ∨ ¬ c.actAtIssueIllicitUnderOriginalP1Item3) :
    ¬ OriginalPublicEffectTriggeredByCanon1331p2 c .governanceActInvalid := by
  intro triggered
  rcases missing with notGovernance | notPerformed | notIllicit
  · exact notGovernance triggered.2.1
  · exact notPerformed triggered.2.2.1
  · exact notIllicit triggered.2.2.2

theorem canon1331p2i3_1983_previously_granted_privileges_forbidden
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (publicStage : OriginalAdditionalEffectsByCanon1331p2 c.disposition)
    (previouslyGranted : c.privilegeAtIssuePreviouslyGranted) :
    OriginalPublicEffectTriggeredByCanon1331p2 c .previouslyGrantedPrivilegeForbidden :=
  ⟨publicStage, previouslyGranted⟩

theorem canon1331p2i3_1983_no_previous_grant_no_prohibition_under_this_item
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (notGranted : ¬ c.privilegeAtIssuePreviouslyGranted) :
    ¬ OriginalPublicEffectTriggeredByCanon1331p2 c .previouslyGrantedPrivilegeForbidden := by
  intro prohibited
  exact notGranted prohibited.2

theorem canon1331p2i4_1983_cannot_validly_acquire_listed_church_title
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (publicStage : OriginalAdditionalEffectsByCanon1331p2 c.disposition)
    (inChurch : c.acquisitionAtIssueInChurch)
    (listed : OriginalChurchAcquisitionKindListedByCanon1331p2i4 c.acquisitionAtIssue) :
    OriginalPublicEffectTriggeredByCanon1331p2 c
      .ecclesiasticalDignityOfficeOrFunctionCannotValidlyAcquire :=
  ⟨publicStage, inChurch, listed⟩

theorem canon1331p2i4_1983_outside_church_or_unlisted_acquisition_no_incapacity_under_item
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (outside : ¬ c.acquisitionAtIssueInChurch ∨
      ¬ OriginalChurchAcquisitionKindListedByCanon1331p2i4 c.acquisitionAtIssue) :
    ¬ OriginalPublicEffectTriggeredByCanon1331p2 c
      .ecclesiasticalDignityOfficeOrFunctionCannotValidlyAcquire := by
  intro effect
  rcases outside with notChurch | notListed
  · exact notChurch effect.2.1
  · exact notListed effect.2.2

theorem canon1331p2i5_1983_listed_source_fruits_not_acquired_as_own
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (publicStage : OriginalAdditionalEffectsByCanon1331p2 c.disposition)
    (fruitRelation : c.fruitAtIssueArisesFromThisSource)
    (source : OriginalFruitSourceQualifiesByCanon1331p2i5
      c.fruitSourceAtIssue c.pensionAtIssueHeldByOffenderInChurch) :
    OriginalPublicEffectTriggeredByCanon1331p2 c .ecclesiasticalFruitsNotAcquiredAsOwn :=
  ⟨publicStage, fruitRelation, source⟩

theorem canon1331p2i5_1983_unlinked_or_nonqualifying_source_no_nonacquisition_under_item
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (outside : ¬ c.fruitAtIssueArisesFromThisSource ∨
      ¬ OriginalFruitSourceQualifiesByCanon1331p2i5
        c.fruitSourceAtIssue c.pensionAtIssueHeldByOffenderInChurch) :
    ¬ OriginalPublicEffectTriggeredByCanon1331p2 c .ecclesiasticalFruitsNotAcquiredAsOwn := by
  intro effect
  rcases outside with noRelation | noSource
  · exact noRelation effect.2.1
  · exact noSource effect.2.2

/-! C.1347: a censure requires a prior warning and an adequate interval for
repentance; departure from contumacy includes true repentance and adequate
reparation or a serious promise to repair. -/
structure CensureWarningCaseByCanon1347 where
  offender : PhysicalPersonId
  delict : EventId
  warnedOffender : PhysicalPersonId
  warnedDelict : EventId
  warningCount : Nat
  warnedToWithdrawFromContumacy : Prop
  qualifyingWarningAt : Nat
  allowedRepentanceUntil : Nat
  impositionAt : Nat
  allottedTimeAdequateForRepentance : Prop

/-- Local necessary condition for infliction of a censure. The time available
and adequacy of the opportunity are distinct inputs; this is not a finding of
actual validity or an automatic-penalty incurrence rule. -/
def CensureValidityRequirementByCanon1347 (c : CensureWarningCaseByCanon1347) : Prop :=
  c.warnedOffender = c.offender ∧ c.warnedDelict = c.delict ∧
  0 < c.warningCount ∧ c.warnedToWithdrawFromContumacy ∧
  c.qualifyingWarningAt < c.allowedRepentanceUntil ∧
  c.allowedRepentanceUntil ≤ c.impositionAt ∧ c.allottedTimeAdequateForRepentance

/-- Secondary interpretive context (Dicastery User Guide §64 referring to §54).
A prior penal precept may serve as the warning without a separate admonition
only when qualified review establishes its legal warning function in this case. -/
structure RevisedPreceptWarningReviewByCanon1347 where
  warning : CensureWarningCaseByCanon1347
  precept : EventId
  addressee : PhysicalPersonId
  addressedDelict : EventId
  preceptActuallyImposedAndCommunicated : Prop
  specifiedRequiredConductAndThreatenedPenalty : Prop
  preceptCommunicatedAt : Nat
  qualifiedPreceptServesWarningFunction : Prop

def RevisedPreceptSuppliesWarningWitnessByCanon1347
    (p : RevisedPreceptWarningReviewByCanon1347) : Prop :=
  p.preceptActuallyImposedAndCommunicated ∧ p.specifiedRequiredConductAndThreatenedPenalty ∧
  p.addressee = p.warning.warnedOffender ∧ p.addressedDelict = p.warning.warnedDelict ∧
  p.preceptCommunicatedAt = p.warning.qualifyingWarningAt ∧
  p.qualifiedPreceptServesWarningFunction ∧ CensureValidityRequirementByCanon1347 p.warning

theorem canon1347p1_2021_reviewed_precept_warning_witness_satisfies_local_requirement
    (p : RevisedPreceptWarningReviewByCanon1347)
    (review : RevisedPreceptSuppliesWarningWitnessByCanon1347 p) :
    CensureValidityRequirementByCanon1347 p.warning := review.2.2.2.2.2.2

structure CensureContumacyCaseByCanon1347 where
  offender : PhysicalPersonId
  delict : EventId
  trulyRepentedOf : PhysicalPersonId → EventId → Prop
  adequatelyRepairedHarmOf : PhysicalPersonId → EventId → Prop
  adequatelyRepairedScandalOf : PhysicalPersonId → EventId → Prop
  seriouslyPromisedAdequateRepairOfHarmAndScandal : PhysicalPersonId → EventId → Prop

/-- Appropriate reparation is assessed for the actual harm and scandal here;
a genuine promise concerns both, and can suffice before actual repair. -/
def ContumacyDepartedByCanon1347p2 (c : CensureContumacyCaseByCanon1347) : Prop :=
  c.trulyRepentedOf c.offender c.delict ∧
  ((c.adequatelyRepairedHarmOf c.offender c.delict ∧
    c.adequatelyRepairedScandalOf c.offender c.delict) ∨
    c.seriouslyPromisedAdequateRepairOfHarmAndScandal c.offender c.delict)

theorem canon1347p1_censure_requires_warning_and_adequate_repentance_time
    (c : CensureWarningCaseByCanon1347) (h : CensureValidityRequirementByCanon1347 c) :
    0 < c.warningCount ∧ c.warnedToWithdrawFromContumacy ∧
    c.qualifyingWarningAt < c.impositionAt ∧ c.allottedTimeAdequateForRepentance :=
  ⟨h.2.2.1, h.2.2.2.1, Nat.lt_of_lt_of_le h.2.2.2.2.1 h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem canon1347p2_contumacy_ceases_only_with_repentance_and_reparation_or_promise
    (c : CensureContumacyCaseByCanon1347) (h : ContumacyDepartedByCanon1347p2 c) :
    c.trulyRepentedOf c.offender c.delict ∧
    ((c.adequatelyRepairedHarmOf c.offender c.delict ∧
      c.adequatelyRepairedScandalOf c.offender c.delict) ∨
      c.seriouslyPromisedAdequateRepairOfHarmAndScandal c.offender c.delict) := h

theorem canon1347p1_warning_omission_blocks_validity_requirement
    (c : CensureWarningCaseByCanon1347) (noWarning : c.warningCount = 0) :
    ¬ CensureValidityRequirementByCanon1347 c := by
  intro valid
  have positive := valid.2.2.1
  rw [noWarning] at positive
  exact Nat.lt_irrefl 0 positive

/-! C.1352 distinguishes suspension of a sacramental prohibition in danger
of death from the separate scandal/infamy qualification for an un-declared,
non-notorious automatic penalty. -/
inductive SacramentalProhibitionActByCanon1352p1 where
  | receiveSacrament | receiveSacramental | celebrateSacrament | celebrateSacramental | otherAct
  deriving DecidableEq, Repr

structure SacramentalReceptionProhibitionCaseByCanon1352p1 where
  offender : PhysicalPersonId
  penalty : EventId
  prohibitedAct : ActId
  actKind : SacramentalProhibitionActByCanon1352p1
  underlyingPenaltyProhibitsActAt : PhysicalPersonId → EventId → ActId → Instant → Prop
  offenderInDangerOfDeathAt : PhysicalPersonId → Instant → Prop

def SuspensionByDangerOfDeathByCanon1352p1
    (c : SacramentalReceptionProhibitionCaseByCanon1352p1) (atTime : Instant) : Prop :=
  c.underlyingPenaltyProhibitsActAt c.offender c.penalty c.prohibitedAct atTime ∧
  (c.actKind = .receiveSacrament ∨ c.actKind = .receiveSacramental) ∧
  c.offenderInDangerOfDeathAt c.offender atTime

inductive DeclarationReviewByCanon1352p2 where
  | undeclared | declared | unreviewed
  deriving DecidableEq, Repr

inductive NotorietyReviewByCanon1352p2 where
  | nonnotorious | notorious | unreviewed
  deriving DecidableEq, Repr

structure PenaltyObservanceByCanon1352 where
  offender : PhysicalPersonId
  penalty : EventId
  currentPlace : TerritoryId
  assessedAt : Instant
  mode : PenaltyMode
  penaltyActuallyAttachedAt : PhysicalPersonId → EventId → Instant → Prop
  offenderAtPlace : PhysicalPersonId → Instant → TerritoryId → Prop
  declarationReview : PhysicalPersonId → EventId → Instant → DeclarationReviewByCanon1352p2
  localNotorietyReview : PhysicalPersonId → EventId → TerritoryId → Instant → NotorietyReviewByCanon1352p2
  underlyingObservanceComponent : PhysicalPersonId → EventId → ActId → Instant → Prop
  /-- Qualified review of the exact extent for which observance cannot be
  maintained without the named risk, taking the actual observance plan into
  account. No risk may be attributed to a different safe component. -/
  cannotObserveComponentWithoutGraveScandal : PhysicalPersonId → EventId → ActId → TerritoryId → Instant → Prop
  cannotObserveComponentWithoutInfamy : PhysicalPersonId → EventId → ActId → TerritoryId → Instant → Prop

def UndeclaredNonnotoriousAutomaticPenaltyReviewByCanon1352p2 (c : PenaltyObservanceByCanon1352) : Prop :=
  c.mode = .lataeSententiae ∧ c.penaltyActuallyAttachedAt c.offender c.penalty c.assessedAt ∧
  c.offenderAtPlace c.offender c.assessedAt c.currentPlace ∧
  c.declarationReview c.offender c.penalty c.assessedAt = .undeclared ∧
  c.localNotorietyReview c.offender c.penalty c.currentPlace c.assessedAt = .nonnotorious

def ObservanceDutySuspendedByCanon1352p2 (c : PenaltyObservanceByCanon1352) (component : ActId) : Prop :=
  UndeclaredNonnotoriousAutomaticPenaltyReviewByCanon1352p2 c ∧
  c.underlyingObservanceComponent c.offender c.penalty component c.assessedAt ∧
  (c.cannotObserveComponentWithoutGraveScandal c.offender c.penalty component c.currentPlace c.assessedAt ∨
   c.cannotObserveComponentWithoutInfamy c.offender c.penalty component c.currentPlace c.assessedAt)

def WholeObservanceDutySuspendedByCanon1352p2 (c : PenaltyObservanceByCanon1352) : Prop :=
  (∃ component, c.underlyingObservanceComponent c.offender c.penalty component c.assessedAt) ∧
  ∀ component, c.underlyingObservanceComponent c.offender c.penalty component c.assessedAt →
    ObservanceDutySuspendedByCanon1352p2 c component

def PartialObservanceDutySuspendedByCanon1352p2 (c : PenaltyObservanceByCanon1352) : Prop :=
  (∃ component, ObservanceDutySuspendedByCanon1352p2 c component) ∧
  ∃ component, c.underlyingObservanceComponent c.offender c.penalty component c.assessedAt ∧
    ¬ ObservanceDutySuspendedByCanon1352p2 c component

theorem canon1352p1_danger_of_death_suspends_sacramental_prohibition
    (c : SacramentalReceptionProhibitionCaseByCanon1352p1) (atTime : Instant)
    (prohibition : c.underlyingPenaltyProhibitsActAt c.offender c.penalty c.prohibitedAct atTime)
    (reception : c.actKind = .receiveSacrament ∨ c.actKind = .receiveSacramental)
    (danger : c.offenderInDangerOfDeathAt c.offender atTime) :
    SuspensionByDangerOfDeathByCanon1352p1 c atTime := ⟨prohibition, reception, danger⟩

theorem canon1352p1_no_current_danger_no_suspension_under_this_clause
    (c : SacramentalReceptionProhibitionCaseByCanon1352p1) (atTime : Instant)
    (noDanger : ¬ c.offenderInDangerOfDeathAt c.offender atTime) :
    ¬ SuspensionByDangerOfDeathByCanon1352p1 c atTime := fun h => noDanger h.2.2

theorem canon1352p2_declared_penalty_does_not_meet_unannounced_penalty_suspension
    (c : PenaltyObservanceByCanon1352) (component : ActId)
    (declared : c.declarationReview c.offender c.penalty c.assessedAt = .declared) :
    ¬ ObservanceDutySuspendedByCanon1352p2 c component := by
  intro suspended
  have wrong : DeclarationReviewByCanon1352p2.declared = .undeclared :=
    declared.symm.trans suspended.1.2.2.2.1
  contradiction

theorem canon1352p2_2021_current_local_risk_suspends_affected_observance
    (c : PenaltyObservanceByCanon1352) (component : ActId)
    (review : UndeclaredNonnotoriousAutomaticPenaltyReviewByCanon1352p2 c)
    (underlying : c.underlyingObservanceComponent c.offender c.penalty component c.assessedAt)
    (risk : c.cannotObserveComponentWithoutGraveScandal c.offender c.penalty component c.currentPlace c.assessedAt ∨
      c.cannotObserveComponentWithoutInfamy c.offender c.penalty component c.currentPlace c.assessedAt) :
    ObservanceDutySuspendedByCanon1352p2 c component := ⟨review, underlying, risk⟩

theorem canon1352p2_2021_partial_suspension_does_not_establish_whole
    (c : PenaltyObservanceByCanon1352) (partialScope : PartialObservanceDutySuspendedByCanon1352p2 c) :
    ¬ WholeObservanceDutySuspendedByCanon1352p2 c := by
  intro wholeScope
  obtain ⟨component, underlying, noSuspension⟩ := partialScope.2
  exact noSuspension (wholeScope.2 component underlying)

/-! C.1355 keeps remission authority dependent on the penalty's mode and
declaration status, reservation, and the authority's relation to the case. -/
inductive RemissionAuthorityRoleByCanon1355 where
  | promotingOrdinary
  | decreeImposingOrdinary
  | ordinaryOfPlaceAfterConsultation
  | ordinaryOfSubordinate
  | ordinaryOfTerritoryOrOffensePlace
  | bishopInSacramentalConfession
  deriving DecidableEq, Repr

inductive LawPenaltyAttachmentStageByCanon1355 where
  | imposed | declared | incurredUndeclared | notAttached | unreviewed
  deriving DecidableEq, Repr

inductive ApostolicReservationStatusByCanon1355 where
  | notReservedToApostolicSee | reservedToApostolicSee | unreviewed
  deriving DecidableEq, Repr

structure LawPenaltyRemissionCaseByCanon1355 where
  offender : PhysicalPersonId
  law : VersionId
  penalty : EventId
  prospectiveRemitter : SubjectId
  mode : PenaltyMode
  lawConstitutesPenalty : VersionId → EventId → Prop
  currentPenaltyStageForOffender : PhysicalPersonId → EventId → LawPenaltyAttachmentStageByCanon1355
  apostolicReservationReview : EventId → ApostolicReservationStatusByCanon1355

def OriginalLawPenaltyScopeByCanon1355p1 (c : LawPenaltyRemissionCaseByCanon1355) : Prop :=
  c.lawConstitutesPenalty c.law c.penalty ∧
  (c.currentPenaltyStageForOffender c.offender c.penalty = .imposed ∨
   c.currentPenaltyStageForOffender c.offender c.penalty = .declared) ∧
  c.apostolicReservationReview c.penalty = .notReservedToApostolicSee

def UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 (c : LawPenaltyRemissionCaseByCanon1355) : Prop :=
  c.lawConstitutesPenalty c.law c.penalty ∧ c.mode = .lataeSententiae ∧
  c.currentPenaltyStageForOffender c.offender c.penalty = .incurredUndeclared ∧
  c.apostolicReservationReview c.penalty = .notReservedToApostolicSee

def RevisedLawPenaltyScopeByCanon1355p1 (c : LawPenaltyRemissionCaseByCanon1355) : Prop :=
  c.lawConstitutesPenalty c.law c.penalty ∧
  ((c.mode = .ferendaeSententiae ∧ c.currentPenaltyStageForOffender c.offender c.penalty = .imposed) ∨
   (c.mode = .lataeSententiae ∧ c.currentPenaltyStageForOffender c.offender c.penalty = .declared)) ∧
  c.apostolicReservationReview c.penalty = .notReservedToApostolicSee

inductive RemissionRelevantPenaltyActionByCanon1355p1i1 where
  | impose | declare | other
  deriving DecidableEq, Repr

structure RemissionOrdinaryParticipationReviewByCanon1355p1i1 where
  ordinaryQualified : SubjectId → Prop
  promotedProceeding : EventId
  proceedingPurpose : RemissionRelevantPenaltyActionByCanon1355p1i1
  ordinaryPromotedJudicialProceeding : SubjectId → EventId → PhysicalPersonId → EventId →
    RemissionRelevantPenaltyActionByCanon1355p1i1 → Prop
  decree : EventId
  decreeAction : RemissionRelevantPenaltyActionByCanon1355p1i1
  decreeActor : SubjectId
  actorAuthorizedByOrdinary : SubjectId → SubjectId → EventId → Prop
  actorActuallyDecreedPenalty : SubjectId → EventId → PhysicalPersonId → EventId →
    RemissionRelevantPenaltyActionByCanon1355p1i1 → Prop

def PromotingOrdinaryForIdentifiedPenalty (offender : PhysicalPersonId) (penalty : EventId)
    (ordinary : SubjectId) (facts : RemissionOrdinaryParticipationReviewByCanon1355p1i1) : Prop :=
  facts.ordinaryQualified ordinary ∧
  (facts.proceedingPurpose = .impose ∨ facts.proceedingPurpose = .declare) ∧
  facts.ordinaryPromotedJudicialProceeding ordinary facts.promotedProceeding offender penalty facts.proceedingPurpose

def DecreeingOrdinaryForIdentifiedPenalty (offender : PhysicalPersonId) (penalty : EventId)
    (ordinary : SubjectId) (facts : RemissionOrdinaryParticipationReviewByCanon1355p1i1) : Prop :=
  facts.ordinaryQualified ordinary ∧
  (facts.decreeAction = .impose ∨ facts.decreeAction = .declare) ∧
  (facts.decreeActor = ordinary ∨ facts.actorAuthorizedByOrdinary ordinary facts.decreeActor facts.decree) ∧
  facts.actorActuallyDecreedPenalty facts.decreeActor facts.decree offender penalty facts.decreeAction

def PromotingOrdinaryForPenaltyByCanon1355p1i1 (c : LawPenaltyRemissionCaseByCanon1355)
    (ordinary : SubjectId) (facts : RemissionOrdinaryParticipationReviewByCanon1355p1i1) : Prop :=
  PromotingOrdinaryForIdentifiedPenalty c.offender c.penalty ordinary facts

def DecreeingOrdinaryForPenaltyByCanon1355p1i1 (c : LawPenaltyRemissionCaseByCanon1355)
    (ordinary : SubjectId) (facts : RemissionOrdinaryParticipationReviewByCanon1355p1i1) : Prop :=
  DecreeingOrdinaryForIdentifiedPenalty c.offender c.penalty ordinary facts

structure LocalOrdinaryConsultationReviewByCanon1355p1i2 where
  place : TerritoryId
  currentPresenceOfOffender : PhysicalPersonId → TerritoryId → Prop
  ordinaryOfPlace : SubjectId → TerritoryId → Prop
  referencedOrdinary : SubjectId
  actualPriorConsultation : SubjectId → SubjectId → PhysicalPersonId → EventId → Prop
  extraordinaryCircumstances : SubjectId → SubjectId → EventId → Prop
  consultationImpossibleBecauseOfCircumstances : SubjectId → SubjectId → EventId → Prop

def LocalOrdinaryWithConsultationByCanon1355p1i2 (c : LawPenaltyRemissionCaseByCanon1355)
    (participation : RemissionOrdinaryParticipationReviewByCanon1355p1i1)
    (review : LocalOrdinaryConsultationReviewByCanon1355p1i2) : Prop :=
  review.currentPresenceOfOffender c.offender review.place ∧
  review.ordinaryOfPlace c.prospectiveRemitter review.place ∧
  (PromotingOrdinaryForPenaltyByCanon1355p1i1 c review.referencedOrdinary participation ∨
    DecreeingOrdinaryForPenaltyByCanon1355p1i1 c review.referencedOrdinary participation) ∧
  (review.actualPriorConsultation c.prospectiveRemitter review.referencedOrdinary c.offender c.penalty ∨
    (review.extraordinaryCircumstances c.prospectiveRemitter review.referencedOrdinary c.penalty ∧
     review.consultationImpossibleBecauseOfCircumstances c.prospectiveRemitter review.referencedOrdinary c.penalty))

structure UndeclaredRemissionRelationsByCanon1355p2 where
  qualifiedOrdinaryOfSubject : SubjectId → PhysicalPersonId → Prop
  territory : TerritoryId
  qualifiedOrdinaryOfTerritory : SubjectId → TerritoryId → Prop
  offenderCurrentlyPresentIn : PhysicalPersonId → TerritoryId → Prop
  offense : EventId
  penaltyForOffenseOfPerson : EventId → PhysicalPersonId → EventId → Prop
  offenderCommittedOffenseIn : PhysicalPersonId → EventId → TerritoryId → Prop
  qualifiedBishop : SubjectId → Prop
  confession : EventId
  proposedRemission : EventId
  actualSacramentalConfessionWith : SubjectId → PhysicalPersonId → EventId → Prop
  proposedRemissionWithinConfession : EventId → EventId → SubjectId → PhysicalPersonId → EventId → Prop

def OrdinaryOfSubjectByCanon1355p2 (c : LawPenaltyRemissionCaseByCanon1355)
    (facts : UndeclaredRemissionRelationsByCanon1355p2) : Prop :=
  facts.qualifiedOrdinaryOfSubject c.prospectiveRemitter c.offender

def OrdinaryOfTerritoryOrOffenseByCanon1355p2 (c : LawPenaltyRemissionCaseByCanon1355)
    (facts : UndeclaredRemissionRelationsByCanon1355p2) : Prop :=
  facts.qualifiedOrdinaryOfTerritory c.prospectiveRemitter facts.territory ∧
  (facts.offenderCurrentlyPresentIn c.offender facts.territory ∨
    (facts.penaltyForOffenseOfPerson c.penalty c.offender facts.offense ∧
     facts.offenderCommittedOffenseIn c.offender facts.offense facts.territory))

def BishopInSacramentalConfessionByCanon1355p2 (c : LawPenaltyRemissionCaseByCanon1355)
    (facts : UndeclaredRemissionRelationsByCanon1355p2) : Prop :=
  facts.qualifiedBishop c.prospectiveRemitter ∧
  facts.actualSacramentalConfessionWith c.prospectiveRemitter c.offender facts.confession ∧
  facts.proposedRemissionWithinConfession facts.proposedRemission facts.confession c.prospectiveRemitter c.offender c.penalty

structure RemissionCaseByCanon1355 where
  base : LawPenaltyRemissionCaseByCanon1355
  participation : RemissionOrdinaryParticipationReviewByCanon1355p1i1
  localConsultation : LocalOrdinaryConsultationReviewByCanon1355p1i2
  undeclaredRelations : UndeclaredRemissionRelationsByCanon1355p2

def CanRemitByCanon1355 (c : RemissionCaseByCanon1355)
    (role : RemissionAuthorityRoleByCanon1355) : Prop :=
  match role with
  | .promotingOrdinary => RevisedLawPenaltyScopeByCanon1355p1 c.base ∧ PromotingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation
  | .decreeImposingOrdinary => RevisedLawPenaltyScopeByCanon1355p1 c.base ∧
      DecreeingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation
  | .ordinaryOfPlaceAfterConsultation => RevisedLawPenaltyScopeByCanon1355p1 c.base ∧
      LocalOrdinaryWithConsultationByCanon1355p1i2 c.base c.participation c.localConsultation
  | .ordinaryOfSubordinate => UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c.base ∧ OrdinaryOfSubjectByCanon1355p2 c.base c.undeclaredRelations
  | .ordinaryOfTerritoryOrOffensePlace => UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c.base ∧
      OrdinaryOfTerritoryOrOffenseByCanon1355p2 c.base c.undeclaredRelations
  | .bishopInSacramentalConfession => UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c.base ∧
      BishopInSacramentalConfessionByCanon1355p2 c.base c.undeclaredRelations

theorem canon1355_reserved_penalty_excludes_remission_under_this_rule
    (c : RemissionCaseByCanon1355) (role : RemissionAuthorityRoleByCanon1355)
    (reserved : c.base.apostolicReservationReview c.base.penalty = .reservedToApostolicSee) :
    ¬ CanRemitByCanon1355 c role := by
  intro permitted
  have notReserved : c.base.apostolicReservationReview c.base.penalty = .notReservedToApostolicSee := by
    cases role
    · exact permitted.1.2.2
    · exact permitted.1.2.2
    · exact permitted.1.2.2
    · exact permitted.1.2.2.2
    · exact permitted.1.2.2.2
    · exact permitted.1.2.2.2
  have wrong := reserved.symm.trans notReserved
  contradiction

theorem canon1355p1_2021_exact_mode_stage_law_and_no_reservation_establish_scope
    (c : LawPenaltyRemissionCaseByCanon1355) (law : c.lawConstitutesPenalty c.law c.penalty)
    (stage : (c.mode = .ferendaeSententiae ∧ c.currentPenaltyStageForOffender c.offender c.penalty = .imposed) ∨
      (c.mode = .lataeSententiae ∧ c.currentPenaltyStageForOffender c.offender c.penalty = .declared))
    (unreserved : c.apostolicReservationReview c.penalty = .notReservedToApostolicSee) :
    RevisedLawPenaltyScopeByCanon1355p1 c := ⟨law, stage, unreserved⟩

theorem canon1355p1_2021_each_listed_route_needs_common_scope
    (c : RemissionCaseByCanon1355)
    (route : CanRemitByCanon1355 c .promotingOrdinary ∨ CanRemitByCanon1355 c .decreeImposingOrdinary ∨
       CanRemitByCanon1355 c .ordinaryOfPlaceAfterConsultation) : RevisedLawPenaltyScopeByCanon1355p1 c.base := by
  rcases route with promoted | decreed | localRoute
  · exact promoted.1
  · exact decreed.1
  · exact localRoute.1

theorem canon1355p2_2021_undeclared_automatic_law_penalty_unreserved_scope
    (c : LawPenaltyRemissionCaseByCanon1355) (law : c.lawConstitutesPenalty c.law c.penalty)
    (mode : c.mode = .lataeSententiae)
    (stage : c.currentPenaltyStageForOffender c.offender c.penalty = .incurredUndeclared)
    (unreserved : c.apostolicReservationReview c.penalty = .notReservedToApostolicSee) :
    UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c := ⟨law, mode, stage, unreserved⟩

theorem canon1355p2_2021_each_listed_route_needs_undeclared_automatic_scope
    (c : RemissionCaseByCanon1355)
    (route : CanRemitByCanon1355 c .ordinaryOfSubordinate ∨
      CanRemitByCanon1355 c .ordinaryOfTerritoryOrOffensePlace ∨ CanRemitByCanon1355 c .bishopInSacramentalConfession) :
    UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c.base := by
  rcases route with subject | territory | bishop
  · exact subject.1
  · exact territory.1
  · exact bishop.1

theorem canon1355p2_bishop_can_remit_undeclared_latae_penalty_in_confession
    (c : RemissionCaseByCanon1355) (scope : UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c.base)
    (inConfession : BishopInSacramentalConfessionByCanon1355p2 c.base c.undeclaredRelations) :
    CanRemitByCanon1355 c .bishopInSacramentalConfession := ⟨scope, inConfession⟩

theorem canon1355p1_promoting_ordinary_remits_unreserved_penalty
    (c : RemissionCaseByCanon1355) (scope : RevisedLawPenaltyScopeByCanon1355p1 c.base)
    (promoted : PromotingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation) :
    CanRemitByCanon1355 c .promotingOrdinary := ⟨scope, promoted⟩

theorem canon1355p1_decree_imposing_ordinary_has_separate_remission_route
    (c : RemissionCaseByCanon1355) (scope : RevisedLawPenaltyScopeByCanon1355p1 c.base)
    (imposedOrDeclared : DecreeingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation) :
    CanRemitByCanon1355 c .decreeImposingOrdinary := ⟨scope, imposedOrDeclared⟩

theorem canon1355p1_promoter_route_requires_promoting_ordinary_to_promote
    (c : RemissionCaseByCanon1355)
    (permitted : CanRemitByCanon1355 c .promotingOrdinary) :
    PromotingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation := permitted.2

/-! C.1350 protects clerical sustenance when penalties are imposed, subject
to the stated dismissal exception, and provides a separate duty toward a
needy cleric dismissed from the clerical state. -/
inductive ClericalPenaltyKindByCanon1350 where
  | otherThanDismissal
  | dismissalFromClericalState
  deriving DecidableEq, Repr

structure ClericalSustenanceCaseByCanon1350p1 where
  subject : PhysicalPersonId
  penaltyIdentity : EventId
  subjectIsClericAtImposition : Prop
  proposedPenaltyIsToBeImposed : Prop
  penaltyKind : ClericalPenaltyKindByCanon1350
  meansNecessaryForDecentSustenance : PhysicalPersonId → Nat → Prop
  meansAvailableAfterProposedPenalty : PhysicalPersonId → EventId → Nat → Prop

def ClericalSustenanceMustBeProtectedByCanon1350p1 (c : ClericalSustenanceCaseByCanon1350p1) : Prop :=
  c.subjectIsClericAtImposition ∧ c.proposedPenaltyIsToBeImposed ∧
  c.penaltyKind ≠ .dismissalFromClericalState

def NecessaryMeansForDecentSustenancePreservedByCanon1350p1 (c : ClericalSustenanceCaseByCanon1350p1) : Prop :=
  ∀ means, c.meansNecessaryForDecentSustenance c.subject means →
    c.meansAvailableAfterProposedPenalty c.subject c.penaltyIdentity means

def ClericalSustenanceSafeguardSatisfiedByCanon1350p1 (c : ClericalSustenanceCaseByCanon1350p1) : Prop :=
  ClericalSustenanceMustBeProtectedByCanon1350p1 c ∧
  NecessaryMeansForDecentSustenancePreservedByCanon1350p1 c

structure DismissalCareCaseByCanon1350p2 where
  dismissedPerson : PhysicalPersonId
  dismissalPenalty : EventId
  respondingOrdinary : PhysicalPersonId
  actuallyDismissedFromClericalStateByPenalty : PhysicalPersonId → EventId → Prop
  trulyInNeedBecauseOfPenalty : PhysicalPersonId → EventId → Prop
  competentOrdinaryForDismissedPerson : PhysicalPersonId → PhysicalPersonId → Prop

def OriginalCareDutyByCanon1350p2 (c : DismissalCareCaseByCanon1350p2) : Prop :=
  c.actuallyDismissedFromClericalStateByPenalty c.dismissedPerson c.dismissalPenalty ∧
  c.trulyInNeedBecauseOfPenalty c.dismissedPerson c.dismissalPenalty ∧
  c.competentOrdinaryForDismissedPerson c.respondingOrdinary c.dismissedPerson

inductive DismissalAssistanceKindByCanon1350p2 where
  | conferralOfOffice
  | conferralOfMinistry
  | conferralOfFunction
  | otherAssistance
  deriving DecidableEq, Repr

structure DismissalAssistanceMethodByCanon1350p2 where
  id : EventId
  kind : DismissalAssistanceKindByCanon1350p2
  deriving DecidableEq, Repr

structure DismissalCareProposalByCanon1350p2 where
  care : DismissalCareCaseByCanon1350p2
  proposedMethod : DismissalAssistanceMethodByCanon1350p2
  feasibleForOrdinaryToAssist : DismissalAssistanceMethodByCanon1350p2 → Prop
  allowedUnderIndependentApplicableRules : DismissalAssistanceMethodByCanon1350p2 → Prop
  betterCareForPersonThan : DismissalAssistanceMethodByCanon1350p2 → DismissalAssistanceMethodByCanon1350p2 → Prop

def OriginalFeasibleCareMethodByCanon1350p2 (c : DismissalCareProposalByCanon1350p2)
    (m : DismissalAssistanceMethodByCanon1350p2) : Prop :=
  c.feasibleForOrdinaryToAssist m ∧ c.allowedUnderIndependentApplicableRules m

def OriginalBestPossibleCareScreenByCanon1350p2 (c : DismissalCareProposalByCanon1350p2) : Prop :=
  OriginalCareDutyByCanon1350p2 c.care ∧ OriginalFeasibleCareMethodByCanon1350p2 c c.proposedMethod ∧
  ∀ other, OriginalFeasibleCareMethodByCanon1350p2 c other → ¬ c.betterCareForPersonThan other c.proposedMethod

/-- The same care obligation remains; revised §2 additionally excludes
providing care through conferral of an office, ministry, or function. -/
abbrev OrdinaryMustProvideForDismissedClericByCanon1350p2 := OriginalCareDutyByCanon1350p2

def RevisedFeasibleCareMethodByCanon1350p2 (c : DismissalCareProposalByCanon1350p2)
    (m : DismissalAssistanceMethodByCanon1350p2) : Prop :=
  OriginalFeasibleCareMethodByCanon1350p2 c m ∧ m.kind = .otherAssistance

def RevisedBestPossibleCareScreenByCanon1350p2 (c : DismissalCareProposalByCanon1350p2) : Prop :=
  OrdinaryMustProvideForDismissedClericByCanon1350p2 c.care ∧
  RevisedFeasibleCareMethodByCanon1350p2 c c.proposedMethod ∧
  ∀ other, RevisedFeasibleCareMethodByCanon1350p2 c other →
    ¬ c.betterCareForPersonThan other c.proposedMethod

theorem canon1350p2_ordinary_provides_for_needy_dismissed_cleric
    (c : DismissalCareCaseByCanon1350p2)
    (dismissed : c.actuallyDismissedFromClericalStateByPenalty c.dismissedPerson c.dismissalPenalty)
    (need : c.trulyInNeedBecauseOfPenalty c.dismissedPerson c.dismissalPenalty)
    (ordinary : c.competentOrdinaryForDismissedPerson c.respondingOrdinary c.dismissedPerson) :
    OrdinaryMustProvideForDismissedClericByCanon1350p2 c := ⟨dismissed, need, ordinary⟩

theorem canon1350p2_2021_prohibited_conferral_no_this_care_screen
    (c : DismissalCareProposalByCanon1350p2) (confers : c.proposedMethod.kind ≠ .otherAssistance) :
    ¬ RevisedBestPossibleCareScreenByCanon1350p2 c := fun h => confers h.2.1.2

theorem canon1350p2_2021_best_feasible_nonconferral_care_meets_local_screen
    (c : DismissalCareProposalByCanon1350p2) (duty : OrdinaryMustProvideForDismissedClericByCanon1350p2 c.care)
    (feasible : RevisedFeasibleCareMethodByCanon1350p2 c c.proposedMethod)
    (best : ∀ other, RevisedFeasibleCareMethodByCanon1350p2 c other →
      ¬ c.betterCareForPersonThan other c.proposedMethod) :
    RevisedBestPossibleCareScreenByCanon1350p2 c := ⟨duty, feasible, best⟩

theorem canon1350p1_penalty_except_dismissal_protects_necessary_sustenance
    (c : ClericalSustenanceCaseByCanon1350p1)
    (cleric : c.subjectIsClericAtImposition) (imposition : c.proposedPenaltyIsToBeImposed)
    (notDismissal : c.penaltyKind ≠ .dismissalFromClericalState) :
    ClericalSustenanceMustBeProtectedByCanon1350p1 c := ⟨cleric, imposition, notDismissal⟩

theorem canon1350p1_no_required_means_may_be_lost_under_safeguard
    (c : ClericalSustenanceCaseByCanon1350p1)
    (safeguard : ClericalSustenanceSafeguardSatisfiedByCanon1350p1 c)
    (means : Nat) (necessary : c.meansNecessaryForDecentSustenance c.subject means) :
    c.meansAvailableAfterProposedPenalty c.subject c.penaltyIdentity means :=
  safeguard.2 means necessary

theorem canon1350p1_dismissal_is_outside_the_general_support_protection
    (c : ClericalSustenanceCaseByCanon1350p1)
    (dismissed : c.penaltyKind = .dismissalFromClericalState) :
    ¬ ClericalSustenanceMustBeProtectedByCanon1350p1 c := by
  intro protects
  exact protects.2.2 dismissed

/-! C.1326 encodes the four listed aggravating circumstances separately from
the consequences attached to any established §1 circumstance. -/
structure AggravatingFactsByCanon1326p1 where
  judgeCompetentForPenalty : Prop
  delictEstablished : Prop
  prescribedPenaltyEstablished : Prop
  continuesOffendingAfterConviction : Bool
  continuesOffendingAfterPenaltyDeclaration : Bool
  persistentBadWillPrudentlyInferable : Bool
  holdsDignity : Bool
  abusedAuthorityToCommitOffense : Bool
  abusedOfficeToCommitOffense : Bool
  penaltyEstablishedForCulpableOffense : Bool
  eventForeseen : Bool
  omittedAvoidancePrecautionsAnyDiligentPersonWouldTake : Bool
  offendedInIntoxication : Bool
  intoxicationDeliberatelySoughtToCommitOffense : Bool
  intoxicationDeliberatelySoughtToExcuseOffense : Bool
  offendedInOtherMentalDisturbance : Bool
  otherDisturbanceDeliberatelySoughtToCommitOffense : Bool
  otherDisturbanceDeliberatelySoughtToExcuseOffense : Bool
  offendedBecauseOfPassion : Bool
  thatPassionVoluntarilyExcited : Bool
  thatPassionVoluntarilyNourished : Bool

def AggravationContextByCanon1326p1 (c : AggravatingFactsByCanon1326p1) : Prop :=
  c.judgeCompetentForPenalty ∧ c.delictEstablished ∧ c.prescribedPenaltyEstablished

def PersistentOffendingGroundByCanon1326p1i1 (c : AggravatingFactsByCanon1326p1) : Prop :=
  (c.continuesOffendingAfterConviction = true ∨
    c.continuesOffendingAfterPenaltyDeclaration = true) ∧
    c.persistentBadWillPrudentlyInferable = true

def DignityOrAbuseGroundByCanon1326p1i2 (c : AggravatingFactsByCanon1326p1) : Prop :=
  c.holdsDignity = true ∨
    c.abusedAuthorityToCommitOffense = true ∨ c.abusedOfficeToCommitOffense = true

def ForeseenCulpableOffenseGroundByCanon1326p1i3 (c : AggravatingFactsByCanon1326p1) : Prop :=
  c.penaltyEstablishedForCulpableOffense = true ∧ c.eventForeseen = true ∧
    c.omittedAvoidancePrecautionsAnyDiligentPersonWouldTake = true

/-- Each mental-state qualification concerns the same state in which the
offense was committed. The passion route concerns its cause. -/
def DeliberateDisturbanceOrPassionGroundByCanon1326p1i4
    (c : AggravatingFactsByCanon1326p1) : Prop :=
  (c.offendedInIntoxication = true ∧
    (c.intoxicationDeliberatelySoughtToCommitOffense = true ∨
      c.intoxicationDeliberatelySoughtToExcuseOffense = true)) ∨
  (c.offendedInOtherMentalDisturbance = true ∧
    (c.otherDisturbanceDeliberatelySoughtToCommitOffense = true ∨
      c.otherDisturbanceDeliberatelySoughtToExcuseOffense = true)) ∨
  (c.offendedBecauseOfPassion = true ∧
    (c.thatPassionVoluntarilyExcited = true ∨ c.thatPassionVoluntarilyNourished = true))

def AggravatingCircumstanceByCanon1326p1 (c : AggravatingFactsByCanon1326p1) : Prop :=
  PersistentOffendingGroundByCanon1326p1i1 c \/
    DignityOrAbuseGroundByCanon1326p1i2 c \/
    ForeseenCulpableOffenseGroundByCanon1326p1i3 c \/
    DeliberateDisturbanceOrPassionGroundByCanon1326p1i4 c

structure AggravatedPenaltySelectionByCanon1326p1 where
  facts : AggravatingFactsByCanon1326p1
  -- Severity comparison against the prescribed sanction is a qualified
  -- legal judgment about the selected penalty, not an invented numeric scale.
  selectedPenaltyReviewedMoreSevereThanPrescribed : Prop

/-! In the original c.1326 §1 the judge *may* punish more severely upon
one of three grounds. The revised §1 says the judge *must* do so and adds a
fourth ground. These normative route constructors do not certify a concrete
sentence or interpret the facts of a case. -/
def OriginalAggravatingGroundByCanon1326p1
    (c : AggravatingFactsByCanon1326p1) : Prop :=
  PersistentOffendingGroundByCanon1326p1i1 c ∨
  DignityOrAbuseGroundByCanon1326p1i2 c ∨
  ForeseenCulpableOffenseGroundByCanon1326p1i3 c

inductive OriginalMayIncreasePenaltyByCanon1326p1
    (c : AggravatingFactsByCanon1326p1) : Prop where
  | fromListedGround : AggravationContextByCanon1326p1 c → OriginalAggravatingGroundByCanon1326p1 c →
      OriginalMayIncreasePenaltyByCanon1326p1 c

inductive RevisedMustIncreasePenaltyByCanon1326p1
    (c : AggravatingFactsByCanon1326p1) : Prop where
  | fromListedGround : AggravationContextByCanon1326p1 c → AggravatingCircumstanceByCanon1326p1 c →
      RevisedMustIncreasePenaltyByCanon1326p1 c

def AggravatedSelectionCompliesByCanon1326p1
    (c : AggravatedPenaltySelectionByCanon1326p1) : Prop :=
  RevisedMustIncreasePenaltyByCanon1326p1 c.facts ∧
    c.selectedPenaltyReviewedMoreSevereThanPrescribed

theorem canon1326p1_1983_any_original_ground_permits_aggravation
    (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (ground : OriginalAggravatingGroundByCanon1326p1 c) :
    OriginalMayIncreasePenaltyByCanon1326p1 c :=
  .fromListedGround context ground

theorem canon1326p1_1983_first_ground_permits_aggravation
    (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (continued : c.continuesOffendingAfterConviction = true ∨
      c.continuesOffendingAfterPenaltyDeclaration = true)
    (badWill : c.persistentBadWillPrudentlyInferable = true) :
    OriginalMayIncreasePenaltyByCanon1326p1 c :=
  .fromListedGround context (Or.inl ⟨continued, badWill⟩)

theorem canon1326p1_1983_dignity_or_office_abuse_permits_aggravation
    (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (dignityOrAbuse : DignityOrAbuseGroundByCanon1326p1i2 c) :
    OriginalMayIncreasePenaltyByCanon1326p1 c :=
  .fromListedGround context (Or.inr (Or.inl dignityOrAbuse))

theorem canon1326p1_1983_foreseen_culpable_result_and_omitted_precautions_permit_aggravation
    (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (prescribed : c.penaltyEstablishedForCulpableOffense = true)
    (foreseen : c.eventForeseen = true)
    (omitted : c.omittedAvoidancePrecautionsAnyDiligentPersonWouldTake = true) :
    OriginalMayIncreasePenaltyByCanon1326p1 c :=
  .fromListedGround context (Or.inr (Or.inr ⟨prescribed, foreseen, omitted⟩))

theorem canon1326p1_1983_fourth_revised_ground_alone_does_not_permit_aggravation
    (c : AggravatingFactsByCanon1326p1)
    (noContinuationAfterConviction : c.continuesOffendingAfterConviction = false)
    (noContinuationAfterDeclaration : c.continuesOffendingAfterPenaltyDeclaration = false)
    (noDignityOrAbuse : ¬ DignityOrAbuseGroundByCanon1326p1i2 c)
    (notThirdGround : ¬ ForeseenCulpableOffenseGroundByCanon1326p1i3 c) :
    ¬ OriginalMayIncreasePenaltyByCanon1326p1 c := by
  intro permitted
  cases permitted with
  | fromListedGround _ ground =>
      rcases ground with continued | dignityOrAbuse | foreseen
      · rcases continued.1 with afterConviction | afterDeclaration
        · exact Bool.noConfusion (noContinuationAfterConviction.symm.trans afterConviction)
        · exact Bool.noConfusion (noContinuationAfterDeclaration.symm.trans afterDeclaration)
      · exact noDignityOrAbuse dignityOrAbuse
      · exact notThirdGround foreseen

theorem canon1326p1_1983_no_context_no_aggravation_permission
    (c : AggravatingFactsByCanon1326p1)
    (noContext : ¬ AggravationContextByCanon1326p1 c) :
    ¬ OriginalMayIncreasePenaltyByCanon1326p1 c := by
  intro permitted
  cases permitted with
  | fromListedGround context _ => exact noContext context

theorem canon1326p1_2021_listed_ground_creates_aggravation_duty
    (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (ground : AggravatingCircumstanceByCanon1326p1 c) :
    RevisedMustIncreasePenaltyByCanon1326p1 c :=
  .fromListedGround context ground

theorem canon1326p1_2021_no_context_no_aggravation_duty
    (c : AggravatingFactsByCanon1326p1)
    (noContext : ¬ AggravationContextByCanon1326p1 c) :
    ¬ RevisedMustIncreasePenaltyByCanon1326p1 c := by
  intro duty
  cases duty with
  | fromListedGround context _ => exact noContext context

theorem canon1326p1i1_2021_persistent_bad_will_requires_aggravation
    (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (continued : c.continuesOffendingAfterConviction = true ∨
      c.continuesOffendingAfterPenaltyDeclaration = true)
    (badWill : c.persistentBadWillPrudentlyInferable = true) :
    RevisedMustIncreasePenaltyByCanon1326p1 c :=
  .fromListedGround context (Or.inl ⟨continued, badWill⟩)

theorem canon1326p1i2_2021_dignity_or_office_abuse_requires_aggravation
    (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (dignityOrAbuse : DignityOrAbuseGroundByCanon1326p1i2 c) :
    RevisedMustIncreasePenaltyByCanon1326p1 c :=
  .fromListedGround context (Or.inr (Or.inl dignityOrAbuse))

theorem canon1326p1i3_2021_foreseen_culpable_result_requires_aggravation
    (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (prescribed : c.penaltyEstablishedForCulpableOffense = true)
    (foreseen : c.eventForeseen = true)
    (omitted : c.omittedAvoidancePrecautionsAnyDiligentPersonWouldTake = true) :
    RevisedMustIncreasePenaltyByCanon1326p1 c :=
  .fromListedGround context (Or.inr (Or.inr (Or.inl ⟨prescribed, foreseen, omitted⟩)))

theorem canon1326p1i4_2021_sought_disturbance_or_voluntary_passion_requires_aggravation
    (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (fourth : DeliberateDisturbanceOrPassionGroundByCanon1326p1i4 c) :
    RevisedMustIncreasePenaltyByCanon1326p1 c :=
  .fromListedGround context (Or.inr (Or.inr (Or.inr fourth)))

theorem canon1326p1i4_2021_absent_offense_state_or_causal_passion_no_fourth_ground
    (c : AggravatingFactsByCanon1326p1)
    (noIntoxication : c.offendedInIntoxication = false)
    (noOtherDisturbance : c.offendedInOtherMentalDisturbance = false)
    (noPassionCause : c.offendedBecauseOfPassion = false) :
    ¬ DeliberateDisturbanceOrPassionGroundByCanon1326p1i4 c := by
  simp [DeliberateDisturbanceOrPassionGroundByCanon1326p1i4, noIntoxication,
    noOtherDisturbance, noPassionCause]

theorem canon1326p1_2021_unincreased_selection_fails_duty_compliance
    (c : AggravatedPenaltySelectionByCanon1326p1)
    (notIncreased : ¬ c.selectedPenaltyReviewedMoreSevereThanPrescribed) :
    ¬ AggravatedSelectionCompliesByCanon1326p1 c := by
  intro complies
  exact notIncreased complies.2

inductive AdditionalMeasureByCanon1326p2 where
  | addPenalty
  | addPenance
  deriving DecidableEq, Repr

structure AggravatedPenaltyByCanon1326 where
  facts : AggravatingFactsByCanon1326p1
  prescribedMode : PenaltyMode
  prescribedPenaltyFacultative : Bool

def RevisedAggravatedCaseByCanon1326 (c : AggravatedPenaltyByCanon1326) : Prop :=
  c.facts.delictEstablished ∧ c.facts.prescribedPenaltyEstablished ∧
    AggravatingCircumstanceByCanon1326p1 c.facts

def AdditionalPenaltyOrPenancePermittedByCanon1326p2 (c : AggravatedPenaltyByCanon1326) : Prop :=
  RevisedAggravatedCaseByCanon1326 c ∧ c.prescribedMode = .lataeSententiae

inductive RevisedAdditionalMeasurePermittedByCanon1326p2
    (c : AggravatedPenaltyByCanon1326) : AdditionalMeasureByCanon1326p2 → Prop where
  | penalty : AdditionalPenaltyOrPenancePermittedByCanon1326p2 c →
      RevisedAdditionalMeasurePermittedByCanon1326p2 c .addPenalty
  | penance : AdditionalPenaltyOrPenancePermittedByCanon1326p2 c →
      RevisedAdditionalMeasurePermittedByCanon1326p2 c .addPenance

def FacultativePenaltyBecomesMandatoryByCanon1326p3 (c : AggravatedPenaltyByCanon1326) : Prop :=
  RevisedAggravatedCaseByCanon1326 c ∧ c.prescribedPenaltyFacultative = true

theorem canon1326p2_listed_aggravation_allows_additional_penalty_or_penance
    (c : AggravatedPenaltyByCanon1326)
    (offense : c.facts.delictEstablished)
    (prescribed : c.facts.prescribedPenaltyEstablished)
    (aggravated : AggravatingCircumstanceByCanon1326p1 c.facts)
    (automatic : c.prescribedMode = .lataeSententiae) :
    RevisedAdditionalMeasurePermittedByCanon1326p2 c .addPenalty ∧
      RevisedAdditionalMeasurePermittedByCanon1326p2 c .addPenance :=
  ⟨.penalty ⟨⟨offense, prescribed, aggravated⟩, automatic⟩,
    .penance ⟨⟨offense, prescribed, aggravated⟩, automatic⟩⟩

theorem canon1326p3_listed_aggravation_converts_facultative_penalty_to_mandatory
    (c : AggravatedPenaltyByCanon1326)
    (sameCase : RevisedAggravatedCaseByCanon1326 c)
    (facultative : c.prescribedPenaltyFacultative = true) :
    FacultativePenaltyBecomesMandatoryByCanon1326p3 c := ⟨sameCase, facultative⟩

theorem canon1326p2_nonautomatic_penalty_is_outside_this_additive_rule
    (c : AggravatedPenaltyByCanon1326) (notAutomatic : ¬ (c.prescribedMode = .lataeSententiae)) :
    ¬ AdditionalPenaltyOrPenancePermittedByCanon1326p2 c := by
  intro h
  exact notAutomatic h.2

theorem canon1326p2_2021_no_prescribed_penalty_no_addition_rule
    (c : AggravatedPenaltyByCanon1326) (noPenalty : ¬ c.facts.prescribedPenaltyEstablished) :
    ¬ AdditionalPenaltyOrPenancePermittedByCanon1326p2 c := by
  intro h
  exact noPenalty h.1.2.1

def OriginalAdditionalPenaltyOrPenanceByCanon1326p2
    (c : AggravatingFactsByCanon1326p1) (prescribedMode : PenaltyMode) : Prop :=
  c.delictEstablished ∧ c.prescribedPenaltyEstablished ∧
    OriginalAggravatingGroundByCanon1326p1 c ∧ prescribedMode = .lataeSententiae

inductive OriginalAdditionalMeasurePermittedByCanon1326p2
    (c : AggravatingFactsByCanon1326p1) (prescribedMode : PenaltyMode) :
    AdditionalMeasureByCanon1326p2 → Prop where
  | penalty : OriginalAdditionalPenaltyOrPenanceByCanon1326p2 c prescribedMode →
      OriginalAdditionalMeasurePermittedByCanon1326p2 c prescribedMode .addPenalty
  | penance : OriginalAdditionalPenaltyOrPenanceByCanon1326p2 c prescribedMode →
      OriginalAdditionalMeasurePermittedByCanon1326p2 c prescribedMode .addPenance

theorem canon1326p2_1983_automatic_penalty_with_original_ground_allows_addition
    (c : AggravatingFactsByCanon1326p1)
    (prescribedMode : PenaltyMode)
    (offense : c.delictEstablished)
    (prescribed : c.prescribedPenaltyEstablished)
    (ground : OriginalAggravatingGroundByCanon1326p1 c)
    (automatic : prescribedMode = .lataeSententiae) :
    OriginalAdditionalMeasurePermittedByCanon1326p2 c prescribedMode .addPenalty ∧
      OriginalAdditionalMeasurePermittedByCanon1326p2 c prescribedMode .addPenance :=
  ⟨.penalty ⟨offense, prescribed, ground, automatic⟩,
    .penance ⟨offense, prescribed, ground, automatic⟩⟩

theorem canon1326p2_1983_no_established_prescribed_penalty_no_addition_ground
    (c : AggravatingFactsByCanon1326p1) (mode : PenaltyMode)
    (noPenalty : ¬ c.prescribedPenaltyEstablished) :
    ¬ OriginalAdditionalPenaltyOrPenanceByCanon1326p2 c mode := by
  intro permitted
  exact noPenalty permitted.2.1

theorem canon1326p3_no_listed_aggravation_does_not_make_optional_penalty_mandatory
    (c : AggravatedPenaltyByCanon1326) (noCircumstance : ¬ AggravatingCircumstanceByCanon1326p1 c.facts) :
    Not (FacultativePenaltyBecomesMandatoryByCanon1326p3 c) := by
  intro h
  exact noCircumstance h.1.2.2

theorem canon1326p3_no_prescribed_penalty_no_facultative_conversion
    (c : AggravatedPenaltyByCanon1326) (noPenalty : ¬ c.facts.prescribedPenaltyEstablished) :
    ¬ FacultativePenaltyBecomesMandatoryByCanon1326p3 c := by
  intro h
  exact noPenalty h.1.2.1

theorem canon1326p3_nonfacultative_penalty_no_conversion_under_this_rule
    (c : AggravatedPenaltyByCanon1326) (notFacultative : c.prescribedPenaltyFacultative = false) :
    ¬ FacultativePenaltyBecomesMandatoryByCanon1326p3 c := by
  simp [FacultativePenaltyBecomesMandatoryByCanon1326p3, notFacultative]

/-! C.1349 specifies separate original and revised indeterminate-penalty
requirements. Outside the reviewed antecedent a separate legal norm is needed. -/
inductive PenaltyDeterminationStatusByCanon1349 where
  | indeterminateNoOtherLawProvidingOtherwise
  | determinate
  | otherLawProvidesOtherwise
  | unreviewed
  deriving DecidableEq, Repr

structure IndeterminatePenaltyCandidateByCanon1349 where
  offender : PhysicalPersonId
  delict : EventId
  selectedPenalty : EventId
  qualifiedCompetentJudge : Prop
  determination : PenaltyDeterminationStatusByCanon1349
  selectedKind : SanctionKind
  selectedGraverPenalty : Prop
  selectedPerpetualPenalty : Prop
  gravityReviewedOffender : PhysicalPersonId
  gravityReviewedDelict : EventId
  gravityReviewedPenalty : EventId
  gravityWhollyRequiresSelectedPenalty : Prop

def AbsoluteGravityReviewByCanon1349 (c : IndeterminatePenaltyCandidateByCanon1349) : Prop :=
  c.gravityReviewedOffender = c.offender ∧ c.gravityReviewedDelict = c.delict ∧
  c.gravityReviewedPenalty = c.selectedPenalty ∧ c.gravityWhollyRequiresSelectedPenalty

abbrev OriginalIndeterminateSelectionByCanon1349 := IndeterminatePenaltyCandidateByCanon1349

abbrev OriginalAbsoluteGravityReviewByCanon1349 := AbsoluteGravityReviewByCanon1349

/-- Necessary source-local constraints on an indeterminate penalty under the
historical provision. Censures receive express attention in the 1983 wording.
Cases outside the antecedent are outside this screen. -/
def OriginalIndeterminateSelectionScreenByCanon1349
    (c : OriginalIndeterminateSelectionByCanon1349) : Prop :=
  c.qualifiedCompetentJudge ∧ c.determination = .indeterminateNoOtherLawProvidingOtherwise ∧
    ¬ c.selectedPerpetualPenalty ∧
    ((¬ c.selectedGraverPenalty ∧ c.selectedKind ≠ .censure) ∨ OriginalAbsoluteGravityReviewByCanon1349 c)

theorem canon1349_1983_perpetual_penalty_never_selected_on_this_route
    (c : OriginalIndeterminateSelectionByCanon1349) (perpetual : c.selectedPerpetualPenalty) :
    ¬ OriginalIndeterminateSelectionScreenByCanon1349 c := fun selected => selected.2.2.1 perpetual

theorem canon1349_1983_graver_indeterminate_penalty_needs_whole_gravity
    (c : OriginalIndeterminateSelectionByCanon1349)
    (graver : c.selectedGraverPenalty ∨ c.selectedKind = .censure)
    (selected : OriginalIndeterminateSelectionScreenByCanon1349 c) :
    OriginalAbsoluteGravityReviewByCanon1349 c := by
  rcases selected.2.2.2 with ordinary | gravity
  · rcases graver with grave | censure
    · exact False.elim (ordinary.1 grave)
    · exact False.elim (ordinary.2 censure)
  · exact gravity

theorem canon1349_1983_nonperpetual_ordinary_or_gravity_required_selection_meets_screen
    (c : OriginalIndeterminateSelectionByCanon1349) (judge : c.qualifiedCompetentJudge)
    (scope : c.determination = .indeterminateNoOtherLawProvidingOtherwise)
    (notPerpetual : ¬ c.selectedPerpetualPenalty)
    (gravity : (¬ c.selectedGraverPenalty ∧ c.selectedKind ≠ .censure) ∨
      OriginalAbsoluteGravityReviewByCanon1349 c) :
    OriginalIndeterminateSelectionScreenByCanon1349 c := ⟨judge, scope, notPerpetual, gravity⟩

structure IndeterminatePenaltySelectionByCanon1349 where
  candidate : IndeterminatePenaltyCandidateByCanon1349
  proportionalityReviewedOffender : PhysicalPersonId
  proportionalityReviewedDelict : EventId
  proportionalityReviewedPenalty : EventId
  proportionateToScandalCaused : Prop
  proportionateToGravityOfHarmCaused : Prop

def RevisedProportionalityReviewByCanon1349 (c : IndeterminatePenaltySelectionByCanon1349) : Prop :=
  c.proportionalityReviewedOffender = c.candidate.offender ∧
  c.proportionalityReviewedDelict = c.candidate.delict ∧
  c.proportionalityReviewedPenalty = c.candidate.selectedPenalty ∧
  c.proportionateToScandalCaused ∧ c.proportionateToGravityOfHarmCaused

/-- Required local conditions of the judge's indeterminate selection under the
revised source. The 1983 special mention of censures is absent, so the graver
penalty requirement tracks the qualified gravity classification instead. -/
def RevisedIndeterminateSelectionScreenByCanon1349 (c : IndeterminatePenaltySelectionByCanon1349) : Prop :=
  c.candidate.qualifiedCompetentJudge ∧
  c.candidate.determination = .indeterminateNoOtherLawProvidingOtherwise ∧
  RevisedProportionalityReviewByCanon1349 c ∧ ¬ c.candidate.selectedPerpetualPenalty ∧
  (¬ c.candidate.selectedGraverPenalty ∨ AbsoluteGravityReviewByCanon1349 c.candidate)

theorem canon1349_prohibits_perpetual_penalty_selection
    (c : IndeterminatePenaltySelectionByCanon1349) (perpetual : c.candidate.selectedPerpetualPenalty) :
    ¬ RevisedIndeterminateSelectionScreenByCanon1349 c := fun selected => selected.2.2.2.1 perpetual

theorem canon1349_2021_requires_both_proportionality_parameters
    (c : IndeterminatePenaltySelectionByCanon1349) (selected : RevisedIndeterminateSelectionScreenByCanon1349 c) :
    RevisedProportionalityReviewByCanon1349 c := selected.2.2.1

theorem canon1349_harsher_penalty_is_allowed_only_on_absolute_gravity_in_the_indeterminate_case
    (c : IndeterminatePenaltySelectionByCanon1349) (harsher : c.candidate.selectedGraverPenalty)
    (selected : RevisedIndeterminateSelectionScreenByCanon1349 c) :
    AbsoluteGravityReviewByCanon1349 c.candidate :=
  selected.2.2.2.2.resolve_left (fun ordinary => ordinary harsher)

theorem canon1349_2021_proportionate_nonperpetual_selection_meets_screen
    (c : IndeterminatePenaltySelectionByCanon1349) (judge : c.candidate.qualifiedCompetentJudge)
    (scope : c.candidate.determination = .indeterminateNoOtherLawProvidingOtherwise)
    (proportional : RevisedProportionalityReviewByCanon1349 c)
    (notPerpetual : ¬ c.candidate.selectedPerpetualPenalty)
    (gravity : ¬ c.candidate.selectedGraverPenalty ∨ AbsoluteGravityReviewByCanon1349 c.candidate) :
    RevisedIndeterminateSelectionScreenByCanon1349 c := ⟨judge, scope, proportional, notPerpetual, gravity⟩

/-! C.1344's judicial options retain their distinct predicates: deferment,
abstention or mitigation, and suspension of an expiatory penalty have
different factual preconditions and scandal-repair exceptions. -/
inductive Canon1344JudicialOption where
  | defer | abstain | mitigate | applyPenance | suspendExpiatory
  deriving DecidableEq, Repr

structure JudicialDiscretionContextByCanon1344 where
  competentJudgeForThisPenalty : Prop
  lawUsesMandatoryWords : Bool
  conscienceSupportsOption : Canon1344JudicialOption → Prop
  prudenceSupportsOption : Canon1344JudicialOption → Prop
  actualOptionSelected : Option Canon1344JudicialOption

def ReviewedJudicialDiscretionByCanon1344
    (c : JudicialDiscretionContextByCanon1344) (option : Canon1344JudicialOption) : Prop :=
  c.competentJudgeForThisPenalty ∧ c.conscienceSupportsOption option ∧ c.prudenceSupportsOption option

structure PenaltyDefermentReviewByCanon1344i1 where
  immediateImpositionPosition : Nat
  proposedLaterOpportunityPosition : Nat
  proposedLaterOpportunityReviewedMoreOpportune : Prop
  prematurePunishmentForeseenToCauseGreaterEvils : Prop

def DefermentReviewedGroundByCanon1344i1 (c : PenaltyDefermentReviewByCanon1344i1) : Prop :=
  c.immediateImpositionPosition < c.proposedLaterOpportunityPosition ∧
    c.proposedLaterOpportunityReviewedMoreOpportune ∧
    c.prematurePunishmentForeseenToCauseGreaterEvils

inductive UrgentScandalRepairStatusByCanon1344 where
  | urgent | noUrgentNeed | notReviewed
  deriving DecidableEq, Repr

inductive CivilPenaltyStatusByCanon1344i2 where
  | sufficientlyPunished | sufficientPunishmentForeseen | insufficientOrUnreviewed
  deriving DecidableEq, Repr

inductive InflictedHarmRepairStatusByCanon1344i2 where
  | noHarmInflicted | inflictedHarmRepairedByOffender | inflictedHarmUnrepaired | notReviewed
  deriving DecidableEq, Repr

structure PenaltyMitigationReviewByCanon1344i2 where
  offenderIdentity : Nat
  offenseIdentity : Nat
  reformationReviewedOffenderIdentity : Nat
  repairReviewedOffenseIdentity : Nat
  offenderReformed : Prop
  scandalRepairedBySameOffender : Prop
  harmRepairStatus : InflictedHarmRepairStatusByCanon1344i2
  civilPunishmentReviewedOffenderIdentity : Nat
  civilPunishmentReviewedOffenseIdentity : Nat
  punishmentByCivilAuthority : Prop
  civilPunishmentStatus : CivilPenaltyStatusByCanon1344i2

def OffenderReformedAndRepairedScandalByCanon1344i2
    (r : PenaltyMitigationReviewByCanon1344i2) : Prop :=
  r.reformationReviewedOffenderIdentity = r.offenderIdentity ∧
    r.repairReviewedOffenseIdentity = r.offenseIdentity ∧
    r.offenderReformed ∧ r.scandalRepairedBySameOffender

def CivilPunishmentGroundByCanon1344i2 (r : PenaltyMitigationReviewByCanon1344i2) : Prop :=
  r.civilPunishmentReviewedOffenderIdentity = r.offenderIdentity ∧
    r.civilPunishmentReviewedOffenseIdentity = r.offenseIdentity ∧
    r.punishmentByCivilAuthority ∧
    (r.civilPunishmentStatus = .sufficientlyPunished ∨
      r.civilPunishmentStatus = .sufficientPunishmentForeseen)

def HarmRepairRequirementByCanon1344i2 (r : PenaltyMitigationReviewByCanon1344i2) : Prop :=
  r.harmRepairStatus = .noHarmInflicted ∨ r.harmRepairStatus = .inflictedHarmRepairedByOffender

/-- Ordinal boundaries of the legally reviewed period: the first excluded
position is supplied after applying the relevant canonical time rules. -/
structure JudgeSetRelapsePeriodByCanon1344i3 where
  settingJudgeIdentity : Nat
  suspensionIdentity : Nat
  firstIncludedPosition : Nat
  firstExcludedPosition : Nat
  periodDeterminedByJudge : Prop

inductive PriorPenalActionPrescriptionStatusByCanon1344i3 where
  | notPrescribedAtRelevantTime | prescribedAtRelevantTime | notReviewed
  deriving DecidableEq, Repr

structure PenalRelapseReviewByCanon1344i3 where
  offenderIdentity : Nat
  newDelictIdentity : Nat
  newDelictCommittedAndEstablished : Prop
  newDelictPosition : Nat
  reviewedPriorPenalActionIdentity : Nat
  prescriptionReviewPosition : Nat
  qualifiedRelevantPrescriptionPosition : Nat
  prescriptionPositionQualifiedForThisRule : Prop
  priorPenalActionPrescriptionStatus : PriorPenalActionPrescriptionStatusByCanon1344i3

structure ExpiatorySuspensionReviewByCanon1344i3 where
  offenderIdentity : Nat
  priorDelictIdentity : Nat
  priorPenalActionIdentity : Nat
  suspensionIdentity : Nat
  judgeIdentity : Nat
  penaltyObligationToBeSuspendedIsExpiatory : Prop
  priorDelictIsFirst : Prop
  priorLifeLaudablyLed : Prop
  firstDelictEstablished : Prop
  proposedJudgeSetPeriod : Option JudgeSetRelapsePeriodByCanon1344i3
  suspensionActuallyEstablished : Prop
  relapseReview : Option PenalRelapseReviewByCanon1344i3

def JudgeSetPeriodReviewMatchesByCanon1344i3
    (c : ExpiatorySuspensionReviewByCanon1344i3) (period : JudgeSetRelapsePeriodByCanon1344i3) : Prop :=
  c.proposedJudgeSetPeriod = some period ∧ period.settingJudgeIdentity = c.judgeIdentity ∧
    period.suspensionIdentity = c.suspensionIdentity ∧
    period.firstIncludedPosition < period.firstExcludedPosition ∧ period.periodDeterminedByJudge

def ExpiatorySuspensionGroundByCanon1344i3 (c : ExpiatorySuspensionReviewByCanon1344i3) : Prop :=
  c.penaltyObligationToBeSuspendedIsExpiatory ∧ c.priorDelictIsFirst ∧ c.priorLifeLaudablyLed ∧
    c.firstDelictEstablished ∧ ∃ period, JudgeSetPeriodReviewMatchesByCanon1344i3 c period

def RelapseWithinSameJudgeSetPeriodByCanon1344i3
    (c : ExpiatorySuspensionReviewByCanon1344i3) (relapse : PenalRelapseReviewByCanon1344i3) : Prop :=
  c.relapseReview = some relapse ∧ relapse.offenderIdentity = c.offenderIdentity ∧
    relapse.newDelictIdentity ≠ c.priorDelictIdentity ∧ relapse.newDelictCommittedAndEstablished ∧
    ∃ period, JudgeSetPeriodReviewMatchesByCanon1344i3 c period ∧
      period.firstIncludedPosition ≤ relapse.newDelictPosition ∧
      relapse.newDelictPosition < period.firstExcludedPosition

def PriorPenalActionNotPrescribedByCanon1344i3
    (c : ExpiatorySuspensionReviewByCanon1344i3) (relapse : PenalRelapseReviewByCanon1344i3) : Prop :=
  relapse.reviewedPriorPenalActionIdentity = c.priorPenalActionIdentity ∧
    relapse.prescriptionReviewPosition = relapse.qualifiedRelevantPrescriptionPosition ∧
    relapse.prescriptionPositionQualifiedForThisRule ∧
    relapse.priorPenalActionPrescriptionStatus = .notPrescribedAtRelevantTime

structure JudicialDiscretionByCanon1344 where
  context : JudicialDiscretionContextByCanon1344
  defermentReview : PenaltyDefermentReviewByCanon1344i1
  urgentScandalRepairStatus : UrgentScandalRepairStatusByCanon1344
  mitigationReview : PenaltyMitigationReviewByCanon1344i2
  suspensionReview : ExpiatorySuspensionReviewByCanon1344i3

def MayDeferPenaltyByCanon1344i1 (c : JudicialDiscretionByCanon1344) : Prop :=
  DefermentReviewedGroundByCanon1344i1 c.defermentReview ∧
    c.urgentScandalRepairStatus = .noUrgentNeed

def MayAbstainOrMitigateByCanon1344i2 (c : JudicialDiscretionByCanon1344) : Prop :=
  (OffenderReformedAndRepairedScandalByCanon1344i2 c.mitigationReview ∧
      HarmRepairRequirementByCanon1344i2 c.mitigationReview) ∨
    CivilPunishmentGroundByCanon1344i2 c.mitigationReview

/-- Conditional application screen if the secondary User Guide §61's
broader reparation qualification is independently judged applicable to the
civil-punishment option. This is distinct from the promulgated disjunction. -/
def RevisedMitigationUnderAdditionalReparationReadingByCanon1344i2
    (c : JudicialDiscretionByCanon1344) : Prop :=
  MayAbstainOrMitigateByCanon1344i2 c ∧
  c.mitigationReview.repairReviewedOffenseIdentity = c.mitigationReview.offenseIdentity ∧
  c.mitigationReview.scandalRepairedBySameOffender ∧
  HarmRepairRequirementByCanon1344i2 c.mitigationReview

theorem canon1344i2_additional_reparation_reading_preserves_source_ground
    (c : JudicialDiscretionByCanon1344)
    (h : RevisedMitigationUnderAdditionalReparationReadingByCanon1344i2 c) :
    MayAbstainOrMitigateByCanon1344i2 c := h.1

def MaySuspendExpiatoryPenaltyByCanon1344i3 (c : JudicialDiscretionByCanon1344) : Prop :=
  ExpiatorySuspensionGroundByCanon1344i3 c.suspensionReview ∧ c.urgentScandalRepairStatus = .noUrgentNeed

def RelapseRequiresPenaltyForBothOffensesByCanon1344i3 (c : JudicialDiscretionByCanon1344) : Prop :=
  c.suspensionReview.suspensionActuallyEstablished ∧
    ReviewedJudicialDiscretionByCanon1344 c.context .suspendExpiatory ∧
    MaySuspendExpiatoryPenaltyByCanon1344i3 c ∧ ∃ relapse, RelapseWithinSameJudgeSetPeriodByCanon1344i3 c.suspensionReview relapse ∧
      PriorPenalActionNotPrescribedByCanon1344i3 c.suspensionReview relapse

theorem canon1344i1_urgent_scandal_repair_need_blocks_deferment
    (c : JudicialDiscretionByCanon1344)
    (_greaterEvils : DefermentReviewedGroundByCanon1344i1 c.defermentReview)
    (urgentRepair : c.urgentScandalRepairStatus = .urgent) :
    Not (MayDeferPenaltyByCanon1344i1 c) := by
  intro defer
  exact UrgentScandalRepairStatusByCanon1344.noConfusion (urgentRepair.symm.trans defer.2)

theorem canon1344i2_civil_punishment_is_a_separate_ground_for_mitigation
    (c : JudicialDiscretionByCanon1344)
    (civilPenalty : CivilPunishmentGroundByCanon1344i2 c.mitigationReview) :
    MayAbstainOrMitigateByCanon1344i2 c := Or.inr civilPenalty

theorem canon1344i2_without_reform_reparation_or_civil_punishment_no_mitigation_route
    (c : JudicialDiscretionByCanon1344)
    (notReformed : ¬ OffenderReformedAndRepairedScandalByCanon1344i2 c.mitigationReview)
    (notCivillyPunished : ¬ CivilPunishmentGroundByCanon1344i2 c.mitigationReview) :
    ¬ MayAbstainOrMitigateByCanon1344i2 c :=
  fun mitigation => mitigation.elim (fun reform => notReformed reform.1) notCivillyPunished

theorem canon1344i3_laudable_first_offense_without_urgent_scandal_allows_suspension
    (c : JudicialDiscretionByCanon1344)
    (ground : ExpiatorySuspensionGroundByCanon1344i3 c.suspensionReview)
    (noUrgentScandal : c.urgentScandalRepairStatus = .noUrgentNeed) :
    MaySuspendExpiatoryPenaltyByCanon1344i3 c := ⟨ground, noUrgentScandal⟩

theorem canon1344i3_prescribed_prior_action_excludes_cumulative_retroactive_penalty
    (c : JudicialDiscretionByCanon1344)
    (relapse : PenalRelapseReviewByCanon1344i3)
    (selected : c.suspensionReview.relapseReview = some relapse)
    (prescribed : relapse.priorPenalActionPrescriptionStatus = .prescribedAtRelevantTime) :
    ¬ RelapseRequiresPenaltyForBothOffensesByCanon1344i3 c := by
  rintro ⟨_, _, _, actualRelapse, within, prior⟩
  have same : actualRelapse = relapse := Option.some.inj (within.1.symm.trans selected)
  subst actualRelapse
  exact PriorPenalActionPrescriptionStatusByCanon1344i3.noConfusion
    (prescribed.symm.trans prior.2.2.2)

theorem canon1344i3_relapse_under_actual_suspension_and_unprescribed_prior_action
    (c : JudicialDiscretionByCanon1344)
    (actual : c.suspensionReview.suspensionActuallyEstablished)
    (judge : ReviewedJudicialDiscretionByCanon1344 c.context .suspendExpiatory)
    (eligible : MaySuspendExpiatoryPenaltyByCanon1344i3 c)
    (relapse : PenalRelapseReviewByCanon1344i3)
    (within : RelapseWithinSameJudgeSetPeriodByCanon1344i3 c.suspensionReview relapse)
    (notPrescribed : PriorPenalActionNotPrescribedByCanon1344i3 c.suspensionReview relapse) :
    RelapseRequiresPenaltyForBothOffensesByCanon1344i3 c :=
  ⟨actual, judge, eligible, relapse, within, notPrescribed⟩

/-! Original c.1344 n.1 does not contain the revised urgent-scandal
exception. Original n.2 requires repaired scandal, whereas the revised text
also mentions any inflicted harm. The two versions therefore have separate
route predicates over shared factual fields. -/
structure OriginalCanon1344Case where
  facts : JudicialDiscretionByCanon1344

def OriginalDeferPenaltyByCanon1344i1
    (c : OriginalCanon1344Case) : Prop :=
  DefermentReviewedGroundByCanon1344i1 c.facts.defermentReview

def OriginalAbstainMitigateOrPenanceByCanon1344i2
    (c : OriginalCanon1344Case) : Prop :=
  OffenderReformedAndRepairedScandalByCanon1344i2 c.facts.mitigationReview ∨
    CivilPunishmentGroundByCanon1344i2 c.facts.mitigationReview

def OriginalSuspendExpiatoryPenaltyByCanon1344i3
    (c : OriginalCanon1344Case) : Prop :=
  MaySuspendExpiatoryPenaltyByCanon1344i3 c.facts

def OriginalOptionGroundByCanon1344
    (c : OriginalCanon1344Case) : Canon1344JudicialOption → Prop
  | .defer => OriginalDeferPenaltyByCanon1344i1 c
  | .abstain | .mitigate | .applyPenance => OriginalAbstainMitigateOrPenanceByCanon1344i2 c
  | .suspendExpiatory => OriginalSuspendExpiatoryPenaltyByCanon1344i3 c

def OriginalOptionAvailableByCanon1344
    (c : OriginalCanon1344Case) (option : Canon1344JudicialOption) : Prop :=
  ReviewedJudicialDiscretionByCanon1344 c.facts.context option ∧
    OriginalOptionGroundByCanon1344 c option

def RevisedOptionGroundByCanon1344
    (c : JudicialDiscretionByCanon1344) : Canon1344JudicialOption → Prop
  | .defer => MayDeferPenaltyByCanon1344i1 c
  | .abstain | .mitigate | .applyPenance => MayAbstainOrMitigateByCanon1344i2 c
  | .suspendExpiatory => MaySuspendExpiatoryPenaltyByCanon1344i3 c

def RevisedOptionAvailableByCanon1344
    (c : JudicialDiscretionByCanon1344) (option : Canon1344JudicialOption) : Prop :=
  ReviewedJudicialDiscretionByCanon1344 c.context option ∧
    RevisedOptionGroundByCanon1344 c option

theorem canon1344main_1983_mandatory_words_do_not_remove_listed_judicial_options
    (c : OriginalCanon1344Case) (option : Canon1344JudicialOption)
    (_mandatoryWords : c.facts.context.lawUsesMandatoryWords = true)
    (judge : ReviewedJudicialDiscretionByCanon1344 c.facts.context option)
    (ground : OriginalOptionGroundByCanon1344 c option) :
    OriginalOptionAvailableByCanon1344 c option := ⟨judge, ground⟩

theorem canon1344main_1983_no_reviewed_judicial_discretion_no_option_screen
    (c : OriginalCanon1344Case) (option : Canon1344JudicialOption)
    (missing : ¬ ReviewedJudicialDiscretionByCanon1344 c.facts.context option) :
    ¬ OriginalOptionAvailableByCanon1344 c option :=
  fun available => missing available.1

theorem canon1344main_2021_mandatory_words_do_not_remove_listed_judicial_options
    (c : JudicialDiscretionByCanon1344) (option : Canon1344JudicialOption)
    (_mandatoryWords : c.context.lawUsesMandatoryWords = true)
    (judge : ReviewedJudicialDiscretionByCanon1344 c.context option)
    (ground : RevisedOptionGroundByCanon1344 c option) :
    RevisedOptionAvailableByCanon1344 c option := ⟨judge, ground⟩

theorem canon1344main_2021_no_reviewed_judicial_discretion_no_option_screen
    (c : JudicialDiscretionByCanon1344) (option : Canon1344JudicialOption)
    (missing : ¬ ReviewedJudicialDiscretionByCanon1344 c.context option) :
    ¬ RevisedOptionAvailableByCanon1344 c option :=
  fun available => missing available.1

theorem canon1344i1_2021_reviewed_later_opportunity_and_no_urgent_scandal
    (c : JudicialDiscretionByCanon1344)
    (judge : ReviewedJudicialDiscretionByCanon1344 c.context .defer)
    (ground : DefermentReviewedGroundByCanon1344i1 c.defermentReview)
    (noUrgent : c.urgentScandalRepairStatus = .noUrgentNeed) :
    RevisedOptionAvailableByCanon1344 c .defer :=
  ⟨judge, ground, noUrgent⟩

theorem canon1344i1_2021_no_reviewed_absence_of_urgent_need_no_deferment
    (c : JudicialDiscretionByCanon1344)
    (notCleared : c.urgentScandalRepairStatus ≠ .noUrgentNeed) :
    ¬ MayDeferPenaltyByCanon1344i1 c :=
  fun ground => notCleared ground.2

theorem canon1344i1_2021_same_or_earlier_time_no_deferment
    (c : JudicialDiscretionByCanon1344)
    (notLater : c.defermentReview.proposedLaterOpportunityPosition ≤
      c.defermentReview.immediateImpositionPosition) :
    ¬ MayDeferPenaltyByCanon1344i1 c :=
  fun ground => Nat.not_lt_of_ge notLater ground.1.1

theorem canon1344i1_1983_foreseen_greater_evils_allow_deferment
    (c : OriginalCanon1344Case)
    (greaterEvils : DefermentReviewedGroundByCanon1344i1 c.facts.defermentReview) :
    OriginalDeferPenaltyByCanon1344i1 c := greaterEvils

theorem canon1344i1_1983_reviewed_later_opportunity_authorizes_deferment
    (c : OriginalCanon1344Case)
    (judge : ReviewedJudicialDiscretionByCanon1344 c.facts.context .defer)
    (ground : DefermentReviewedGroundByCanon1344i1 c.facts.defermentReview) :
    OriginalOptionAvailableByCanon1344 c .defer := ⟨judge, ground⟩

theorem canon1344i1_1983_same_or_earlier_time_no_deferment
    (c : OriginalCanon1344Case)
    (notLater : c.facts.defermentReview.proposedLaterOpportunityPosition ≤
      c.facts.defermentReview.immediateImpositionPosition) :
    ¬ OriginalDeferPenaltyByCanon1344i1 c :=
  fun ground => Nat.not_lt_of_ge notLater ground.1

theorem canon1344i2_1983_reform_and_scandal_repair_or_civil_penalty_allow_mitigation
    (c : OriginalCanon1344Case)
    (ground : OriginalAbstainMitigateOrPenanceByCanon1344i2 c) :
    OriginalAbstainMitigateOrPenanceByCanon1344i2 c := ground

theorem canon1344i2_1983_mitigation_ground_opens_three_reviewed_options
    (c : OriginalCanon1344Case)
    (option : Canon1344JudicialOption)
    (included : option = .abstain ∨ option = .mitigate ∨ option = .applyPenance)
    (judge : ReviewedJudicialDiscretionByCanon1344 c.facts.context option)
    (ground : OriginalAbstainMitigateOrPenanceByCanon1344i2 c) :
    OriginalOptionAvailableByCanon1344 c option := by
  refine ⟨judge, ?_⟩
  rcases included with abstain | mitigate | penance
  · simpa [abstain, OriginalOptionGroundByCanon1344] using ground
  · simpa [mitigate, OriginalOptionGroundByCanon1344] using ground
  · simpa [penance, OriginalOptionGroundByCanon1344] using ground

theorem canon1344i2_1983_no_reform_repair_and_no_civil_ground
    (c : OriginalCanon1344Case)
    (notReformedAndRepaired : ¬ OffenderReformedAndRepairedScandalByCanon1344i2 c.facts.mitigationReview)
    (notCivilGround : ¬ CivilPunishmentGroundByCanon1344i2 c.facts.mitigationReview) :
    ¬ OriginalAbstainMitigateOrPenanceByCanon1344i2 c :=
  fun ground => ground.elim notReformedAndRepaired notCivilGround

theorem canon1344i2_2021_reviewed_ground_opens_three_options
    (c : JudicialDiscretionByCanon1344)
    (option : Canon1344JudicialOption)
    (included : option = .abstain ∨ option = .mitigate ∨ option = .applyPenance)
    (judge : ReviewedJudicialDiscretionByCanon1344 c.context option)
    (ground : MayAbstainOrMitigateByCanon1344i2 c) :
    RevisedOptionAvailableByCanon1344 c option := by
  refine ⟨judge, ?_⟩
  rcases included with abstain | mitigate | penance
  · simpa [abstain, RevisedOptionGroundByCanon1344] using ground
  · simpa [mitigate, RevisedOptionGroundByCanon1344] using ground
  · simpa [penance, RevisedOptionGroundByCanon1344] using ground

theorem canon1344i2_2021_unrepaired_inflicted_harm_no_first_ground
    (c : JudicialDiscretionByCanon1344)
    (notRepaired : ¬ HarmRepairRequirementByCanon1344i2 c.mitigationReview)
    (noCivil : ¬ CivilPunishmentGroundByCanon1344i2 c.mitigationReview) :
    ¬ MayAbstainOrMitigateByCanon1344i2 c :=
  fun ground => ground.elim (fun reform => notRepaired reform.2) noCivil

theorem canon1344i3_1983_first_offense_suspension_preserves_relapse_condition
    (c : OriginalCanon1344Case)
    (judge : ReviewedJudicialDiscretionByCanon1344 c.facts.context .suspendExpiatory)
    (ground : ExpiatorySuspensionGroundByCanon1344i3 c.facts.suspensionReview)
    (noUrgentScandal : c.facts.urgentScandalRepairStatus = .noUrgentNeed) :
    OriginalOptionAvailableByCanon1344 c .suspendExpiatory :=
  ⟨judge, ground, noUrgentScandal⟩

theorem canon1344i3_2021_first_offense_suspension_with_reviewed_period
    (c : JudicialDiscretionByCanon1344)
    (judge : ReviewedJudicialDiscretionByCanon1344 c.context .suspendExpiatory)
    (ground : ExpiatorySuspensionGroundByCanon1344i3 c.suspensionReview)
    (noUrgentScandal : c.urgentScandalRepairStatus = .noUrgentNeed) :
    RevisedOptionAvailableByCanon1344 c .suspendExpiatory :=
  ⟨judge, ground, noUrgentScandal⟩

theorem canon1344i3_no_actual_suspension_no_cumulative_relapse_duty
    (c : JudicialDiscretionByCanon1344)
    (notSuspended : ¬ c.suspensionReview.suspensionActuallyEstablished) :
    ¬ RelapseRequiresPenaltyForBothOffensesByCanon1344i3 c :=
  fun duty => notSuspended duty.1

/-! C.1364 models the three named offenses and the c.194 §1, n.2 relation as
an explicit unresolved cross-canon input. It does not decide whether a person
has committed apostasy, heresy, or schism. -/
inductive FaithOffenseKindByCanon1364 where
  | apostasy
  | heresy
  | schism
  deriving DecidableEq, Repr

inductive FaithOffenseSourceTrackByCanon1364 where
  | original1983 | revised2021
  deriving DecidableEq, Repr

structure FaithOffenseCaseByCanon1364 where
  offender : PhysicalPersonId
  delict : EventId
  kind : FaithOffenseKindByCanon1364
  actualExternalOffenseUnderCanon751 : PhysicalPersonId → EventId → FaithOffenseKindByCanon1364 → Prop
  gravelyImputableOffense : PhysicalPersonId → EventId → Prop
  reviewedGeneralAutomaticPenaltyConditions : FaithOffenseSourceTrackByCanon1364 → PhysicalPersonId → EventId → Prop
  reviewedCanon194p1n2OfficeRemoval : PhysicalPersonId → EventId → OfficeId → Prop

def EstablishedFaithOffenseByCanon1364p1 (c : FaithOffenseCaseByCanon1364) : Prop :=
  c.actualExternalOffenseUnderCanon751 c.offender c.delict c.kind ∧ c.gravelyImputableOffense c.offender c.delict

def AutomaticExcommunicationScopeByCanon1364p1 (c : FaithOffenseCaseByCanon1364)
    (track : FaithOffenseSourceTrackByCanon1364) : Prop :=
  EstablishedFaithOffenseByCanon1364p1 c ∧ c.reviewedGeneralAutomaticPenaltyConditions track c.offender c.delict

/-- The separate c.194 office-removal effect, when qualified for this
offender and actual offense, is preserved. An office is not required
for incurrence of the c.1364 excommunication. -/
def ConcurrentOfficeRemovalPreservedByCanon1364p1 (c : FaithOffenseCaseByCanon1364)
    (office : OfficeId) : Prop :=
  c.reviewedCanon194p1n2OfficeRemoval c.offender c.delict office

inductive AdditionalFaithPenaltyKindByCanon1364p2 where
  | otherPenalty | dismissalFromClericalState
  deriving DecidableEq, Repr

structure AdditionalFaithPenaltyReviewByCanon1364p2 where
  proposedPenalty : EventId
  kind : AdditionalFaithPenaltyKindByCanon1364p2
  prolongedContumacyRequiresAddition : PhysicalPersonId → EventId → EventId → Prop
  gravityOfScandalRequiresAddition : PhysicalPersonId → EventId → EventId → Prop
  offenderIsCleric : PhysicalPersonId → Prop
  reviewedActualCandidateAvailable : FaithOffenseSourceTrackByCanon1364 → PhysicalPersonId → EventId → EventId →
    AdditionalFaithPenaltyKindByCanon1364p2 → Prop

def AdditionalFaithPenaltyScopeByCanon1364p2 (c : FaithOffenseCaseByCanon1364)
    (review : AdditionalFaithPenaltyReviewByCanon1364p2) (track : FaithOffenseSourceTrackByCanon1364) : Prop :=
  EstablishedFaithOffenseByCanon1364p1 c ∧
  (review.prolongedContumacyRequiresAddition c.offender c.delict review.proposedPenalty ∨
    review.gravityOfScandalRequiresAddition c.offender c.delict review.proposedPenalty) ∧
  (review.kind = .otherPenalty ∨ review.offenderIsCleric c.offender) ∧
  review.reviewedActualCandidateAvailable track c.offender c.delict review.proposedPenalty review.kind

structure FaithOffenseAssessmentByCanon1364 where
  base : FaithOffenseCaseByCanon1364
  additionalReview : AdditionalFaithPenaltyReviewByCanon1364p2

def ExcommunicationIncurredByCanon1364p1 (c : FaithOffenseAssessmentByCanon1364) : Prop :=
  AutomaticExcommunicationScopeByCanon1364p1 c.base .revised2021

def AdditionalPenaltyPermittedByCanon1364p2 (c : FaithOffenseAssessmentByCanon1364) : Prop :=
  AdditionalFaithPenaltyScopeByCanon1364p2 c.base c.additionalReview .revised2021

theorem canon1364p1_named_faith_offense_with_imputability_and_automatic_conditions_incurs_censure
    (c : FaithOffenseAssessmentByCanon1364)
    (offense : EstablishedFaithOffenseByCanon1364p1 c.base)
    (reviewed : c.base.reviewedGeneralAutomaticPenaltyConditions .revised2021 c.base.offender c.base.delict) :
    ExcommunicationIncurredByCanon1364p1 c := ⟨offense, reviewed⟩

theorem canon1364p1_unestablished_offense_does_not_trigger_automatic_excommunication
    (c : FaithOffenseAssessmentByCanon1364)
    (notEstablished : ¬ c.base.actualExternalOffenseUnderCanon751 c.base.offender c.base.delict c.base.kind) :
    ¬ ExcommunicationIncurredByCanon1364p1 c :=
  fun incurred => notEstablished incurred.1.1

theorem canon1364p2_no_prolonged_contumacy_or_grave_scandal_no_additional_penalty_route
    (c : FaithOffenseAssessmentByCanon1364)
    (noContumacy : ¬ c.additionalReview.prolongedContumacyRequiresAddition c.base.offender c.base.delict c.additionalReview.proposedPenalty)
    (noGraveScandal : ¬ c.additionalReview.gravityOfScandalRequiresAddition c.base.offender c.base.delict c.additionalReview.proposedPenalty) :
    ¬ AdditionalPenaltyPermittedByCanon1364p2 c :=
  fun additional => additional.2.1.elim noContumacy noGraveScandal

theorem canon1364p2_2021_qualified_defiant_or_scandalous_faith_offense_permits_addition
    (c : FaithOffenseAssessmentByCanon1364)
    (offense : EstablishedFaithOffenseByCanon1364p1 c.base)
    (requires : c.additionalReview.prolongedContumacyRequiresAddition c.base.offender c.base.delict c.additionalReview.proposedPenalty ∨
      c.additionalReview.gravityOfScandalRequiresAddition c.base.offender c.base.delict c.additionalReview.proposedPenalty)
    (target : c.additionalReview.kind = .otherPenalty ∨ c.additionalReview.offenderIsCleric c.base.offender)
    (candidate : c.additionalReview.reviewedActualCandidateAvailable .revised2021 c.base.offender c.base.delict
      c.additionalReview.proposedPenalty c.additionalReview.kind) :
    AdditionalPenaltyPermittedByCanon1364p2 c := ⟨offense, requires, target, candidate⟩

/-! C.1370 has distinct consequences according to the protected person and
the actor's clerical status. The c.194 interaction for the Roman Pontiff
case remains an explicit reviewed input. -/
inductive Canon1370Effect where
  | reservedLataeExcommunication
  | lataeInterdict
  | lataeSuspension
  | furtherPenaltyMayBeAdded
  | justPenalty
  deriving DecidableEq, Repr

inductive ViolenceSourceTrackByCanon1370 where
  | original1983 | revised2021
  deriving DecidableEq, Repr

inductive AdditionalViolencePenaltyKindByCanon1370p1 where
  | otherPenalty | dismissalFromClericalState
  deriving DecidableEq, Repr

structure ScopedViolenceCaseByCanon1370 where
  offender : PhysicalPersonId
  victim : PhysicalPersonId
  delict : EventId
  actualPhysicalForceAgainstVictim : PhysicalPersonId → EventId → PhysicalPersonId → Prop
  actualVictimIsRomanPontiff : PhysicalPersonId → Prop
  actualVictimPossessesEpiscopalCharacter : PhysicalPersonId → Prop
  actualOffenderIsCleric : PhysicalPersonId → Prop
  reviewedGeneralPenaltyConditions : ViolenceSourceTrackByCanon1370 → PhysicalPersonId → EventId → PhysicalPersonId → Prop
  reviewedAutomaticPenaltyConditions : ViolenceSourceTrackByCanon1370 → Canon1370Effect → PhysicalPersonId → EventId → PhysicalPersonId → Prop

structure AdditionalPontiffViolencePenaltyByCanon1370p1 where
  proposedPenalty : EventId
  kind : AdditionalViolencePenaltyKindByCanon1370p1
  reviewedSuitableAccordingToDelictGravity : ViolenceSourceTrackByCanon1370 → PhysicalPersonId → EventId → PhysicalPersonId →
    EventId → AdditionalViolencePenaltyKindByCanon1370p1 → Prop

def PontiffViolenceOffenseByCanon1370p1 (c : ScopedViolenceCaseByCanon1370)
    (track : ViolenceSourceTrackByCanon1370) : Prop :=
  c.actualVictimIsRomanPontiff c.victim ∧ c.actualPhysicalForceAgainstVictim c.offender c.delict c.victim ∧
  c.reviewedGeneralPenaltyConditions track c.offender c.delict c.victim

def PontiffViolenceReservedExcommunicationByCanon1370p1 (c : ScopedViolenceCaseByCanon1370)
    (track : ViolenceSourceTrackByCanon1370) : Prop :=
  PontiffViolenceOffenseByCanon1370p1 c track ∧
  c.reviewedAutomaticPenaltyConditions track .reservedLataeExcommunication c.offender c.delict c.victim

def PontiffViolenceAdditionalPenaltyPermittedByCanon1370p1 (c : ScopedViolenceCaseByCanon1370)
    (review : AdditionalPontiffViolencePenaltyByCanon1370p1) (track : ViolenceSourceTrackByCanon1370) : Prop :=
  PontiffViolenceOffenseByCanon1370p1 c track ∧ c.actualOffenderIsCleric c.offender ∧
  review.reviewedSuitableAccordingToDelictGravity track c.offender c.delict c.victim review.proposedPenalty review.kind

def EpiscopalCharacterViolenceOffenseByCanon1370p2 (c : ScopedViolenceCaseByCanon1370)
    (track : ViolenceSourceTrackByCanon1370) : Prop :=
  c.actualVictimPossessesEpiscopalCharacter c.victim ∧ c.actualPhysicalForceAgainstVictim c.offender c.delict c.victim ∧
  c.reviewedGeneralPenaltyConditions track c.offender c.delict c.victim

def EpiscopalCharacterViolenceInterdictByCanon1370p2 (c : ScopedViolenceCaseByCanon1370)
    (track : ViolenceSourceTrackByCanon1370) : Prop :=
  EpiscopalCharacterViolenceOffenseByCanon1370p2 c track ∧
  c.reviewedAutomaticPenaltyConditions track .lataeInterdict c.offender c.delict c.victim

def EpiscopalCharacterViolenceSuspensionByCanon1370p2 (c : ScopedViolenceCaseByCanon1370)
    (track : ViolenceSourceTrackByCanon1370) : Prop :=
  EpiscopalCharacterViolenceOffenseByCanon1370p2 c track ∧ c.actualOffenderIsCleric c.offender ∧
  c.reviewedAutomaticPenaltyConditions track .lataeSuspension c.offender c.delict c.victim

inductive EcclesialContemptTargetByCanon1370p3 where
  | faith | church | ecclesiasticalPower | ecclesiasticalMinistry
  deriving DecidableEq, Repr

structure ContemptViolenceReviewByCanon1370p3 where
  actualVictimIsCleric : PhysicalPersonId → Prop
  actualVictimIsReligious : PhysicalPersonId → Prop
  actualVictimIsOtherChristianFaithful : PhysicalPersonId → Prop
  actualViolenceOutOfContempt : PhysicalPersonId → EventId → PhysicalPersonId → EcclesialContemptTargetByCanon1370p3 → Prop
  actualJustPenaltyImposedForOffense : PhysicalPersonId → EventId → EventId → Prop

def ContemptViolenceTargetAvailableByCanon1370p3
    (c : ScopedViolenceCaseByCanon1370) (review : ContemptViolenceReviewByCanon1370p3)
    (track : ViolenceSourceTrackByCanon1370) : Prop :=
  review.actualVictimIsCleric c.victim ∨ review.actualVictimIsReligious c.victim ∨
  (track = .revised2021 ∧ review.actualVictimIsOtherChristianFaithful c.victim)

def ContemptViolenceJustPenaltyByCanon1370p3 (c : ScopedViolenceCaseByCanon1370)
    (review : ContemptViolenceReviewByCanon1370p3) (track : ViolenceSourceTrackByCanon1370) : Prop :=
  ContemptViolenceTargetAvailableByCanon1370p3 c review track ∧
  c.actualPhysicalForceAgainstVictim c.offender c.delict c.victim ∧
  (∃ target, review.actualViolenceOutOfContempt c.offender c.delict c.victim target) ∧
  c.reviewedGeneralPenaltyConditions track c.offender c.delict c.victim

def ContemptViolencePenaltyDutyFulfilledByCanon1370p3 (c : ScopedViolenceCaseByCanon1370)
    (review : ContemptViolenceReviewByCanon1370p3) (track : ViolenceSourceTrackByCanon1370) : Prop :=
  ContemptViolenceJustPenaltyByCanon1370p3 c review track ∧
  ∃ penalty, review.actualJustPenaltyImposedForOffense c.offender c.delict penalty

structure PhysicalViolenceAssessmentByCanon1370 where
  base : ScopedViolenceCaseByCanon1370
  additional : AdditionalPontiffViolencePenaltyByCanon1370p1
  contemptReview : ContemptViolenceReviewByCanon1370p3

def Canon1370Effects (c : PhysicalViolenceAssessmentByCanon1370) : Canon1370Effect → Prop
  | .reservedLataeExcommunication => PontiffViolenceReservedExcommunicationByCanon1370p1 c.base .revised2021
  | .furtherPenaltyMayBeAdded => PontiffViolenceAdditionalPenaltyPermittedByCanon1370p1 c.base c.additional .revised2021
  | .lataeInterdict => EpiscopalCharacterViolenceInterdictByCanon1370p2 c.base .revised2021
  | .lataeSuspension => EpiscopalCharacterViolenceSuspensionByCanon1370p2 c.base .revised2021
  | .justPenalty => ContemptViolenceJustPenaltyByCanon1370p3 c.base c.contemptReview .revised2021

theorem canon1370p1_force_against_actual_pontiff_with_automatic_conditions_yields_reserved_excommunication
    (c : PhysicalViolenceAssessmentByCanon1370)
    (offense : PontiffViolenceOffenseByCanon1370p1 c.base .revised2021)
    (automatic : c.base.reviewedAutomaticPenaltyConditions .revised2021 .reservedLataeExcommunication
      c.base.offender c.base.delict c.base.victim) :
    Canon1370Effects c .reservedLataeExcommunication := ⟨offense, automatic⟩

theorem canon1370p1_2021_cleric_additional_penalty_depends_on_delict_gravity
    (c : PhysicalViolenceAssessmentByCanon1370)
    (offense : PontiffViolenceOffenseByCanon1370p1 c.base .revised2021)
    (cleric : c.base.actualOffenderIsCleric c.base.offender)
    (suitable : c.additional.reviewedSuitableAccordingToDelictGravity .revised2021 c.base.offender c.base.delict c.base.victim
      c.additional.proposedPenalty c.additional.kind) :
    Canon1370Effects c .furtherPenaltyMayBeAdded := ⟨offense, cleric, suitable⟩

theorem canon1370p2_2021_episcopal_character_violence_with_automatic_conditions_triggers_interdict
    (c : PhysicalViolenceAssessmentByCanon1370)
    (offense : EpiscopalCharacterViolenceOffenseByCanon1370p2 c.base .revised2021)
    (automatic : c.base.reviewedAutomaticPenaltyConditions .revised2021 .lataeInterdict c.base.offender c.base.delict c.base.victim) :
    Canon1370Effects c .lataeInterdict := ⟨offense, automatic⟩

theorem canon1370p2_force_against_bishop_gives_interdict_and_clerical_suspension
    (c : PhysicalViolenceAssessmentByCanon1370)
    (offense : EpiscopalCharacterViolenceOffenseByCanon1370p2 c.base .revised2021)
    (cleric : c.base.actualOffenderIsCleric c.base.offender)
    (interdict : c.base.reviewedAutomaticPenaltyConditions .revised2021 .lataeInterdict c.base.offender c.base.delict c.base.victim)
    (suspension : c.base.reviewedAutomaticPenaltyConditions .revised2021 .lataeSuspension c.base.offender c.base.delict c.base.victim) :
    Canon1370Effects c .lataeInterdict ∧ Canon1370Effects c .lataeSuspension :=
  ⟨⟨offense, interdict⟩,⟨offense, cleric, suspension⟩⟩

theorem canon1370p3_force_without_ecclesial_contempt_motive_yields_no_rule_effect
    (c : PhysicalViolenceAssessmentByCanon1370)
    (noContempt : ¬ ∃ target, c.contemptReview.actualViolenceOutOfContempt c.base.offender c.base.delict c.base.victim target) :
    ¬ Canon1370Effects c .justPenalty :=
  fun effect => noContempt effect.2.2.1

theorem canon1370p3_2021_protected_victim_violence_from_ecclesial_contempt_requires_just_penalty
    (c : PhysicalViolenceAssessmentByCanon1370)
    (victim : ContemptViolenceTargetAvailableByCanon1370p3 c.base c.contemptReview .revised2021)
    (violence : c.base.actualPhysicalForceAgainstVictim c.base.offender c.base.delict c.base.victim)
    (contempt : ∃ target, c.contemptReview.actualViolenceOutOfContempt c.base.offender c.base.delict c.base.victim target)
    (reviewed : c.base.reviewedGeneralPenaltyConditions .revised2021 c.base.offender c.base.delict c.base.victim) :
    Canon1370Effects c .justPenalty := ⟨victim, violence, contempt, reviewed⟩

/-! C.1362 keeps the general, listed, and c.1398 §1 limitation periods
distinct. The time unit is years as specified by the source; day-level
calendar computation and reserved special norms remain external inputs. -/
structure PrescriptionTermByCanon1362 where
  unit : CanonLaw.Stage4.TimeComputation.Unit
  amount : Nat
  deriving DecidableEq, Repr

def generalThreeYearTermByCanon1362 : PrescriptionTermByCanon1362 := ⟨.year, 3⟩

structure CriminalActionPrescriptionCaseByCanon1362 where
  offender : PhysicalPersonId
  delict : EventId
  criminalAction : EventId
  actualCriminalActionForDelict : PhysicalPersonId → EventId → EventId → Prop

structure PrescriptionCompletionReviewByCanon1362 where
  start : Instant
  completion : Instant
  evaluatedAt : Instant
  reviewedTermCompletion : PhysicalPersonId → EventId → EventId → PrescriptionTermByCanon1362 →
    Instant → Instant → Prop

/-- The completion instant is the qualified calendar/legal endpoint for
this action, start and term; an arbitrary fixed-day approximation is not
substituted. At that completion instant the term is elapsed. -/
def PrescriptionTermElapsedByCanon1362 (c : CriminalActionPrescriptionCaseByCanon1362)
    (review : PrescriptionCompletionReviewByCanon1362) (term : PrescriptionTermByCanon1362) : Prop :=
  review.start.tick ≤ review.completion.tick ∧
  review.reviewedTermCompletion c.offender c.delict c.criminalAction term review.start review.completion ∧
  review.completion.tick ≤ review.evaluatedAt.tick

structure ParticularPrescriptionTermReviewByCanon1362p1i3 where
  reviewedNotPunishedByCommonLaw : PhysicalPersonId → EventId → Prop
  applicableParticularLawForDelict : VersionId → PhysicalPersonId → EventId → Prop
  termEstablishedByParticularLaw : VersionId → EventId → PrescriptionTermByCanon1362 → Prop
  reviewedTermDiffersFromGeneralThreeYears : VersionId → PrescriptionTermByCanon1362 → Prop

def QualifyingParticularPrescriptionTermByCanon1362p1i3 (c : CriminalActionPrescriptionCaseByCanon1362)
    (review : ParticularPrescriptionTermReviewByCanon1362p1i3) (term : PrescriptionTermByCanon1362) : Prop :=
  review.reviewedNotPunishedByCommonLaw c.offender c.delict ∧
  ∃ law, review.applicableParticularLawForDelict law c.offender c.delict ∧
    review.termEstablishedByParticularLaw law c.delict term ∧ review.reviewedTermDiffersFromGeneralThreeYears law term

inductive PrescriptionExceptionReviewStatusByCanon1362 where
  | applies | doesNotApply | unreviewed
  deriving DecidableEq, Repr

inductive RevisedPrescriptionExceptionByCanon1362p1 where
  | reservedToCongregationForDoctrineOfFaith | listedOffense | particularLawOtherTerm
  deriving DecidableEq, Repr

inductive RevisedListedOffenseByCanon1362p1i2 where
  | canon1376 | canon1377 | canon1378 | canon1393p1 | canon1394 | canon1395 | canon1397
  | canon1398p2 | canon1398p1
  deriving DecidableEq, Repr

def RevisedListedTermByCanon1362p1i2 : RevisedListedOffenseByCanon1362p1i2 → PrescriptionTermByCanon1362
  | .canon1398p1 => ⟨.year, 20⟩
  | .canon1376 | .canon1377 | .canon1378 | .canon1393p1 | .canon1394 | .canon1395
  | .canon1397 | .canon1398p2 => ⟨.year, 7⟩

inductive OffensePatternReviewByCanon1362p2 where
  | completedNoncontinuing | permanent | habitual | unreviewed
  deriving DecidableEq, Repr

structure PrescriptionStartDayReviewByCanon1362p2 where
  startDay : CalendarDate
  pattern : PhysicalPersonId → EventId → OffensePatternReviewByCanon1362p2
  actualCommissionDay : PhysicalPersonId → EventId → CalendarDate → Prop
  actualCessationDay : PhysicalPersonId → EventId → CalendarDate → Prop
  reviewedStartInstantCorrespondsToDay : PhysicalPersonId → EventId →
    CalendarDate → Instant → Prop

/-- The reviewed start day follows the actual offense pattern, recording
actual cessation rather than the start of continuing or habitual conduct.
No cessation date is inferred for an ongoing offense. -/
def StatutoryPrescriptionStartDayByCanon1362p2 (c : CriminalActionPrescriptionCaseByCanon1362)
    (review : PrescriptionStartDayReviewByCanon1362p2) : Prop :=
  (review.pattern c.offender c.delict = .completedNoncontinuing ∧
    review.actualCommissionDay c.offender c.delict review.startDay) ∨
  ((review.pattern c.offender c.delict = .permanent ∨ review.pattern c.offender c.delict = .habitual) ∧
    review.actualCessationDay c.offender c.delict review.startDay)

structure RevisedContraryStartRuleReviewByCanon1362p2 where
  reviewedNoOtherStartRule : PhysicalPersonId → EventId → EventId → Prop
  applicableLawForAction : VersionId → PhysicalPersonId → EventId → EventId → Prop
  lawEstablishesDifferentStartRule : VersionId → PhysicalPersonId → EventId → EventId → Prop
  actualStartDayUnderRule : VersionId → PhysicalPersonId → EventId → EventId → CalendarDate → Prop

def ApplicableOtherStartRuleByCanon1362p2 (c : CriminalActionPrescriptionCaseByCanon1362)
    (review : RevisedContraryStartRuleReviewByCanon1362p2) (law : VersionId) : Prop :=
  review.applicableLawForAction law c.offender c.delict c.criminalAction ∧
  review.lawEstablishesDifferentStartRule law c.offender c.delict c.criminalAction

def RevisedAlternativeStartDayEstablishedByCanon1362p2 (c : CriminalActionPrescriptionCaseByCanon1362)
    (review : RevisedContraryStartRuleReviewByCanon1362p2) (day : CalendarDate) : Prop :=
  (∃ law, ApplicableOtherStartRuleByCanon1362p2 c review law) ∧
  (∀ law, ApplicableOtherStartRuleByCanon1362p2 c review law →
     review.actualStartDayUnderRule law c.offender c.delict c.criminalAction day) ∧
  (∀ law otherDay, ApplicableOtherStartRuleByCanon1362p2 c review law →
    review.actualStartDayUnderRule law c.offender c.delict c.criminalAction otherDay → otherDay = day)

inductive SuspensionProcessReviewByCanon1362p3 where
  | continuingThroughEvaluation
  | ceasedAt (cessation : Instant)
  | unreviewed
  deriving DecidableEq, Repr

/-- Facts of the actual Book VII proceeding are separately reviewed;
the trigger identity, accused, action and libellus must correspond. -/
structure BookVIIActionPrescriptionGateByCanon1362p3 where
  base : CriminalActionPrescriptionCaseByCanon1362
  process : EventId
  trigger : EventId
  triggerTime : Instant
  prescriptionStart : Instant
  evaluatedAt : Instant
  citedAccordingToCanon1723 : PhysicalPersonId → EventId → EventId → EventId → Instant → Prop
  libellus : EventId
  libellusPresentationTime : Instant
  libellusActuallyPresentedUnderCanon1721p1 : PhysicalPersonId → EventId → EventId → EventId → Instant → Prop
  informedOfSameLibellusUnderCanon1507p3 : PhysicalPersonId → EventId → EventId → EventId → EventId → Instant → Prop
  extrajudicialPenaltyProcedureActuallyProceeds : PhysicalPersonId → EventId → EventId → EventId → Instant → Prop
  observingCanon1720p1ForSameProceeding : PhysicalPersonId → EventId → EventId → EventId → Instant → Prop
  actionStillSubsistsAtTrigger : PhysicalPersonId → EventId → EventId → Instant → Prop
  reviewedThreeYearSuspensionCompletion : EventId → EventId → Instant → Instant → Prop
  threeYearSuspensionCompletion : Instant
  reviewedProcessStatus : EventId → Instant → SuspensionProcessReviewByCanon1362p3

def BookVIITriggerForPrescriptionSuspensionByCanon1362p3 (c : BookVIIActionPrescriptionGateByCanon1362p3) : Prop :=
  c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction ∧
  c.actionStillSubsistsAtTrigger c.base.offender c.base.delict c.base.criminalAction c.triggerTime ∧
  (c.citedAccordingToCanon1723 c.base.offender c.base.criminalAction c.process c.trigger c.triggerTime ∨
   (c.libellusActuallyPresentedUnderCanon1721p1 c.base.offender c.base.criminalAction c.process
      c.libellus c.libellusPresentationTime ∧
    c.libellusPresentationTime.tick ≤ c.triggerTime.tick ∧
    c.informedOfSameLibellusUnderCanon1507p3 c.base.offender c.base.criminalAction c.process
      c.libellus c.trigger c.triggerTime) ∨
   (c.extrajudicialPenaltyProcedureActuallyProceeds c.base.offender c.base.criminalAction c.process c.trigger c.triggerTime ∧
    c.observingCanon1720p1ForSameProceeding c.base.offender c.base.criminalAction c.process c.trigger c.triggerTime))

/-- Exact effective end of the reviewed suspension episode, limited by
its three-year completion or earlier cessation of the same process.
Unknown process status is not evidence of ongoing proceedings. -/
def SuspensionEndEstablishedByCanon1362p3 (c : BookVIIActionPrescriptionGateByCanon1362p3)
    (finish : Instant) : Prop :=
  BookVIITriggerForPrescriptionSuspensionByCanon1362p3 c ∧
  c.prescriptionStart.tick ≤ c.triggerTime.tick ∧
  c.triggerTime.tick ≤ c.evaluatedAt.tick ∧
  c.triggerTime.tick < c.threeYearSuspensionCompletion.tick ∧
  c.reviewedThreeYearSuspensionCompletion c.base.criminalAction c.process c.triggerTime
    c.threeYearSuspensionCompletion ∧
  match c.reviewedProcessStatus c.process c.evaluatedAt with
  | .continuingThroughEvaluation => finish = c.threeYearSuspensionCompletion
  | .ceasedAt cessation =>
    c.triggerTime.tick ≤ cessation.tick ∧ cessation.tick ≤ c.evaluatedAt.tick ∧
    finish.tick = min cessation.tick c.threeYearSuspensionCompletion.tick
  | .unreviewed => False

def PrescriptionSuspendedByCanon1362p3 (c : BookVIIActionPrescriptionGateByCanon1362p3) : Prop :=
  ∃ finish, SuspensionEndEstablishedByCanon1362p3 c finish ∧ c.evaluatedAt.tick < finish.tick

def PrescriptionClockResumesByCanon1362p3 (c : BookVIIActionPrescriptionGateByCanon1362p3) : Prop :=
  ∃ finish, SuspensionEndEstablishedByCanon1362p3 c finish ∧ finish.tick ≤ c.evaluatedAt.tick

def AccumulatedPrescriptionTimeByCanon1362p3 (c : BookVIIActionPrescriptionGateByCanon1362p3)
    (finish : Instant) (counted : Nat) : Prop :=
  SuspensionEndEstablishedByCanon1362p3 c finish ∧
  counted = (c.triggerTime.tick - c.prescriptionStart.tick) + (c.evaluatedAt.tick - finish.tick)

theorem canon1362p3_no_book_vii_trigger_no_suspension
    (c : BookVIIActionPrescriptionGateByCanon1362p3)
    (noTrigger : ¬ BookVIITriggerForPrescriptionSuspensionByCanon1362p3 c) :
    ¬ PrescriptionSuspendedByCanon1362p3 c := by
  intro suspended
  rcases suspended with ⟨_, finish, _⟩
  exact noTrigger finish.1

theorem canon1362p3_suspension_expires_after_three_years
    (c : BookVIIActionPrescriptionGateByCanon1362p3)
    (endEstablished : SuspensionEndEstablishedByCanon1362p3 c c.threeYearSuspensionCompletion)
    (elapsed : c.threeYearSuspensionCompletion.tick ≤ c.evaluatedAt.tick) :
    PrescriptionClockResumesByCanon1362p3 c := ⟨c.threeYearSuspensionCompletion,endEstablished,elapsed⟩

theorem canon1362p3_process_cessation_resumes_prescription_clock
    (c : BookVIIActionPrescriptionGateByCanon1362p3) (cessation : Instant)
    (status : c.reviewedProcessStatus c.process c.evaluatedAt = .ceasedAt cessation)
    (endEstablished : SuspensionEndEstablishedByCanon1362p3 c cessation) :
    PrescriptionClockResumesByCanon1362p3 c := by
  have bounds := endEstablished.2.2.2.2.2
  rw [status] at bounds
  exact ⟨cessation,endEstablished,bounds.2.1⟩

theorem canon1362p3_prescription_resumption_preserves_previous_elapsed_time
    (c : BookVIIActionPrescriptionGateByCanon1362p3) (finish : Instant)
    (endEstablished : SuspensionEndEstablishedByCanon1362p3 c finish)
    (resumed : finish.tick ≤ c.evaluatedAt.tick) :
    AccumulatedPrescriptionTimeByCanon1362p3 c finish
      ((c.triggerTime.tick - c.prescriptionStart.tick) + (c.evaluatedAt.tick - finish.tick)) :=
  ⟨endEstablished,rfl⟩

/-- Review of operative suspension effects on the same period of the
identified action. If more than one candidate trigger exists, the
review of the complete legal clock effect is supplied; a caller cannot
silently ignore a known qualifying episode by choosing the no-suspension
route. The clock result below is conditional on that complete review. -/
structure RevisedPrescriptionClockReviewByCanon1362p3 where
  knownEpisode : BookVIIActionPrescriptionGateByCanon1362p3 → Prop
  reviewedNoApplicableSuspension : PhysicalPersonId → EventId → EventId → Instant → Instant → Prop
  reviewedOperativeAndCompleteEpisode : BookVIIActionPrescriptionGateByCanon1362p3 → Prop
  reviewedTermCompletionAgainstCountedTime : PhysicalPersonId → EventId → EventId →
    PrescriptionTermByCanon1362 → Instant → Instant → Nat → Instant → Prop

def KnownSameActionSuspensionByCanon1362p3 (base : CriminalActionPrescriptionCaseByCanon1362)
    (timeReview : PrescriptionCompletionReviewByCanon1362) (clockReview : RevisedPrescriptionClockReviewByCanon1362p3)
    (episode : BookVIIActionPrescriptionGateByCanon1362p3) : Prop :=
  clockReview.knownEpisode episode ∧
  episode.base.offender = base.offender ∧ episode.base.delict = base.delict ∧
  episode.base.criminalAction = base.criminalAction ∧
  episode.prescriptionStart = timeReview.start ∧ episode.evaluatedAt = timeReview.evaluatedAt ∧
  episode.triggerTime.tick ≤ timeReview.evaluatedAt.tick ∧
  BookVIITriggerForPrescriptionSuspensionByCanon1362p3 episode

def RevisedCountedRunningTimeByCanon1362p3 (base : CriminalActionPrescriptionCaseByCanon1362)
    (timeReview : PrescriptionCompletionReviewByCanon1362) (clockReview : RevisedPrescriptionClockReviewByCanon1362p3)
    (counted : Nat) : Prop :=
  (clockReview.reviewedNoApplicableSuspension base.offender base.delict base.criminalAction timeReview.start timeReview.evaluatedAt ∧
   (¬ ∃ episode, KnownSameActionSuspensionByCanon1362p3 base timeReview clockReview episode) ∧
   timeReview.start.tick ≤ timeReview.evaluatedAt.tick ∧ counted = timeReview.evaluatedAt.tick - timeReview.start.tick) ∨
  (∃ episode finish, KnownSameActionSuspensionByCanon1362p3 base timeReview clockReview episode ∧
   clockReview.reviewedOperativeAndCompleteEpisode episode ∧
   AccumulatedPrescriptionTimeByCanon1362p3 episode finish counted ∧ finish.tick ≤ episode.evaluatedAt.tick)

def RevisedPrescriptionCompletionConsistentWithClockByCanon1362p3 (base : CriminalActionPrescriptionCaseByCanon1362)
    (timeReview : PrescriptionCompletionReviewByCanon1362) (clockReview : RevisedPrescriptionClockReviewByCanon1362p3)
    (term : PrescriptionTermByCanon1362) : Prop :=
  ∃ counted, RevisedCountedRunningTimeByCanon1362p3 base timeReview clockReview counted ∧
    clockReview.reviewedTermCompletionAgainstCountedTime base.offender base.delict base.criminalAction
      term timeReview.start timeReview.evaluatedAt counted timeReview.completion

structure RevisedGeneralPrescriptionCaseByCanon1362p1 where
  base : CriminalActionPrescriptionCaseByCanon1362
  timeReview : PrescriptionCompletionReviewByCanon1362
  startReview : PrescriptionStartDayReviewByCanon1362p2
  contraryStartReview : RevisedContraryStartRuleReviewByCanon1362p2
  clockReview : RevisedPrescriptionClockReviewByCanon1362p3
  exceptionReview : EventId → EventId → RevisedPrescriptionExceptionByCanon1362p1 →
    PrescriptionExceptionReviewStatusByCanon1362
  revisedListedOffenseEstablished : PhysicalPersonId → EventId → RevisedListedOffenseByCanon1362p1i2 → Prop
  particularTermReview : ParticularPrescriptionTermReviewByCanon1362p1i3

def RevisedGeneralPrescriptionRouteByCanon1362p1 (c : RevisedGeneralPrescriptionCaseByCanon1362p1) : Prop :=
  c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction ∧
  c.exceptionReview c.base.criminalAction c.base.delict .reservedToCongregationForDoctrineOfFaith = .doesNotApply ∧
  c.exceptionReview c.base.criminalAction c.base.delict .listedOffense = .doesNotApply ∧
  c.exceptionReview c.base.criminalAction c.base.delict .particularLawOtherTerm = .doesNotApply ∧
  (¬ (∃ offense, c.revisedListedOffenseEstablished c.base.offender c.base.delict offense)) ∧
  ¬ (∃ term, QualifyingParticularPrescriptionTermByCanon1362p1i3 c.base c.particularTermReview term)

def RevisedDefaultStartRuleAvailableByCanon1362p2 (c : RevisedGeneralPrescriptionCaseByCanon1362p1) : Prop :=
  c.contraryStartReview.reviewedNoOtherStartRule c.base.offender c.base.delict c.base.criminalAction ∧
  ¬ (∃ law, ApplicableOtherStartRuleByCanon1362p2 c.base c.contraryStartReview law)

def RevisedPrescriptionStartEstablishedByCanon1362p2 (c : RevisedGeneralPrescriptionCaseByCanon1362p1) : Prop :=
  c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction ∧
  ((RevisedDefaultStartRuleAvailableByCanon1362p2 c ∧ StatutoryPrescriptionStartDayByCanon1362p2 c.base c.startReview) ∨
    RevisedAlternativeStartDayEstablishedByCanon1362p2 c.base c.contraryStartReview c.startReview.startDay) ∧
  c.startReview.reviewedStartInstantCorrespondsToDay c.base.offender c.base.delict c.startReview.startDay c.timeReview.start

def RevisedPrescriptionTermElapsedByCanon1362 (c : RevisedGeneralPrescriptionCaseByCanon1362p1)
    (term : PrescriptionTermByCanon1362) : Prop :=
  RevisedPrescriptionStartEstablishedByCanon1362p2 c ∧
  PrescriptionTermElapsedByCanon1362 c.base c.timeReview term ∧
  RevisedPrescriptionCompletionConsistentWithClockByCanon1362p3 c.base c.timeReview c.clockReview term

def RevisedGeneralCriminalActionExtinguishedByCanon1362p1 (c : RevisedGeneralPrescriptionCaseByCanon1362p1) : Prop :=
  RevisedGeneralPrescriptionRouteByCanon1362p1 c ∧
  RevisedPrescriptionTermElapsedByCanon1362 c generalThreeYearTermByCanon1362

inductive OffensePrescriptionClassByCanon1362 where
  | ordinaryCommonLawOffense
  | doctrineOfFaithReservedToDicastery
  | enumeratedSevenYearOffense
  | canon1398p1Offense
  | particularLawOffense (term : PrescriptionTermByCanon1362)
  deriving DecidableEq, Repr

def PrescriptionPeriodByCanon1362p1 : OffensePrescriptionClassByCanon1362 → Option PrescriptionTermByCanon1362
  | .ordinaryCommonLawOffense => some ⟨.year,3⟩
  | .doctrineOfFaithReservedToDicastery => none
  | .enumeratedSevenYearOffense => some ⟨.year,7⟩
  | .canon1398p1Offense => some ⟨.year,20⟩
  | .particularLawOffense term => some term

theorem canon1362p1_general_action_period_is_three_years
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1)
    (route : RevisedGeneralPrescriptionRouteByCanon1362p1 c)
    (elapsed : RevisedPrescriptionTermElapsedByCanon1362 c generalThreeYearTermByCanon1362) :
    RevisedGeneralCriminalActionExtinguishedByCanon1362p1 c := ⟨route, elapsed⟩

theorem canon1362p1_any_applicable_revised_exception_excludes_general_route
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1) (exception : RevisedPrescriptionExceptionByCanon1362p1)
    (applies : c.exceptionReview c.base.criminalAction c.base.delict exception = .applies) :
    ¬ RevisedGeneralPrescriptionRouteByCanon1362p1 c := by
  intro route
  cases exception with
  | reservedToCongregationForDoctrineOfFaith =>
    have wrong := applies.symm.trans route.2.1
    contradiction
  | listedOffense =>
    have wrong := applies.symm.trans route.2.2.1
    contradiction
  | particularLawOtherTerm =>
    have wrong := applies.symm.trans route.2.2.2.1
    contradiction

def RevisedListedActionByCanon1362p1i2 (c : RevisedGeneralPrescriptionCaseByCanon1362p1) : Prop :=
  c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction ∧
  (∃ offense, c.revisedListedOffenseEstablished c.base.offender c.base.delict offense)

/-- Do not silently select a shorter term if different reviewed
classifications for the same identified delict would select different
periods. A qualified source classification is required. The reserved
special-norm exception remains expressly preserved by the statute. -/
def RevisedListedTermRouteByCanon1362p1i2 (c : RevisedGeneralPrescriptionCaseByCanon1362p1)
    (term : PrescriptionTermByCanon1362) : Prop :=
  RevisedListedActionByCanon1362p1i2 c ∧
  c.exceptionReview c.base.criminalAction c.base.delict .reservedToCongregationForDoctrineOfFaith = .doesNotApply ∧
  (∀ offense, c.revisedListedOffenseEstablished c.base.offender c.base.delict offense →
    RevisedListedTermByCanon1362p1i2 offense = term)

def RevisedListedCriminalActionExtinguishedByCanon1362p1i2 (c : RevisedGeneralPrescriptionCaseByCanon1362p1)
    (term : PrescriptionTermByCanon1362) : Prop :=
  RevisedListedTermRouteByCanon1362p1i2 c term ∧ RevisedPrescriptionTermElapsedByCanon1362 c term

theorem canon1362p1_enumerated_action_period_is_seven_years
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1)
    (route : RevisedListedTermRouteByCanon1362p1i2 c ⟨.year,7⟩)
    (elapsed : RevisedPrescriptionTermElapsedByCanon1362 c ⟨.year,7⟩) :
    RevisedListedCriminalActionExtinguishedByCanon1362p1i2 c ⟨.year,7⟩ := ⟨route, elapsed⟩

theorem canon1362p1_canon1398p1_action_period_is_twenty_years
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1)
    (route : RevisedListedTermRouteByCanon1362p1i2 c ⟨.year,20⟩)
    (elapsed : RevisedPrescriptionTermElapsedByCanon1362 c ⟨.year,20⟩) :
    RevisedListedCriminalActionExtinguishedByCanon1362p1i2 c ⟨.year,20⟩ := ⟨route, elapsed⟩

theorem canon1362p1i2_actual_listed_offense_excludes_general_even_if_label_inconsistent
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1)
    (listed : RevisedListedActionByCanon1362p1i2 c) :
    ¬ RevisedGeneralPrescriptionRouteByCanon1362p1 c :=
  fun general => general.2.2.2.2.1 listed.2

def RevisedReservedActionByCanon1362p1i1 (c : RevisedGeneralPrescriptionCaseByCanon1362p1) : Prop :=
  c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction ∧
  c.exceptionReview c.base.criminalAction c.base.delict .reservedToCongregationForDoctrineOfFaith = .applies

/-- The revised clause directs the reserved action to special norms. It
does not itself supply a numerical prescription period. -/
inductive RevisedSpecialNormsRequiredByCanon1362p1i1
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1) : Prop where
  | reserved : RevisedReservedActionByCanon1362p1i1 c → RevisedSpecialNormsRequiredByCanon1362p1i1 c

theorem canon1362p1_reserved_faith_offense_uses_special_norms_not_general_period
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1)
    (reserved : RevisedReservedActionByCanon1362p1i1 c) :
    RevisedSpecialNormsRequiredByCanon1362p1i1 c ∧ ¬ RevisedGeneralPrescriptionRouteByCanon1362p1 c :=
  ⟨.reserved reserved, canon1362p1_any_applicable_revised_exception_excludes_general_route c
    .reservedToCongregationForDoctrineOfFaith reserved.2⟩

def RevisedParticularTermRouteByCanon1362p1i3 (c : RevisedGeneralPrescriptionCaseByCanon1362p1)
    (term : PrescriptionTermByCanon1362) : Prop :=
  c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction ∧
  QualifyingParticularPrescriptionTermByCanon1362p1i3 c.base c.particularTermReview term ∧
  (∀ other, QualifyingParticularPrescriptionTermByCanon1362p1i3 c.base c.particularTermReview other → other = term)

def RevisedParticularTermCriminalActionExtinguishedByCanon1362p1i3
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1) (term : PrescriptionTermByCanon1362) : Prop :=
  RevisedParticularTermRouteByCanon1362p1i3 c term ∧
  c.exceptionReview c.base.criminalAction c.base.delict .reservedToCongregationForDoctrineOfFaith = .doesNotApply ∧
  RevisedPrescriptionTermElapsedByCanon1362 c term

theorem canon1362p1_particular_law_period_is_preserved_as_an_explicit_parameter
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1) (term : PrescriptionTermByCanon1362)
    (actual : c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction)
    (termEstablished : QualifyingParticularPrescriptionTermByCanon1362p1i3 c.base c.particularTermReview term)
    (agrees : ∀ other, QualifyingParticularPrescriptionTermByCanon1362p1i3 c.base c.particularTermReview other → other = term) :
    RevisedParticularTermRouteByCanon1362p1i3 c term := ⟨actual, termEstablished, agrees⟩

theorem canon1362p1i3_actual_particular_term_excludes_general_even_if_label_inconsistent
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1) (term : PrescriptionTermByCanon1362)
    (otherTerm : QualifyingParticularPrescriptionTermByCanon1362p1i3 c.base c.particularTermReview term) :
    ¬ RevisedGeneralPrescriptionRouteByCanon1362p1 c :=
  fun general => general.2.2.2.2.2 ⟨term, otherTerm⟩

theorem canon1362p1i3_nonreserved_action_extinguished_after_particular_term
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1) (term : PrescriptionTermByCanon1362)
    (route : RevisedParticularTermRouteByCanon1362p1i3 c term)
    (notReserved : c.exceptionReview c.base.criminalAction c.base.delict .reservedToCongregationForDoctrineOfFaith = .doesNotApply)
    (elapsed : RevisedPrescriptionTermElapsedByCanon1362 c term) :
    RevisedParticularTermCriminalActionExtinguishedByCanon1362p1i3 c term := ⟨route, notReserved, elapsed⟩

theorem canon1362p2_permanent_or_habitual_offense_starts_at_cessation
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1)
    (action : c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction)
    (defaultRoute : RevisedDefaultStartRuleAvailableByCanon1362p2 c)
    (pattern : c.startReview.pattern c.base.offender c.base.delict = .permanent ∨
      c.startReview.pattern c.base.offender c.base.delict = .habitual)
    (cessation : c.startReview.actualCessationDay c.base.offender c.base.delict c.startReview.startDay)
    (correspondence : c.startReview.reviewedStartInstantCorrespondsToDay c.base.offender c.base.delict
      c.startReview.startDay c.timeReview.start) :
    RevisedPrescriptionStartEstablishedByCanon1362p2 c :=
  ⟨action, Or.inl ⟨defaultRoute, Or.inr ⟨pattern, cessation⟩⟩, correspondence⟩

theorem canon1362p2_completed_offense_starts_on_commission_day
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1)
    (action : c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction)
    (defaultRoute : RevisedDefaultStartRuleAvailableByCanon1362p2 c)
    (pattern : c.startReview.pattern c.base.offender c.base.delict = .completedNoncontinuing)
    (commission : c.startReview.actualCommissionDay c.base.offender c.base.delict c.startReview.startDay)
    (correspondence : c.startReview.reviewedStartInstantCorrespondsToDay c.base.offender c.base.delict
      c.startReview.startDay c.timeReview.start) :
    RevisedPrescriptionStartEstablishedByCanon1362p2 c :=
  ⟨action, Or.inl ⟨defaultRoute, Or.inl ⟨pattern, commission⟩⟩, correspondence⟩

theorem canon1362p2_applicable_different_start_rule_displaces_default
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1) (law : VersionId)
    (applicable : ApplicableOtherStartRuleByCanon1362p2 c.base c.contraryStartReview law) :
    ¬ RevisedDefaultStartRuleAvailableByCanon1362p2 c :=
  fun defaultRoute => defaultRoute.2 ⟨law, applicable⟩

theorem canon1362p2_actual_reviewed_alternative_start_day_controls
    (c : RevisedGeneralPrescriptionCaseByCanon1362p1)
    (action : c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction)
    (alternative : RevisedAlternativeStartDayEstablishedByCanon1362p2 c.base c.contraryStartReview c.startReview.startDay)
    (correspondence : c.startReview.reviewedStartInstantCorrespondsToDay c.base.offender c.base.delict
      c.startReview.startDay c.timeReview.start) :
    RevisedPrescriptionStartEstablishedByCanon1362p2 c := ⟨action, Or.inr alternative, correspondence⟩

/-! C.1363 makes enforcement limitation depend on notice of the execution
decree within the period computed by c.1362. The period calculation is an
explicit input, including for an extra-judicially imposed penalty. -/
inductive ExecutionPrescriptionSourceTrackByCanon1363 where
  | original1983 | revised2021
  deriving DecidableEq, Repr

structure ExecutionPrescriptionCaseByCanon1363 where
  offender : PhysicalPersonId
  delict : EventId
  penalty : EventId
  criminalAction : EventId
  executionAction : EventId
  decision : ActId
  actualExecutionActionForDecisionAndPenalty : PhysicalPersonId → EventId → EventId → EventId → EventId → ActId → Prop

structure ExecutionPrescriptionTimeReviewByCanon1363 where
  period : PrescriptionTermByCanon1362
  finalityDay : CalendarDate
  start : Instant
  completion : Instant
  evaluatedAt : Instant
  reviewedApplicablePeriodUnderCanon1362 : ExecutionPrescriptionSourceTrackByCanon1363 →
    PhysicalPersonId → EventId → EventId → EventId → PrescriptionTermByCanon1362 → Prop
  reviewedStartInstantCorrespondsToFinalityDay : ActId → CalendarDate → Instant → Prop
  reviewedExecutionPeriodCompletion : EventId → ActId → PrescriptionTermByCanon1362 → Instant → Instant → Prop

structure JudicialExecutionReviewByCanon1363p1 where
  actualCondemnatorySentenceForPenalty : ActId → PhysicalPersonId → EventId → Prop
  actualDaySentenceBecameResIudicata : ActId → CalendarDate → Prop
  actualJudgeExecutoryDecreeUnderCanon1651 : SubjectId → ActId → ActId → PhysicalPersonId → EventId → Prop
  legallyQualifyingNotificationToOffender : PhysicalPersonId → ActId → Instant → Prop
  completeNotificationReviewThroughDeadline : PhysicalPersonId → ActId → Instant → Prop

def JudicialExecutionScopeByCanon1363p1 (c : ExecutionPrescriptionCaseByCanon1363)
    (timeReview : ExecutionPrescriptionTimeReviewByCanon1363) (judicial : JudicialExecutionReviewByCanon1363p1) : Prop :=
  c.actualExecutionActionForDecisionAndPenalty c.offender c.delict c.penalty c.criminalAction c.executionAction c.decision ∧
  judicial.actualCondemnatorySentenceForPenalty c.decision c.offender c.penalty ∧
  judicial.actualDaySentenceBecameResIudicata c.decision timeReview.finalityDay

def ExecutionPeriodElapsedByCanon1363 (c : ExecutionPrescriptionCaseByCanon1363)
    (timeReview : ExecutionPrescriptionTimeReviewByCanon1363) (track : ExecutionPrescriptionSourceTrackByCanon1363) : Prop :=
  timeReview.reviewedApplicablePeriodUnderCanon1362 track c.offender c.delict c.penalty c.criminalAction
    timeReview.period ∧
  timeReview.reviewedStartInstantCorrespondsToFinalityDay c.decision timeReview.finalityDay timeReview.start ∧
  timeReview.reviewedExecutionPeriodCompletion c.executionAction c.decision timeReview.period timeReview.start
    timeReview.completion ∧
  timeReview.start.tick ≤ timeReview.completion.tick ∧ timeReview.completion.tick ≤ timeReview.evaluatedAt.tick

/-- Notification by the deadline must concern an actual qualifying
executory decree for the same condemnatory sentence and penalty.
Whether a prior notification is legally qualifying is itself supplied. -/
def TimelyJudicialExecutionNotificationByCanon1363p1 (c : ExecutionPrescriptionCaseByCanon1363)
    (timeReview : ExecutionPrescriptionTimeReviewByCanon1363) (judicial : JudicialExecutionReviewByCanon1363p1) : Prop :=
  ∃ judge decree atTime, judicial.actualJudgeExecutoryDecreeUnderCanon1651 judge c.decision decree
    c.offender c.penalty ∧ judicial.legallyQualifyingNotificationToOffender c.offender decree atTime ∧
    atTime.tick ≤ timeReview.completion.tick

def NoTimelyJudicialExecutionNotificationByCanon1363p1 (c : ExecutionPrescriptionCaseByCanon1363)
    (timeReview : ExecutionPrescriptionTimeReviewByCanon1363) (judicial : JudicialExecutionReviewByCanon1363p1) : Prop :=
  judicial.completeNotificationReviewThroughDeadline c.offender c.decision timeReview.completion ∧
  ¬ TimelyJudicialExecutionNotificationByCanon1363p1 c timeReview judicial

-- The extrajudicial route adapts the judicial finality and notification
-- conditions. The exact analogous legal start and notice are supplied.
structure ExtrajudicialExecutionReviewByCanon1363p2 where
  actualDecreeImposingPenalty : ActId → PhysicalPersonId → EventId → Prop
  reviewedAnalogousFinalityDay : ActId → CalendarDate → Prop
  legallyQualifyingAdaptedExecutionInstrument : ActId → ActId → PhysicalPersonId → EventId → Prop
  legallyQualifyingAdaptedNotificationToOffender : PhysicalPersonId → ActId → Instant → Prop
  completeAdaptedNoticeReviewThroughDeadline : PhysicalPersonId → ActId → Instant → Prop

def ExtrajudicialExecutionScopeByCanon1363p2 (c : ExecutionPrescriptionCaseByCanon1363)
    (timeReview : ExecutionPrescriptionTimeReviewByCanon1363)
    (review : ExtrajudicialExecutionReviewByCanon1363p2) : Prop :=
  c.actualExecutionActionForDecisionAndPenalty c.offender c.delict c.penalty c.criminalAction c.executionAction c.decision ∧
  review.actualDecreeImposingPenalty c.decision c.offender c.penalty ∧
  review.reviewedAnalogousFinalityDay c.decision timeReview.finalityDay

def TimelyExtrajudicialExecutionNotificationByCanon1363p2 (c : ExecutionPrescriptionCaseByCanon1363)
    (timeReview : ExecutionPrescriptionTimeReviewByCanon1363)
    (review : ExtrajudicialExecutionReviewByCanon1363p2) : Prop :=
  ∃ instrument atTime, review.legallyQualifyingAdaptedExecutionInstrument c.decision instrument c.offender c.penalty ∧
    review.legallyQualifyingAdaptedNotificationToOffender c.offender instrument atTime ∧
    atTime.tick ≤ timeReview.completion.tick

def NoTimelyExtrajudicialExecutionNotificationByCanon1363p2 (c : ExecutionPrescriptionCaseByCanon1363)
    (timeReview : ExecutionPrescriptionTimeReviewByCanon1363)
    (review : ExtrajudicialExecutionReviewByCanon1363p2) : Prop :=
  review.completeAdaptedNoticeReviewThroughDeadline c.offender c.decision timeReview.completion ∧
  ¬ TimelyExtrajudicialExecutionNotificationByCanon1363p2 c timeReview review

structure PenaltyExecutionLimitationByCanon1363 where
  base : ExecutionPrescriptionCaseByCanon1363
  timeReview : ExecutionPrescriptionTimeReviewByCanon1363
  judicialReview : JudicialExecutionReviewByCanon1363p1
  extrajudicialReview : ExtrajudicialExecutionReviewByCanon1363p2

def JudicialExecutionActionExtinguishedByCanon1363p1 (c : PenaltyExecutionLimitationByCanon1363) : Prop :=
  JudicialExecutionScopeByCanon1363p1 c.base c.timeReview c.judicialReview ∧
  NoTimelyJudicialExecutionNotificationByCanon1363p1 c.base c.timeReview c.judicialReview ∧
  ExecutionPeriodElapsedByCanon1363 c.base c.timeReview .revised2021

def ExtrajudicialExecutionActionExtinguishedByCanon1363p2 (c : PenaltyExecutionLimitationByCanon1363) : Prop :=
  ExtrajudicialExecutionScopeByCanon1363p2 c.base c.timeReview c.extrajudicialReview ∧
  NoTimelyExtrajudicialExecutionNotificationByCanon1363p2 c.base c.timeReview c.extrajudicialReview ∧
  ExecutionPeriodElapsedByCanon1363 c.base c.timeReview .revised2021

def ExecutionActionExtinguishedByCanon1363 (c : PenaltyExecutionLimitationByCanon1363) : Prop :=
  JudicialExecutionActionExtinguishedByCanon1363p1 c ∨ ExtrajudicialExecutionActionExtinguishedByCanon1363p2 c

theorem canon1363_unnotified_execution_decree_after_limitation_extinguishes_enforcement
    (c : PenaltyExecutionLimitationByCanon1363)
    (decisionFinal : JudicialExecutionScopeByCanon1363p1 c.base c.timeReview c.judicialReview)
    (notified : NoTimelyJudicialExecutionNotificationByCanon1363p1 c.base c.timeReview c.judicialReview)
    (elapsed : ExecutionPeriodElapsedByCanon1363 c.base c.timeReview .revised2021) :
    ExecutionActionExtinguishedByCanon1363 c := Or.inl ⟨decisionFinal, notified, elapsed⟩

theorem canon1363_timely_execution_notice_blocks_extinction_by_this_rule
    (c : PenaltyExecutionLimitationByCanon1363)
    (notified : TimelyJudicialExecutionNotificationByCanon1363p1 c.base c.timeReview c.judicialReview) :
    ¬ JudicialExecutionActionExtinguishedByCanon1363p1 c :=
  fun extinguished => extinguished.2.1.2 notified

theorem canon1363_extra_judicial_penalty_uses_same_execution_limitation
    (c : PenaltyExecutionLimitationByCanon1363)
    (extraJudicial : ExtrajudicialExecutionScopeByCanon1363p2 c.base c.timeReview c.extrajudicialReview)
    (notified : NoTimelyExtrajudicialExecutionNotificationByCanon1363p2 c.base c.timeReview c.extrajudicialReview)
    (elapsed : ExecutionPeriodElapsedByCanon1363 c.base c.timeReview .revised2021) :
    ExecutionActionExtinguishedByCanon1363 c := Or.inr ⟨extraJudicial, notified, elapsed⟩

theorem canon1363p2_timely_adapted_notice_blocks_extrajudicial_extinction
    (c : PenaltyExecutionLimitationByCanon1363)
    (notice : TimelyExtrajudicialExecutionNotificationByCanon1363p2 c.base c.timeReview c.extrajudicialReview) :
    ¬ ExtrajudicialExecutionActionExtinguishedByCanon1363p2 c :=
  fun extinguished => extinguished.2.1.2 notice

/-! C.1361 distinguishes who is affected by remission, its formal mode,
confidentiality, and the required reparation of damage. The Ordinary's
prudential evaluation of repair remains an explicit input. -/
structure ProposedPenaltyRemissionByCanon1361 where
  recipient : PhysicalPersonId
  penalty : EventId
  proposedRemission : ActId
  remitter : SubjectId
  proposedGrantOfPenaltyRemission : PhysicalPersonId → EventId → ActId → Prop
  qualifiedRemitterFor : SubjectId → PhysicalPersonId → EventId → ActId → Prop

def QualifiedProposedRemissionByCanon1361 (c : ProposedPenaltyRemissionByCanon1361) : Prop :=
  c.proposedGrantOfPenaltyRemission c.recipient c.penalty c.proposedRemission ∧
  c.qualifiedRemitterFor c.remitter c.recipient c.penalty c.proposedRemission

structure RecipientModeReviewByCanon1361p1 where
  recipientAbsentAtProposedGrant : PhysicalPersonId → ActId → Prop
  qualifiedConditionForGrant : ActId → EventId → Prop

inductive RemissionRecipientModeByCanon1361p1 where
  | absentPerson
  | conditionalGrant (condition : EventId)
  deriving DecidableEq, Repr

/-- Each mode is an independent local permission for a qualified proposed
grant. This neither requires one of those exceptional modes for ordinary
present unconditional remission nor determines actual grant or effectiveness. -/
def RecipientModePermittedByCanon1361p1 (c : ProposedPenaltyRemissionByCanon1361)
    (review : RecipientModeReviewByCanon1361p1) (mode : RemissionRecipientModeByCanon1361p1) : Prop :=
  QualifiedProposedRemissionByCanon1361 c ∧
  match mode with
  | .absentPerson => review.recipientAbsentAtProposedGrant c.recipient c.proposedRemission
  | .conditionalGrant condition => review.qualifiedConditionForGrant c.proposedRemission condition

inductive RemissionForumReviewByCanon1361p2 where
  | externalForum | internalForum | unreviewed
  deriving DecidableEq, Repr

inductive RemissionWritingReviewByCanon1361p2 where
  | inWriting | otherForm | unreviewed
  deriving DecidableEq, Repr

structure ExternalRemissionFormReviewByCanon1361p2 where
  chosenForm : ActId
  forumReview : ActId → RemissionForumReviewByCanon1361p2
  writingReview : ActId → ActId → RemissionWritingReviewByCanon1361p2
  graveCauseSuggestsDifferentForm : ActId → ActId → Prop

def WritingRequiredByCanon1361p2 (c : ProposedPenaltyRemissionByCanon1361)
    (review : ExternalRemissionFormReviewByCanon1361p2) : Prop :=
  QualifiedProposedRemissionByCanon1361 c ∧ review.forumReview c.proposedRemission = .externalForum ∧
  ¬ review.graveCauseSuggestsDifferentForm c.proposedRemission review.chosenForm

/-- Source-relative form review. Internal forum is outside this external
requirement; an unreviewed forum or external form cannot be treated as
compliant. Compliance with this clause is not validity. -/
def RemissionFormConditionSatisfiedByCanon1361p2 (c : ProposedPenaltyRemissionByCanon1361)
    (review : ExternalRemissionFormReviewByCanon1361p2) : Prop :=
  QualifiedProposedRemissionByCanon1361 c ∧
  (review.forumReview c.proposedRemission = .internalForum ∨
   (review.forumReview c.proposedRemission = .externalForum ∧
    (review.writingReview c.proposedRemission review.chosenForm = .inWriting ∨
      (review.writingReview c.proposedRemission review.chosenForm = .otherForm ∧
       review.graveCauseSuggestsDifferentForm c.proposedRemission review.chosenForm))))

inductive ConfidentialMatterByCanon1361p3 where
  | petition | remission
  deriving DecidableEq, Repr

structure RemissionDisclosureReviewByCanon1361p3 where
  matterKind : ConfidentialMatterByCanon1361p3
  matter : ActId
  disclosure : EventId
  disclosedExtent : EventId
  audience : SubjectId
  actualPetitionForRemission : PhysicalPersonId → ActId → ActId → Prop
  actualRemissionAct : PhysicalPersonId → ActId → Prop
  actualDisclosureOfMatterToAudience : EventId → ActId → EventId → SubjectId → Prop
  usefulForOffenderReputation : PhysicalPersonId → ActId → EventId → SubjectId → Prop
  necessaryForScandalRepair : PhysicalPersonId → ActId → EventId → SubjectId → Prop

def CoveredConfidentialMatterByCanon1361p3 (c : ProposedPenaltyRemissionByCanon1361)
    (review : RemissionDisclosureReviewByCanon1361p3) : Prop :=
  match review.matterKind with
  | .petition => review.actualPetitionForRemission c.recipient review.matter c.proposedRemission
  | .remission => review.matter = c.proposedRemission ∧ review.actualRemissionAct c.recipient review.matter

def DisclosureExceptionAvailableByCanon1361p3 (c : ProposedPenaltyRemissionByCanon1361)
    (review : RemissionDisclosureReviewByCanon1361p3) : Prop :=
  review.usefulForOffenderReputation c.recipient review.matter review.disclosedExtent review.audience ∨
  review.necessaryForScandalRepair c.recipient review.matter review.disclosedExtent review.audience

def ActualReviewedDisclosureByCanon1361p3 (review : RemissionDisclosureReviewByCanon1361p3) : Prop :=
  review.actualDisclosureOfMatterToAudience review.disclosure review.matter review.disclosedExtent review.audience

def ConfidentialityRequiredByCanon1361p3 (c : ProposedPenaltyRemissionByCanon1361)
    (review : RemissionDisclosureReviewByCanon1361p3) : Prop :=
  CoveredConfidentialMatterByCanon1361p3 c review ∧ ¬ DisclosureExceptionAvailableByCanon1361p3 c review

def DisclosureWithinExceptionByCanon1361p3 (c : ProposedPenaltyRemissionByCanon1361)
    (review : RemissionDisclosureReviewByCanon1361p3) : Prop :=
  CoveredConfidentialMatterByCanon1361p3 c review ∧ DisclosureExceptionAvailableByCanon1361p3 c review

def ConfidentialityConditionSatisfiedByCanon1361p3 (c : ProposedPenaltyRemissionByCanon1361)
    (review : RemissionDisclosureReviewByCanon1361p3) : Prop :=
  CoveredConfidentialMatterByCanon1361p3 c review ∧
  (¬ ActualReviewedDisclosureByCanon1361p3 review ∨ DisclosureExceptionAvailableByCanon1361p3 c review)

structure RemissionReparationReviewByCanon1361p4 (RemissionId : Type) where
  ordinary : SubjectId
  reviewedNoHarmCaused : PhysicalPersonId → EventId → Prop
  ordinaryQualifiedToJudgeRepair : SubjectId → PhysicalPersonId → EventId → RemissionId → Prop
  harmRepairedInPrudentJudgment : SubjectId → PhysicalPersonId → EventId → RemissionId → Prop

def ReparationConditionForIdentifiedRemissionByCanon1361p4 {RemissionId : Type}
    (offender : PhysicalPersonId) (delict : EventId) (remission : RemissionId)
    (review : RemissionReparationReviewByCanon1361p4 RemissionId) : Prop :=
  review.reviewedNoHarmCaused offender delict ∨
  (review.ordinaryQualifiedToJudgeRepair review.ordinary offender delict remission ∧
    review.harmRepairedInPrudentJudgment review.ordinary offender delict remission)

structure PenaltyRemissionReparationCaseByCanon1361p4 where
  delict : EventId
  penaltyForDelict : PhysicalPersonId → EventId → EventId → Prop
  review : RemissionReparationReviewByCanon1361p4 ActId

structure RemissionFormByCanon1361 where
  base : ProposedPenaltyRemissionByCanon1361
  formReview : ExternalRemissionFormReviewByCanon1361p2
  disclosureReview : RemissionDisclosureReviewByCanon1361p3
  reparation : PenaltyRemissionReparationCaseByCanon1361p4

def RevisedRecipientModePermittedByCanon1361p1 (c : ProposedPenaltyRemissionByCanon1361)
    (review : RecipientModeReviewByCanon1361p1) (mode : RemissionRecipientModeByCanon1361p1) : Prop :=
  RecipientModePermittedByCanon1361p1 c review mode

theorem canon1361p1_absent_recipient_is_independent_of_conditional_grant
    (c : ProposedPenaltyRemissionByCanon1361) (review : RecipientModeReviewByCanon1361p1)
    (qualified : QualifiedProposedRemissionByCanon1361 c)
    (absent : review.recipientAbsentAtProposedGrant c.recipient c.proposedRemission) :
    RevisedRecipientModePermittedByCanon1361p1 c review .absentPerson :=
  ⟨qualified, absent⟩

theorem canon1361p1_conditional_grant_is_independent_of_recipient_absence
    (c : ProposedPenaltyRemissionByCanon1361) (review : RecipientModeReviewByCanon1361p1) (condition : EventId)
    (qualified : QualifiedProposedRemissionByCanon1361 c)
    (lawful : review.qualifiedConditionForGrant c.proposedRemission condition) :
    RevisedRecipientModePermittedByCanon1361p1 c review (.conditionalGrant condition) :=
  ⟨qualified, lawful⟩

def ExternalForumFormCompliesByCanon1361p2 (c : RemissionFormByCanon1361) : Prop :=
  RemissionFormConditionSatisfiedByCanon1361p2 c.base c.formReview

def DisclosureAllowedByCanon1361p3 (c : RemissionFormByCanon1361) : Prop :=
  DisclosureWithinExceptionByCanon1361p3 c.base c.disclosureReview

def ConfidentialityCompliedWithByCanon1361p3 (c : RemissionFormByCanon1361) : Prop :=
  ConfidentialityConditionSatisfiedByCanon1361p3 c.base c.disclosureReview

def ReparationConditionForRemissionByCanon1361p4 (c : RemissionFormByCanon1361) : Prop :=
  c.reparation.penaltyForDelict c.base.recipient c.reparation.delict c.base.penalty ∧
  ReparationConditionForIdentifiedRemissionByCanon1361p4 c.base.recipient c.reparation.delict
    c.base.proposedRemission c.reparation.review

def RemissionMayBeGivenByCanon1361 (c : RemissionFormByCanon1361) : Prop :=
  QualifiedProposedRemissionByCanon1361 c.base ∧ ExternalForumFormCompliesByCanon1361p2 c ∧
  ReparationConditionForRemissionByCanon1361p4 c

/-- Separate possibility described by the Dicastery Guide §80, printed
p.98, for the external forum. This conditional interpretation does not
replace the preceding direct textual prior-reparation requirement. -/
structure GuideEarlyReparationReviewByCanon1361p4 where
  repairNotCompleted : PhysicalPersonId → EventId → Prop
  ordinaryAssessesGoodDispositions : SubjectId → PhysicalPersonId → ActId → Prop
  ordinaryReasonablyTrustsRepairCommitment : SubjectId → PhysicalPersonId → ActId → Prop
  ordinaryAssessesNoScandalOrOtherHarmFromRemission : SubjectId → PhysicalPersonId → ActId → Prop

def PossibleEarlyRemissionUnderGuideByCanon1361p4 (c : RemissionFormByCanon1361)
    (guide : GuideEarlyReparationReviewByCanon1361p4) : Prop :=
  QualifiedProposedRemissionByCanon1361 c.base ∧
  c.reparation.penaltyForDelict c.base.recipient c.reparation.delict c.base.penalty ∧
  c.formReview.forumReview c.base.proposedRemission = .externalForum ∧
  c.reparation.review.ordinaryQualifiedToJudgeRepair c.reparation.review.ordinary
    c.base.recipient c.reparation.delict c.base.proposedRemission ∧
  guide.repairNotCompleted c.base.recipient c.reparation.delict ∧
  guide.ordinaryAssessesGoodDispositions c.reparation.review.ordinary c.base.recipient c.base.proposedRemission ∧
  guide.ordinaryReasonablyTrustsRepairCommitment c.reparation.review.ordinary c.base.recipient c.base.proposedRemission ∧
  guide.ordinaryAssessesNoScandalOrOtherHarmFromRemission c.reparation.review.ordinary c.base.recipient
    c.base.proposedRemission

theorem canon1361p2_external_forum_remission_requires_writing_without_grave_cause
    (c : RemissionFormByCanon1361)
    (required : WritingRequiredByCanon1361p2 c.base c.formReview)
    (notWritten : c.formReview.writingReview c.base.proposedRemission c.formReview.chosenForm ≠ .inWriting) :
    ¬ ExternalForumFormCompliesByCanon1361p2 c := by
  intro complied
  rcases complied.2 with internal | external
  · have wrong := required.2.1.symm.trans internal
    contradiction
  · rcases external.2 with writing | exception
    · exact notWritten writing
    · exact required.2.2 exception.2

theorem canon1361p2_external_writing_establishes_form_condition
    (c : RemissionFormByCanon1361)
    (qualified : QualifiedProposedRemissionByCanon1361 c.base)
    (external : c.formReview.forumReview c.base.proposedRemission = .externalForum)
    (writing : c.formReview.writingReview c.base.proposedRemission c.formReview.chosenForm = .inWriting) :
    ExternalForumFormCompliesByCanon1361p2 c := ⟨qualified, Or.inr ⟨external, Or.inl writing⟩⟩

theorem canon1361p2_grave_cause_recommending_other_form_is_exception
    (c : RemissionFormByCanon1361)
    (qualified : QualifiedProposedRemissionByCanon1361 c.base)
    (external : c.formReview.forumReview c.base.proposedRemission = .externalForum)
    (otherForm : c.formReview.writingReview c.base.proposedRemission c.formReview.chosenForm = .otherForm)
    (cause : c.formReview.graveCauseSuggestsDifferentForm c.base.proposedRemission c.formReview.chosenForm) :
    ExternalForumFormCompliesByCanon1361p2 c := ⟨qualified, Or.inr ⟨external, Or.inr ⟨otherForm, cause⟩⟩⟩

theorem canon1361p4_unrepaired_damage_blocks_remission
    (c : RemissionFormByCanon1361)
    (noReviewedAbsence : ¬ c.reparation.review.reviewedNoHarmCaused c.base.recipient c.reparation.delict)
    (noPrudentRepairJudgment : ¬ c.reparation.review.harmRepairedInPrudentJudgment c.reparation.review.ordinary
      c.base.recipient c.reparation.delict c.base.proposedRemission) :
    ¬ RemissionMayBeGivenByCanon1361 c := by
  intro remission
  rcases remission.2.2.2 with noDamage | repaired
  · exact noReviewedAbsence noDamage
  · exact noPrudentRepairJudgment repaired.2

theorem canon1361p4_reparation_condition_when_no_harm_or_prudently_judged_repaired
    (c : RemissionFormByCanon1361)
    (sameDelict : c.reparation.penaltyForDelict c.base.recipient c.reparation.delict c.base.penalty)
    (repair : ReparationConditionForIdentifiedRemissionByCanon1361p4 c.base.recipient c.reparation.delict
      c.base.proposedRemission c.reparation.review) :
    ReparationConditionForRemissionByCanon1361p4 c := ⟨sameDelict, repair⟩

theorem canon1361p3_disclosure_without_reputation_or_scandal_reason_is_forbidden
    (c : RemissionFormByCanon1361)
    (notUseful : ¬ c.disclosureReview.usefulForOffenderReputation c.base.recipient c.disclosureReview.matter
      c.disclosureReview.disclosedExtent c.disclosureReview.audience)
    (notNecessary : ¬ c.disclosureReview.necessaryForScandalRepair c.base.recipient c.disclosureReview.matter
      c.disclosureReview.disclosedExtent c.disclosureReview.audience) :
    ¬ DisclosureAllowedByCanon1361p3 c :=
  fun allowed => allowed.2.elim notUseful notNecessary

theorem canon1361p3_covered_matter_disclosure_allowed_with_qualified_exception
    (c : RemissionFormByCanon1361)
    (covered : CoveredConfidentialMatterByCanon1361p3 c.base c.disclosureReview)
    (exception : DisclosureExceptionAvailableByCanon1361p3 c.base c.disclosureReview) :
    DisclosureAllowedByCanon1361p3 c := ⟨covered, exception⟩

theorem canon1361p3_covered_actual_disclosure_without_exception_fails_confidentiality
    (c : RemissionFormByCanon1361)
    (required : ConfidentialityRequiredByCanon1361p3 c.base c.disclosureReview)
    (disclosed : ActualReviewedDisclosureByCanon1361p3 c.disclosureReview) :
    ¬ ConfidentialityCompliedWithByCanon1361p3 c :=
  fun complied => complied.2.elim (fun noDisclosure => noDisclosure disclosed) required.2

/-! C.1322 separates habitual incapacity from the factual question whether
the person appeared sane at the moment of a particular violation. -/
structure HabitualCapacityByCanon1322 where
  habituallyLacksUseOfReason : Bool
  appearedSaneAtViolation : Bool

-- Habitual lack of reason is a sufficient ground of delictual incapacity.
-- Its absence does not establish capacity or overall punishability.
def HabitualIncapacityGroundByCanon1322 (c : HabitualCapacityByCanon1322) : Prop :=
  c.habituallyLacksUseOfReason = true

def PassesHabitualCapacityGateByCanon1322 (c : HabitualCapacityByCanon1322) : Prop :=
  ¬ HabitualIncapacityGroundByCanon1322 c

theorem canon1322_habitual_lack_of_reason_establishes_incapacity_ground
    (c : HabitualCapacityByCanon1322)
    (habitualLack : c.habituallyLacksUseOfReason = true) :
    HabitualIncapacityGroundByCanon1322 c :=
  habitualLack

theorem canon1322_appearance_of_sanity_does_not_defeat_habitual_incapacity
    (c : HabitualCapacityByCanon1322)
    (habitualLack : c.habituallyLacksUseOfReason = true)
    (_appearedSane : c.appearedSaneAtViolation = true) :
    ¬ PassesHabitualCapacityGateByCanon1322 c := by
  intro passes
  exact passes habitualLack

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

/-! Original c.1325 additionally excludes intoxication or mental disturbance
deliberately sought for the offense or its excuse, and passion voluntarily
excited or nourished. This version-specific filter is separate from a finding
that a concrete person actually has an exemption or mitigation. -/
inductive OriginalCanon1325Condition where
  | ignorance (quality : IgnoranceQualityByCanon1325)
  | disturbance (deliberatelySoughtForOffense deliberatelySoughtForExcuse : Bool)
  | passion (voluntarilyExcited voluntarilyNourished : Bool)

-- Assess each candidate circumstance independently. Disqualifying one
-- circumstance does not disqualify a different eligible circumstance.
def MayCountUnderOriginalCanon1325 : OriginalCanon1325Condition → Prop
  | .ignorance quality => IgnoranceConsideredUnder1323or1324ByCanon1325 quality
  | .disturbance soughtForOffense soughtForExcuse =>
      soughtForOffense = false ∧ soughtForExcuse = false
  | .passion excited nourished => excited = false ∧ nourished = false

theorem canon1325_1983_unaffected_conditions_remain_eligible_for_review
    (quality : IgnoranceQualityByCanon1325)
    (ignorance : IgnoranceConsideredUnder1323or1324ByCanon1325 quality) :
    MayCountUnderOriginalCanon1325 (.ignorance quality) ∧
      MayCountUnderOriginalCanon1325 (.disturbance false false) ∧
      MayCountUnderOriginalCanon1325 (.passion false false) :=
  ⟨ignorance, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem canon1325_1983_sought_disturbance_is_excluded
    (forOffense forExcuse : Bool)
    (sought : forOffense = true ∨ forExcuse = true) :
    ¬ MayCountUnderOriginalCanon1325 (.disturbance forOffense forExcuse) := by
  intro eligible
  rcases sought with offense | excuse
  · exact Bool.noConfusion (offense.symm.trans eligible.1)
  · exact Bool.noConfusion (excuse.symm.trans eligible.2)

theorem canon1325_1983_voluntarily_nourished_passion_is_excluded
    (excited nourished : Bool)
    (voluntary : excited = true ∨ nourished = true) :
    ¬ MayCountUnderOriginalCanon1325 (.passion excited nourished) := by
  intro eligible
  rcases voluntary with originated | sustained
  · exact Bool.noConfusion (originated.symm.trans eligible.1)
  · exact Bool.noConfusion (sustained.symm.trans eligible.2)

/-! C.1323 nn.6-7 retain their express cross-references and distinguish
absence of reason from an inculpable mistaken belief that an exempting
circumstance existed. -/
-- Revised c.1323 item 6 keeps c.1324 §1 n.2 and c.1326 §1 n.4.
-- The extent to which each provision restricts exemption is a supplied
-- legal judgment about the same violation, not inferred from mere mention.
structure LackOfReasonByCanon1323i6 where
  useOfReasonAbsent : Bool
  canon1324p1i2RestrictsExemption : Bool
  canon1326p1i4RestrictsExemption : Bool

def ExemptForLackOfReasonByCanon1323i6 (c : LackOfReasonByCanon1323i6) : Prop :=
  c.useOfReasonAbsent = true ∧ c.canon1324p1i2RestrictsExemption = false ∧
    c.canon1326p1i4RestrictsExemption = false

theorem canon1323i6_cross_referenced_exceptions_must_be_checked
    (c : LackOfReasonByCanon1323i6)
    (_absent : c.useOfReasonAbsent = true)
    (mitigationRestriction : c.canon1324p1i2RestrictsExemption = true) :
    ¬ ExemptForLackOfReasonByCanon1323i6 c := by
  intro exemption
  exact Bool.noConfusion (mitigationRestriction.symm.trans exemption.2.1)

theorem canon1323i6_revised_canon1326p1i4_restriction_blocks_lack_of_reason_ground
    (c : LackOfReasonByCanon1323i6)
    (restriction : c.canon1326p1i4RestrictsExemption = true) :
    ¬ ExemptForLackOfReasonByCanon1323i6 c := by
  intro exemption
  exact Bool.noConfusion (restriction.symm.trans exemption.2.2)

-- Original c.1323 item 6 retains the original c.1324 §1 n.2 and
-- c.1325, not the revised c.1326 §1 n.4 aggravation provision.
-- The effect of each referred provision for this case is supplied externally.
structure OriginalLackOfReasonByCanon1323i6 where
  useOfReasonAbsent : Bool
  canon1324p1i2RestrictsExemption : Bool
  canon1325RestrictsExemption : Bool

def OriginalLackOfReasonExemptionByCanon1323i6
    (c : OriginalLackOfReasonByCanon1323i6) : Prop :=
  c.useOfReasonAbsent = true ∧ c.canon1324p1i2RestrictsExemption = false ∧
    c.canon1325RestrictsExemption = false

theorem canon1323i6_1983_canon1325_restriction_blocks_lack_of_reason_ground
    (c : OriginalLackOfReasonByCanon1323i6)
    (restriction : c.canon1325RestrictsExemption = true) :
    ¬ OriginalLackOfReasonExemptionByCanon1323i6 c := by
  intro exemption
  exact Bool.noConfusion (restriction.symm.trans exemption.2.2)

theorem canon1323i6_1983_canon1324p1i2_restriction_blocks_lack_of_reason_ground
    (c : OriginalLackOfReasonByCanon1323i6)
    (restriction : c.canon1324p1i2RestrictsExemption = true) :
    ¬ OriginalLackOfReasonExemptionByCanon1323i6 c := by
  intro exemption
  exact Bool.noConfusion (restriction.symm.trans exemption.2.1)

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
  AdjudicativePunishmentScreenByCanon1321p2 a /\ Not (AnyExemptionGroundByCanon1323 g)

theorem canon1323_any_established_exemption_excludes_c1321_punishability
    (a : OffenseAssessment) (g : Canon1323ExemptionGrounds)
    (exemption : AnyExemptionGroundByCanon1323 g) :
    Not (PunishableAfterCanon1323Review a g) := by
  intro punishable
  exact punishable.2 exemption

/-! The original c.1323 retains the same factual types for the six
text-identical grounds. Its item 6 uses the original referenced provisions.
The legal judgments are supplied case facts, not an applicability ruling. -/
structure Canon1323OriginalExemptionGrounds where
  age : AgeExemptionByCanon1323
  ignorance : InculpableIgnoranceByCanon1323i2
  forceOrAccident : PhysicalForceOrFortuitousEventByCanon1323i3
  necessityOrFear : NecessityOrGraveFearByCanon1323i4
  defense : LegitimateDefenseByCanon1323i5
  lackOfReason : OriginalLackOfReasonByCanon1323i6
  mistakenCircumstance : MistakenExemptingCircumstanceByCanon1323i7

def AnyOriginalExemptionGroundByCanon1323 (g : Canon1323OriginalExemptionGrounds) : Prop :=
  ExemptFromPenaltyByCanon1323 g.age ∨
  IgnoranceExemptionByCanon1323i2 g.ignorance ∨
  ForceOrFortuitousExemptionByCanon1323i3 g.forceOrAccident ∨
  NecessityExemptionByCanon1323i4 g.necessityOrFear ∨
  DefenseExemptionByCanon1323i5 g.defense ∨
  OriginalLackOfReasonExemptionByCanon1323i6 g.lackOfReason ∨
  ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7 g.mistakenCircumstance

def PunishableAfterOriginalCanon1323Review
    (a : OffenseAssessment) (g : Canon1323OriginalExemptionGrounds) : Prop :=
  AdjudicativePunishmentScreenByOriginalCanon1321p1 a ∧ ¬ AnyOriginalExemptionGroundByCanon1323 g

theorem canon1323main_1983_established_ground_excludes_penalty
    (a : OffenseAssessment) (g : Canon1323OriginalExemptionGrounds)
    (ground : AnyOriginalExemptionGroundByCanon1323 g) :
    ¬ PunishableAfterOriginalCanon1323Review a g := by
  intro punishable
  exact punishable.2 ground

theorem canon1323i1_1983_under_sixteen_exempt
    (a : AgeExemptionByCanon1323) (underSixteen : a.ageInCompletedYears < 16) :
    ExemptFromPenaltyByCanon1323 a := underSixteen

theorem canon1323i2_1983_inculpable_ignorance_error_or_inadvertence_exempts
    (c : InculpableIgnoranceByCanon1323i2)
    (state : c.unawareOfViolation = true ∨ c.inadvertenceAboutViolation = true ∨
      c.errorAboutViolation = true)
    (withoutFault : c.stateWithoutFault = true) :
    IgnoranceExemptionByCanon1323i2 c := ⟨state, withoutFault⟩

theorem canon1323i3_1983_unforeseeable_or_unavoidable_fortuity_exempts
    (c : PhysicalForceOrFortuitousEventByCanon1323i3)
    (fortuitous : c.actedDueToFortuitousEvent = true)
    (unpreventable : c.couldNotForeseeEvent = true ∨
      c.couldNotAvoidAfterForeseeing = true) :
    ForceOrFortuitousExemptionByCanon1323i3 c :=
  Or.inr ⟨fortuitous, unpreventable⟩

theorem canon1323i4_1983_grave_pressure_retains_both_exclusions
    (c : NecessityOrGraveFearByCanon1323i4)
    (pressure : QualifyingPressureByCanon1323i4 c)
    (notIntrinsicallyEvil : c.actIntrinsicallyEvil = false)
    (noSoulHarm : c.actTendsToHarmSouls = false) :
    NecessityExemptionByCanon1323i4 c :=
  ⟨pressure, notIntrinsicallyEvil, noSoulHarm⟩

theorem canon1323i5_1983_unjust_attack_and_due_moderation_exempt
    (c : LegitimateDefenseByCanon1323i5)
    (defense : c.actedForLawfulSelfDefense = true ∨ c.actedForLawfulDefenseOfAnother = true)
    (attack : c.againstUnjustAggressor = true)
    (moderate : c.dueModerationObserved = true) :
    DefenseExemptionByCanon1323i5 c := ⟨defense, attack, moderate⟩

theorem canon1323i6_1983_lack_of_reason_retains_cross_references
    (c : OriginalLackOfReasonByCanon1323i6)
    (absent : c.useOfReasonAbsent = true)
    (no1324Restriction : c.canon1324p1i2RestrictsExemption = false)
    (no1325Restriction : c.canon1325RestrictsExemption = false) :
    OriginalLackOfReasonExemptionByCanon1323i6 c :=
  ⟨absent, no1324Restriction, no1325Restriction⟩

theorem canon1323i7_1983_inculpable_belief_about_i4_or_i5_exempts
    (c : MistakenExemptingCircumstanceByCanon1323i7)
    (belief : c.believedCircumstanceUnder1323i4OrI5Existed = true)
    (withoutFault : c.beliefWithoutFault = true) :
    ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7 c :=
  ⟨belief, withoutFault⟩

/-! C.1324 §1's additional mitigating circumstances retain their distinct
qualifiers. Only selected exact boundary rules are proved below; the other
listed cases remain source-linked pending review. -/
structure MitigatingFactsByCanon1324p1 where
  imperfectUseOfReason : Bool
  reasonAbsentDueToIntoxication : Bool
  reasonAbsentDueToSimilarMentalDisturbance : Bool
  causingDisturbanceCulpable : Bool
  originalCanon1325RestrictsMitigation : Bool
  revisedCanon1326p1i4RestrictsMitigation : Bool
  actedFromGraveHeatOfPassion : Bool
  passionDidNotPrecedeAndHinderAllDeliberationAndConsent : Bool
  passionVoluntarilyExcited : Bool
  passionVoluntarilyNourished : Bool
  pressureFacts : NecessityOrGraveFearByCanon1323i4
  defenseFacts : LegitimateDefenseByCanon1323i5
  actedAgainstProvoker : Bool
  provocationGrave : Bool
  provocationUnjust : Bool
  erroneousBeliefAboutCircumstanceUnderCanon1323Item4Or5 : Bool
  errorWasCulpable : Bool
  ignoranceOfPenaltyAttachedToLawOrPrecept : Bool
  ignoranceWasWithoutFault : Bool
  imputabilityLessThanFull : Bool
  imputabilityRemainsGrave : Bool

def MitigatesByCanon1324p1i1 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.imperfectUseOfReason = true

def CulpableReasonLossByCanon1324p1i2 (c : MitigatingFactsByCanon1324p1) : Prop :=
  (c.reasonAbsentDueToIntoxication = true ∨
    c.reasonAbsentDueToSimilarMentalDisturbance = true) ∧
    c.causingDisturbanceCulpable = true

-- The original and revised restriction judgments refer to different
-- provisions. Their effects on this case are supplied legal inputs.
def OriginalMitigatesByCanon1324p1i2 (c : MitigatingFactsByCanon1324p1) : Prop :=
  CulpableReasonLossByCanon1324p1i2 c ∧ c.originalCanon1325RestrictsMitigation = false

def MitigatesByCanon1324p1i2 (c : MitigatingFactsByCanon1324p1) : Prop :=
  CulpableReasonLossByCanon1324p1i2 c ∧ c.revisedCanon1326p1i4RestrictsMitigation = false

-- The compound preceding-and-impeding qualifier is a supplied legal/factual
-- judgment, not a rule that interprets the role of partial deliberation.
def MitigatesByCanon1324p1i3 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.actedFromGraveHeatOfPassion = true ∧
    c.passionDidNotPrecedeAndHinderAllDeliberationAndConsent = true ∧
    c.passionVoluntarilyExcited = false ∧ c.passionVoluntarilyNourished = false

def MitigatesByCanon1324p1i5 (c : MitigatingFactsByCanon1324p1) : Prop :=
  QualifyingPressureByCanon1323i4 c.pressureFacts ∧
    (c.pressureFacts.actIntrinsicallyEvil = true ∨
      c.pressureFacts.actTendsToHarmSouls = true)

-- A lawful defensive purpose is distinct from compliant execution:
-- this mitigation ground concerns a failure to keep due moderation.
def MitigatesByCanon1324p1i6 (c : MitigatingFactsByCanon1324p1) : Prop :=
  (c.defenseFacts.actedForLawfulSelfDefense = true ∨
    c.defenseFacts.actedForLawfulDefenseOfAnother = true) ∧
    c.defenseFacts.againstUnjustAggressor = true ∧
    c.defenseFacts.dueModerationObserved = false

def MitigatesByCanon1324p1i7 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.actedAgainstProvoker = true ∧ c.provocationGrave = true ∧ c.provocationUnjust = true

def MitigatesByCanon1324p1i8 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.erroneousBeliefAboutCircumstanceUnderCanon1323Item4Or5 = true /\ c.errorWasCulpable = true

def MitigatesByCanon1324p1i9 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.ignoranceOfPenaltyAttachedToLawOrPrecept = true /\ c.ignoranceWasWithoutFault = true

def MitigatesByCanon1324p1i10 (c : MitigatingFactsByCanon1324p1) : Prop :=
  c.imputabilityLessThanFull = true /\ c.imputabilityRemainsGrave = true

theorem canon1324p1i3_voluntarily_nourished_passion_is_excluded
    (c : MitigatingFactsByCanon1324p1)
    (voluntary : c.passionVoluntarilyNourished = true) :
    ¬ MitigatesByCanon1324p1i3 c := by
  intro mitigation
  exact Bool.noConfusion (voluntary.symm.trans mitigation.2.2.2)

theorem canon1324p1i3_voluntarily_excited_passion_is_excluded
    (c : MitigatingFactsByCanon1324p1)
    (voluntary : c.passionVoluntarilyExcited = true) :
    ¬ MitigatesByCanon1324p1i3 c := by
  intro mitigation
  exact Bool.noConfusion (voluntary.symm.trans mitigation.2.2.1)

theorem canon1324p1i5_without_intrinsic_evil_or_soul_harm_is_not_this_ground
    (c : MitigatingFactsByCanon1324p1)
    (notEvil : c.pressureFacts.actIntrinsicallyEvil = false)
    (noSoulHarm : c.pressureFacts.actTendsToHarmSouls = false) :
    ¬ MitigatesByCanon1324p1i5 c := by
  intro mitigation
  rcases mitigation.2 with evil | harm
  · exact Bool.noConfusion (notEvil.symm.trans evil)
  · exact Bool.noConfusion (noSoulHarm.symm.trans harm)

theorem canon1324p1i5_grave_pressure_with_intrinsic_evil_or_soul_harm_mitigates
    (c : MitigatingFactsByCanon1324p1)
    (pressure : QualifyingPressureByCanon1323i4 c.pressureFacts)
    (excludedAct : c.pressureFacts.actIntrinsicallyEvil = true ∨
      c.pressureFacts.actTendsToHarmSouls = true) :
    MitigatesByCanon1324p1i5 c := ⟨pressure, excludedAct⟩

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
  delictCommitted : Prop
  penaltyPrescribedByLawOrPrecept : Prop
  prescribedPenaltyTempered : Prop
  penanceSubstitutedForPrescribedPenalty : Prop

def MitigationResponseByCanon1324p1.penaltyTemperedOrPenanceSubstituted
    (c : MitigationResponseByCanon1324p1) : Prop :=
  c.prescribedPenaltyTempered ∨ c.penanceSubstitutedForPrescribedPenalty

-- This legacy disjunction uses the revised item-2 condition.
def AnyListedMitigationByCanon1324p1 (c : MitigationResponseByCanon1324p1) : Prop :=
  MitigatesByCanon1324p1i1 c.facts \/ MitigatesByCanon1324p1i2 c.facts \/
    MitigatesByCanon1324p1i3 c.facts \/
    (16 <= c.completedAge /\ c.completedAge < 18) \/
    MitigatesByCanon1324p1i5 c.facts \/ MitigatesByCanon1324p1i6 c.facts \/
    MitigatesByCanon1324p1i7 c.facts \/ MitigatesByCanon1324p1i8 c.facts \/
    MitigatesByCanon1324p1i9 c.facts \/ MitigatesByCanon1324p1i10 c.facts

def ResponseRequiredForListedMitigationByCanon1324p1 (c : MitigationResponseByCanon1324p1) : Prop :=
  c.delictCommitted → c.penaltyPrescribedByLawOrPrecept →
    AnyListedMitigationByCanon1324p1 c → c.penaltyTemperedOrPenanceSubstituted

theorem canon1324p1_listed_ground_requires_tempered_penalty_or_substituted_penance
    (c : MitigationResponseByCanon1324p1)
    (rule : ResponseRequiredForListedMitigationByCanon1324p1 c)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (ground : AnyListedMitigationByCanon1324p1 c) :
    c.penaltyTemperedOrPenanceSubstituted := rule committed prescribed ground

structure OtherMitigationByCanon1324p2 where
  judgeCompetentInThisCase : Prop
  delictCommitted : Prop
  penaltyPrescribedByLawOrPrecept : Prop
  otherCircumstanceDiminishesOffenseGravity : Prop
  judgeTemperedPenalty : Prop
  judgeSubstitutedPenance : Prop

def JudgeMayApplyOtherMitigationByCanon1324p2 (c : OtherMitigationByCanon1324p2) : Prop :=
  c.judgeCompetentInThisCase ∧ c.delictCommitted ∧ c.penaltyPrescribedByLawOrPrecept ∧
    c.otherCircumstanceDiminishesOffenseGravity

theorem canon1324p2_other_gravity_reducing_circumstance_permits_mitigation
    (c : OtherMitigationByCanon1324p2)
    (competent : c.judgeCompetentInThisCase)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (reducesGravity : c.otherCircumstanceDiminishesOffenseGravity) :
    JudgeMayApplyOtherMitigationByCanon1324p2 c :=
  ⟨competent, committed, prescribed, reducesGravity⟩

/-! The listed facts create a mitigation directive; compliance with that
directive is a separate matter. This version-indexed rule shares the ten
grounds across the original and revised texts while leaving the 2021
c.1326 §1 n.4 cross-reference in item 2 as an explicit exclusion. -/
inductive Canon1324TextVersion where
  | original1983 | revised2021
  deriving DecidableEq

inductive ListedMitigationGroundByCanon1324
    (c : MitigationResponseByCanon1324p1) : Canon1324TextVersion → Prop where
  | imperfectReason {version} : MitigatesByCanon1324p1i1 c.facts →
      ListedMitigationGroundByCanon1324 c version
  | originalCulpableDisturbance : OriginalMitigatesByCanon1324p1i2 c.facts →
      ListedMitigationGroundByCanon1324 c .original1983
  | revisedCulpableDisturbance : MitigatesByCanon1324p1i2 c.facts →
      ListedMitigationGroundByCanon1324 c .revised2021
  | gravePassion {version} : MitigatesByCanon1324p1i3 c.facts →
      ListedMitigationGroundByCanon1324 c version
  | minorOverSixteen {version} : (16 ≤ c.completedAge ∧ c.completedAge < 18) →
      ListedMitigationGroundByCanon1324 c version
  | gravePressureWithExcludedAct {version} : MitigatesByCanon1324p1i5 c.facts →
      ListedMitigationGroundByCanon1324 c version
  | excessiveDefense {version} : MitigatesByCanon1324p1i6 c.facts →
      ListedMitigationGroundByCanon1324 c version
  | unjustProvocation {version} : MitigatesByCanon1324p1i7 c.facts →
      ListedMitigationGroundByCanon1324 c version
  | culpableMistake {version} : MitigatesByCanon1324p1i8 c.facts →
      ListedMitigationGroundByCanon1324 c version
  | inculpablePenaltyIgnorance {version} : MitigatesByCanon1324p1i9 c.facts →
      ListedMitigationGroundByCanon1324 c version
  | graveButIncompleteImputability {version} : MitigatesByCanon1324p1i10 c.facts →
      ListedMitigationGroundByCanon1324 c version

inductive MitigationDirectiveByCanon1324
    (version : Canon1324TextVersion)
    (c : MitigationResponseByCanon1324p1) : Prop where
  | fromListedGround : c.delictCommitted → c.penaltyPrescribedByLawOrPrecept →
      ListedMitigationGroundByCanon1324 c version → MitigationDirectiveByCanon1324 version c

def MitigationDirectiveCompliedWithByCanon1324
    (version : Canon1324TextVersion)
    (c : MitigationResponseByCanon1324p1) : Prop :=
  MitigationDirectiveByCanon1324 version c ∧
    c.penaltyTemperedOrPenanceSubstituted

theorem canon1324p1_1983_listed_ground_creates_mitigation_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (ground : ListedMitigationGroundByCanon1324 c .original1983) :
    MitigationDirectiveByCanon1324 .original1983 c :=
  .fromListedGround committed prescribed ground

theorem canon1324p1_1983_mitigation_does_not_erase_established_liability
    (a : OffenseAssessment)
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (liable : AdjudicativePunishmentScreenByOriginalCanon1321p1 a)
    (ground : ListedMitigationGroundByCanon1324 c .original1983) :
    AdjudicativePunishmentScreenByOriginalCanon1321p1 a ∧
      MitigationDirectiveByCanon1324 .original1983 c :=
  ⟨liable, .fromListedGround committed prescribed ground⟩

theorem canon1324p1_2021_listed_ground_creates_mitigation_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (ground : ListedMitigationGroundByCanon1324 c .revised2021) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  .fromListedGround committed prescribed ground

theorem canon1324p1_untempered_unsubstituted_response_fails_directive
    (version : Canon1324TextVersion)
    (c : MitigationResponseByCanon1324p1)
    (noResponse : ¬ c.penaltyTemperedOrPenanceSubstituted) :
    ¬ MitigationDirectiveCompliedWithByCanon1324 version c := by
  intro complied
  exact noResponse complied.2

theorem canon1324p1_no_committed_delict_no_mitigation_directive
    (version : Canon1324TextVersion)
    (c : MitigationResponseByCanon1324p1)
    (notCommitted : ¬ c.delictCommitted) :
    ¬ MitigationDirectiveByCanon1324 version c := by
  intro directive
  cases directive with
  | fromListedGround committed _ _ => exact notCommitted committed

theorem canon1324p1_no_prescribed_penalty_no_mitigation_directive
    (version : Canon1324TextVersion)
    (c : MitigationResponseByCanon1324p1)
    (notPrescribed : ¬ c.penaltyPrescribedByLawOrPrecept) :
    ¬ MitigationDirectiveByCanon1324 version c := by
  intro directive
  cases directive with
  | fromListedGround _ prescribed _ => exact notPrescribed prescribed

theorem canon1324p1i1_1983_imperfect_reason_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i1 c.facts) :
    MitigationDirectiveByCanon1324 .original1983 c :=
  .fromListedGround committed prescribed (.imperfectReason h)

theorem canon1324p1i2_1983_culpable_disturbance_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : OriginalMitigatesByCanon1324p1i2 c.facts) :
    MitigationDirectiveByCanon1324 .original1983 c :=
  .fromListedGround committed prescribed (.originalCulpableDisturbance h)

theorem canon1324p1i3_1983_grave_unexcited_passion_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i3 c.facts) :
    MitigationDirectiveByCanon1324 .original1983 c :=
  .fromListedGround committed prescribed (.gravePassion h)

theorem canon1324p1i4_1983_minor_over_sixteen_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : 16 ≤ c.completedAge ∧ c.completedAge < 18) :
    MitigationDirectiveByCanon1324 .original1983 c :=
  .fromListedGround committed prescribed (.minorOverSixteen h)

theorem canon1324p1i5_1983_grave_pressure_with_excluded_act_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i5 c.facts) :
    MitigationDirectiveByCanon1324 .original1983 c :=
  .fromListedGround committed prescribed (.gravePressureWithExcludedAct h)

theorem canon1324p1i6_1983_excessive_defense_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i6 c.facts) :
    MitigationDirectiveByCanon1324 .original1983 c :=
  .fromListedGround committed prescribed (.excessiveDefense h)

theorem canon1324p1i7_1983_unjust_provocation_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i7 c.facts) :
    MitigationDirectiveByCanon1324 .original1983 c :=
  .fromListedGround committed prescribed (.unjustProvocation h)

theorem canon1324p1i8_1983_culpable_mistake_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i8 c.facts) :
    MitigationDirectiveByCanon1324 .original1983 c :=
  .fromListedGround committed prescribed (.culpableMistake h)

theorem canon1324p1i9_1983_inculpable_penalty_ignorance_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i9 c.facts) :
    MitigationDirectiveByCanon1324 .original1983 c :=
  .fromListedGround committed prescribed (.inculpablePenaltyIgnorance h)

theorem canon1324p1i10_1983_grave_incomplete_imputability_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i10 c.facts) :
    MitigationDirectiveByCanon1324 .original1983 c :=
  .fromListedGround committed prescribed (.graveButIncompleteImputability h)

theorem canon1324p1i1_2021_imperfect_reason_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i1 c.facts) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  .fromListedGround committed prescribed (.imperfectReason h)

theorem canon1324p1i2_2021_culpable_disturbance_without_aggravator_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i2 c.facts) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  .fromListedGround committed prescribed (.revisedCulpableDisturbance h)

theorem canon1324p1i3_2021_grave_unexcited_passion_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i3 c.facts) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  .fromListedGround committed prescribed (.gravePassion h)

theorem canon1324p1i4_2021_minor_over_sixteen_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : 16 ≤ c.completedAge ∧ c.completedAge < 18) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  .fromListedGround committed prescribed (.minorOverSixteen h)

theorem canon1324p1i5_2021_grave_pressure_with_excluded_act_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i5 c.facts) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  .fromListedGround committed prescribed (.gravePressureWithExcludedAct h)

theorem canon1324p1i6_2021_excessive_defense_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i6 c.facts) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  .fromListedGround committed prescribed (.excessiveDefense h)

theorem canon1324p1i7_2021_unjust_provocation_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i7 c.facts) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  .fromListedGround committed prescribed (.unjustProvocation h)

theorem canon1324p1i8_2021_culpable_mistake_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i8 c.facts) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  .fromListedGround committed prescribed (.culpableMistake h)

theorem canon1324p1i9_2021_inculpable_penalty_ignorance_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i9 c.facts) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  .fromListedGround committed prescribed (.inculpablePenaltyIgnorance h)

theorem canon1324p1i10_2021_grave_incomplete_imputability_creates_directive
    (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (h : MitigatesByCanon1324p1i10 c.facts) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  .fromListedGround committed prescribed (.graveButIncompleteImputability h)

inductive OtherMitigationPermissionByCanon1324p2
    (c : OtherMitigationByCanon1324p2) : Prop where
  | reducedGravity : JudgeMayApplyOtherMitigationByCanon1324p2 c →
      OtherMitigationPermissionByCanon1324p2 c

theorem canon1324p2_1983_other_gravity_reducing_circumstance_permits_judge
    (c : OtherMitigationByCanon1324p2)
    (competent : c.judgeCompetentInThisCase)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (reducesGravity : c.otherCircumstanceDiminishesOffenseGravity) :
    OtherMitigationPermissionByCanon1324p2 c :=
  .reducedGravity ⟨competent, committed, prescribed, reducesGravity⟩

theorem canon1324p2_2021_other_gravity_reducing_circumstance_permits_judge
    (c : OtherMitigationByCanon1324p2)
    (competent : c.judgeCompetentInThisCase)
    (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (reducesGravity : c.otherCircumstanceDiminishesOffenseGravity) :
    OtherMitigationPermissionByCanon1324p2 c :=
  .reducedGravity ⟨competent, committed, prescribed, reducesGravity⟩

-- The original §3 supplies one exclusion ground for automatic binding.
-- Its absence does not establish that an automatic penalty was incurred.
def OriginalLataeExclusionGroundByCanon1324p3
    (c : MitigationResponseByCanon1324p1)
    (mode : PenaltyMode) : Prop :=
  mode = .lataeSententiae ∧ c.delictCommitted ∧
    ListedMitigationGroundByCanon1324 c .original1983

theorem canon1324p3_1983_listed_mitigation_precludes_automatic_binding
    (c : MitigationResponseByCanon1324p1)
    (mode : PenaltyMode) (automatic : mode = .lataeSententiae)
    (committed : c.delictCommitted)
    (ground : ListedMitigationGroundByCanon1324 c .original1983) :
    OriginalLataeExclusionGroundByCanon1324p3 c mode :=
  ⟨automatic, committed, ground⟩

structure ListedMitigationOutcomeByCanon1324p3 where
  mitigationCase : MitigationResponseByCanon1324p1
  mode : PenaltyMode
  purposeRepentance : Prop
  purposeRepairScandal : Prop
  milderPenaltyImposed : Prop
  penanceApplied : Prop

-- Exclusion of automatic binding is independent of the optional response.
def RevisedLataeExclusionGroundByCanon1324p3 (c : ListedMitigationOutcomeByCanon1324p3) : Prop :=
  c.mode = .lataeSententiae ∧ c.mitigationCase.delictCommitted ∧
    ListedMitigationGroundByCanon1324 c.mitigationCase .revised2021

-- In that automatic-penalty setting the revised text permits a milder
-- penalty or penance for either specified purpose; no exercise is inferred.
def MilderPenaltyOrPenancePermittedByCanon1324p3 (c : ListedMitigationOutcomeByCanon1324p3) : Prop :=
  RevisedLataeExclusionGroundByCanon1324p3 c ∧
    (c.purposeRepentance ∨ c.purposeRepairScandal)

theorem canon1324p3_2021_listed_mitigation_precludes_automatic_binding
    (c : ListedMitigationOutcomeByCanon1324p3)
    (automatic : c.mode = .lataeSententiae)
    (committed : c.mitigationCase.delictCommitted)
    (ground : ListedMitigationGroundByCanon1324 c.mitigationCase .revised2021) :
    RevisedLataeExclusionGroundByCanon1324p3 c :=
  ⟨automatic, committed, ground⟩

theorem canon1324p3_2021_milder_response_permitted_for_either_purpose
    (c : ListedMitigationOutcomeByCanon1324p3)
    (exclusion : RevisedLataeExclusionGroundByCanon1324p3 c)
    (purpose : c.purposeRepentance ∨ c.purposeRepairScandal) :
    MilderPenaltyOrPenancePermittedByCanon1324p3 c := ⟨exclusion, purpose⟩

theorem canon1324p3_2021_no_named_purpose_blocks_milder_response_permission
    (c : ListedMitigationOutcomeByCanon1324p3)
    (notRepentance : ¬ c.purposeRepentance)
    (notRepair : ¬ c.purposeRepairScandal) :
    ¬ MilderPenaltyOrPenancePermittedByCanon1324p3 c := by
  intro permitted
  exact permitted.2.elim notRepentance notRepair

/-! C.1339 models penal remedies as preventive and documented acts. The
warnings/corrections, later precept, and vigilance decree remain distinct. -/
structure RemedyOrdinaryActorByCanon1339 where
  ordinaryIdentity : Nat
  actingPersonIdentity : Nat
  ordinaryCompetentForThisRemedy : Prop
  actingPersonMandatedByOrdinaryForThisRemedy : Prop

def OrdinaryActsPersonallyOrThroughAnotherByCanon1339 (c : RemedyOrdinaryActorByCanon1339) : Prop :=
  c.ordinaryCompetentForThisRemedy ∧
    (c.actingPersonIdentity = c.ordinaryIdentity ∨ c.actingPersonMandatedByOrdinaryForThisRemedy)

structure WarningCaseByCanon1339p1 where
  actor : RemedyOrdinaryActorByCanon1339
  warningSubjectIdentity : Nat
  subjectInProximateOpportunityToOffend : Prop
  completedInvestigation : Option Nat
  suspicionSourceInvestigation : Option Nat
  suspectedPersonIdentity : Nat
  graveSuspicionOfCommittedOffense : Prop

def InvestigatedGraveSuspicionByCanon1339p1 (c : WarningCaseByCanon1339p1) : Prop :=
  ∃ investigation, c.completedInvestigation = some investigation ∧
    c.suspicionSourceInvestigation = some investigation ∧
    c.suspectedPersonIdentity = c.warningSubjectIdentity ∧
    c.graveSuspicionOfCommittedOffense

def WarningPermittedByCanon1339p1 (c : WarningCaseByCanon1339p1) : Prop :=
  OrdinaryActsPersonallyOrThroughAnotherByCanon1339 c.actor ∧
    (c.subjectInProximateOpportunityToOffend ∨ InvestigatedGraveSuspicionByCanon1339p1 c)

structure CorrectionCaseByCanon1339p2 where
  competentOrdinaryForThisCorrection : Prop
  personToBeCorrectedIdentity : Nat
  conductPersonIdentity : Nat
  conductFactIdentity : Nat
  scandalArisesFromConduct : Prop
  graveDisruptionOfOrderArisesFromConduct : Prop
  adaptationAssessedPersonIdentity : Nat
  adaptationAssessedFactIdentity : Nat
  modeAdaptedToParticularPersonConditions : Prop
  modeAdaptedToParticularFactConditions : Prop

def CorrectionGroundByCanon1339p2 (c : CorrectionCaseByCanon1339p2) : Prop :=
  c.conductPersonIdentity = c.personToBeCorrectedIdentity ∧
    (c.scandalArisesFromConduct ∨ c.graveDisruptionOfOrderArisesFromConduct)

def CorrectionModeAdaptedByCanon1339p2 (c : CorrectionCaseByCanon1339p2) : Prop :=
  c.adaptationAssessedPersonIdentity = c.personToBeCorrectedIdentity ∧
    c.adaptationAssessedFactIdentity = c.conductFactIdentity ∧
    c.modeAdaptedToParticularPersonConditions ∧ c.modeAdaptedToParticularFactConditions

def CorrectionPermittedByCanon1339p2 (c : CorrectionCaseByCanon1339p2) : Prop :=
  c.competentOrdinaryForThisCorrection ∧ CorrectionGroundByCanon1339p2 c ∧
    CorrectionModeAdaptedByCanon1339p2 c

inductive RecordedRemedyKindByCanon1339p3 where
  | warning | correction | other
  deriving DecidableEq, Repr

structure RemedyRecordCaseByCanon1339p3 where
  remedyIdentity : Nat
  remedyKind : RecordedRemedyKindByCanon1339p3
  remedyActuallyOccurred : Prop
  relevantCuriaIdentity : Nat
  documentExists : Nat → Prop
  documentEvidencesRemedy : Nat → Nat → Prop
  documentKeptInSecretArchiveOfCuria : Nat → Nat → Prop

def RemedyRecordRequiredByCanon1339p3 (c : RemedyRecordCaseByCanon1339p3) : Prop :=
  c.remedyActuallyOccurred ∧ (c.remedyKind = .warning ∨ c.remedyKind = .correction)

/-- At least one actual document establishes this remedy and is preserved in
the relevant curia's secret archive; other records cannot fulfill this duty. -/
def RemedyHasRequiredRecordByCanon1339p3 (c : RemedyRecordCaseByCanon1339p3) : Prop :=
  ∃ document, c.documentExists document ∧ c.documentEvidencesRemedy document c.remedyIdentity ∧
    c.documentKeptInSecretArchiveOfCuria document c.relevantCuriaIdentity

def RemedyRecordDutyUnfulfilledByCanon1339p3 (c : RemedyRecordCaseByCanon1339p3) : Prop :=
  RemedyRecordRequiredByCanon1339p3 c ∧ ¬ RemedyHasRequiredRecordByCanon1339p3 c

structure PenalPreceptEscalationCaseByCanon1339p4 where
  ordinaryIdentity : Nat
  competentOrdinaryForThisSubject : Prop
  subjectIdentity : Nat
  remedyKind : Nat → RecordedRemedyKindByCanon1339p3
  remedyActuallyMadeToPerson : Nat → Nat → Prop
  remedyProvedIneffectiveForThisCase : Nat → Prop
  noEffectCanBeExpectedFromWarningOrCorrectionOfSubject : Prop
  penalPreceptIssuedByOrdinaryToPerson : Nat → Nat → Nat → Prop
  penalPreceptAccuratelyPrescribesRequiredOrAvoidedConduct : Nat → Prop

def FailedRemedyGroundByCanon1339p4 (c : PenalPreceptEscalationCaseByCanon1339p4) : Prop :=
  ∃ remedy, (c.remedyKind remedy = .warning ∨ c.remedyKind remedy = .correction) ∧
    c.remedyActuallyMadeToPerson remedy c.subjectIdentity ∧
    c.remedyProvedIneffectiveForThisCase remedy

def PenalPreceptRequiredByCanon1339p4 (c : PenalPreceptEscalationCaseByCanon1339p4) : Prop :=
  c.competentOrdinaryForThisSubject ∧
    (FailedRemedyGroundByCanon1339p4 c ∨ c.noEffectCanBeExpectedFromWarningOrCorrectionOfSubject)

def PenalPreceptResponseSatisfiesByCanon1339p4
    (c : PenalPreceptEscalationCaseByCanon1339p4) : Prop :=
  ∃ precept, c.penalPreceptIssuedByOrdinaryToPerson precept c.ordinaryIdentity c.subjectIdentity ∧
    c.penalPreceptAccuratelyPrescribesRequiredOrAvoidedConduct precept

def PenalPreceptDutyUnfulfilledByCanon1339p4 (c : PenalPreceptEscalationCaseByCanon1339p4) : Prop :=
  PenalPreceptRequiredByCanon1339p4 c ∧ ¬ PenalPreceptResponseSatisfiesByCanon1339p4 c

structure VigilanceCaseByCanon1339p5 where
  ordinaryIdentity : Nat
  competentOrdinaryForThisSubject : Prop
  subjectIdentity : Nat
  gravityOfCaseRequiresVigilance : Prop
  subjectInDangerOfRelapse : Prop
  subjectAlreadyHasLawfullyImposedOrDeclaredPenalty : Prop
  singularDecreeIssuedByOrdinaryForPerson : Nat → Nat → Nat → Prop
  vigilanceMeasureDeterminedByDecree : Nat → Nat → Prop
  personActuallySubjectedToVigilanceMeasure : Nat → Nat → Prop

def VigilanceRequiredByCanon1339p5 (c : VigilanceCaseByCanon1339p5) : Prop :=
  c.competentOrdinaryForThisSubject ∧ c.gravityOfCaseRequiresVigilance

def VigilanceRelapseEmphasisByCanon1339p5 (c : VigilanceCaseByCanon1339p5) : Prop :=
  VigilanceRequiredByCanon1339p5 c ∧ c.subjectInDangerOfRelapse

def VigilanceResponseSatisfiesByCanon1339p5 (c : VigilanceCaseByCanon1339p5) : Prop :=
  ∃ decree measure,
    c.singularDecreeIssuedByOrdinaryForPerson decree c.ordinaryIdentity c.subjectIdentity ∧
    c.vigilanceMeasureDeterminedByDecree decree measure ∧
    c.personActuallySubjectedToVigilanceMeasure c.subjectIdentity measure

def VigilanceDutyUnfulfilledByCanon1339p5 (c : VigilanceCaseByCanon1339p5) : Prop :=
  VigilanceRequiredByCanon1339p5 c ∧ ¬ VigilanceResponseSatisfiesByCanon1339p5 c

theorem canon1339p1_no_proximity_or_investigated_suspicion_no_warning_route
    (c : WarningCaseByCanon1339p1)
    (noOpportunity : ¬ c.subjectInProximateOpportunityToOffend)
    (noSuspicion : ¬ InvestigatedGraveSuspicionByCanon1339p1 c) :
    ¬ WarningPermittedByCanon1339p1 c :=
  fun warning => warning.2.elim noOpportunity noSuspicion

theorem canon1339p1_warning_permission_requires_ordinary_or_mandated_actor
    (c : WarningCaseByCanon1339p1) (warning : WarningPermittedByCanon1339p1 c) :
    OrdinaryActsPersonallyOrThroughAnotherByCanon1339 c.actor :=
  warning.1

theorem canon1339p1_ordinary_may_warn_on_either_source_ground
    (c : WarningCaseByCanon1339p1)
    (actor : OrdinaryActsPersonallyOrThroughAnotherByCanon1339 c.actor)
    (route : c.subjectInProximateOpportunityToOffend ∨ InvestigatedGraveSuspicionByCanon1339p1 c) :
    WarningPermittedByCanon1339p1 c :=
  ⟨actor, route⟩

theorem canon1339p2_scandal_or_grave_disturbance_allows_adapted_correction
    (c : CorrectionCaseByCanon1339p2)
    (ordinary : c.competentOrdinaryForThisCorrection)
    (ground : CorrectionGroundByCanon1339p2 c)
    (adapted : CorrectionModeAdaptedByCanon1339p2 c) :
    CorrectionPermittedByCanon1339p2 c := ⟨ordinary, ground, adapted⟩

theorem canon1339p2_wrong_person_or_fact_no_source_correction_permission
    (c : CorrectionCaseByCanon1339p2)
    (missing : ¬ CorrectionGroundByCanon1339p2 c ∨ ¬ CorrectionModeAdaptedByCanon1339p2 c) :
    ¬ CorrectionPermittedByCanon1339p2 c :=
  fun permitted => missing.elim (fun h => h permitted.2.1) (fun h => h permitted.2.2)

theorem canon1339p3_undocumented_warning_or_correction_lacks_required_record
    (c : RemedyRecordCaseByCanon1339p3)
    (required : RemedyRecordRequiredByCanon1339p3 c)
    (noRecord : ¬ RemedyHasRequiredRecordByCanon1339p3 c) :
    RemedyRecordDutyUnfulfilledByCanon1339p3 c := ⟨required, noRecord⟩

theorem canon1339p3_same_document_and_relevant_secret_archive_fulfils_record_requirement
    (c : RemedyRecordCaseByCanon1339p3) (document : Nat)
    (existsDocument : c.documentExists document)
    (evidences : c.documentEvidencesRemedy document c.remedyIdentity)
    (kept : c.documentKeptInSecretArchiveOfCuria document c.relevantCuriaIdentity) :
    RemedyHasRequiredRecordByCanon1339p3 c :=
  ⟨document, existsDocument, evidences, kept⟩

theorem canon1339p1_1983_proximity_or_investigated_suspicion_allows_warning
    (c : WarningCaseByCanon1339p1)
    (actor : OrdinaryActsPersonallyOrThroughAnotherByCanon1339 c.actor)
    (route : c.subjectInProximateOpportunityToOffend ∨ InvestigatedGraveSuspicionByCanon1339p1 c) :
    WarningPermittedByCanon1339p1 c :=
  canon1339p1_ordinary_may_warn_on_either_source_ground c actor route

theorem canon1339p2_1983_scandal_or_grave_disturbance_allows_adapted_correction
    (c : CorrectionCaseByCanon1339p2)
    (ordinary : c.competentOrdinaryForThisCorrection)
    (ground : CorrectionGroundByCanon1339p2 c)
    (adapted : CorrectionModeAdaptedByCanon1339p2 c) :
    CorrectionPermittedByCanon1339p2 c :=
  canon1339p2_scandal_or_grave_disturbance_allows_adapted_correction c ordinary ground adapted

theorem canon1339p3_1983_warning_or_correction_must_have_secret_record
    (c : RemedyRecordCaseByCanon1339p3)
    (occurred : c.remedyActuallyOccurred)
    (kind : c.remedyKind = .warning ∨ c.remedyKind = .correction) :
    RemedyRecordRequiredByCanon1339p3 c := ⟨occurred, kind⟩

theorem canon1339p3_2021_warning_or_correction_must_have_secret_record
    (c : RemedyRecordCaseByCanon1339p3)
    (occurred : c.remedyActuallyOccurred)
    (kind : c.remedyKind = .warning ∨ c.remedyKind = .correction) :
    RemedyRecordRequiredByCanon1339p3 c := ⟨occurred, kind⟩

theorem canon1339p4_ordinary_must_issue_precise_penal_precept_on_either_ground
    (c : PenalPreceptEscalationCaseByCanon1339p4)
    (ordinary : c.competentOrdinaryForThisSubject)
    (ground : FailedRemedyGroundByCanon1339p4 c ∨ c.noEffectCanBeExpectedFromWarningOrCorrectionOfSubject) :
    PenalPreceptRequiredByCanon1339p4 c := ⟨ordinary, ground⟩

theorem canon1339p4_no_failed_remedy_and_no_futility_review_no_duty_under_this_clause
    (c : PenalPreceptEscalationCaseByCanon1339p4)
    (noFailed : ¬ FailedRemedyGroundByCanon1339p4 c)
    (noFutility : ¬ c.noEffectCanBeExpectedFromWarningOrCorrectionOfSubject) :
    ¬ PenalPreceptRequiredByCanon1339p4 c :=
  fun required => required.2.elim noFailed noFutility

theorem canon1339p4_unfulfilled_duty_without_precise_issued_precept
    (c : PenalPreceptEscalationCaseByCanon1339p4)
    (required : PenalPreceptRequiredByCanon1339p4 c)
    (noResponse : ¬ PenalPreceptResponseSatisfiesByCanon1339p4 c) :
    PenalPreceptDutyUnfulfilledByCanon1339p4 c := ⟨required, noResponse⟩

theorem canon1339p4_response_requires_actual_precise_precept_to_this_subject
    (c : PenalPreceptEscalationCaseByCanon1339p4)
    (precept : Nat)
    (issued : c.penalPreceptIssuedByOrdinaryToPerson precept c.ordinaryIdentity c.subjectIdentity)
    (precise : c.penalPreceptAccuratelyPrescribesRequiredOrAvoidedConduct precept) :
    PenalPreceptResponseSatisfiesByCanon1339p4 c := ⟨precept, issued, precise⟩

theorem canon1339p5_gravity_requires_vigilance_even_without_relapse_ground
    (c : VigilanceCaseByCanon1339p5)
    (ordinary : c.competentOrdinaryForThisSubject)
    (gravity : c.gravityOfCaseRequiresVigilance) :
    VigilanceRequiredByCanon1339p5 c := ⟨ordinary, gravity⟩

theorem canon1339p5_relapse_emphasizes_gravity_based_vigilance
    (c : VigilanceCaseByCanon1339p5)
    (required : VigilanceRequiredByCanon1339p5 c)
    (relapse : c.subjectInDangerOfRelapse) :
    VigilanceRelapseEmphasisByCanon1339p5 c := ⟨required, relapse⟩

theorem canon1339p5_vigilance_required_even_after_penalty
    (c : VigilanceCaseByCanon1339p5)
    (ordinary : c.competentOrdinaryForThisSubject)
    (gravity : c.gravityOfCaseRequiresVigilance)
    (_penalty : c.subjectAlreadyHasLawfullyImposedOrDeclaredPenalty) :
    VigilanceRequiredByCanon1339p5 c := ⟨ordinary, gravity⟩

theorem canon1339p5_same_person_and_decree_determined_measure_response
    (c : VigilanceCaseByCanon1339p5) (decree measure : Nat)
    (issued : c.singularDecreeIssuedByOrdinaryForPerson decree c.ordinaryIdentity c.subjectIdentity)
    (determined : c.vigilanceMeasureDeterminedByDecree decree measure)
    (subjected : c.personActuallySubjectedToVigilanceMeasure c.subjectIdentity measure) :
    VigilanceResponseSatisfiesByCanon1339p5 c := ⟨decree, measure, issued, determined, subjected⟩

theorem canon1339p5_gravity_based_duty_persists_without_actual_vigilance_response
    (c : VigilanceCaseByCanon1339p5)
    (required : VigilanceRequiredByCanon1339p5 c)
    (noResponse : ¬ VigilanceResponseSatisfiesByCanon1339p5 c) :
    VigilanceDutyUnfulfilledByCanon1339p5 c := ⟨required, noResponse⟩

/-! C.1328 distinguishes an unconsummated attempt from an offense completed
against the will of the actor; voluntary desistance and resulting harm remain
separate outcome facts under §2. -/
structure AttemptedOffenseByCanon1328 where
  actDirectedToCommittingOffense : Bool
  omissionDirectedToCommittingOffense : Bool
  offenseCompleted : Bool
  failureToCompleteWasAgainstActorWill : Bool
  completedOffensePenaltyPrescribed : Bool
  applicableLawProvidesOtherwiseForThisAttempt : Bool
  applicablePreceptProvidesOtherwiseForThisAttempt : Bool
  directedActNaturallyLeadsToExecution : Bool
  directedOmissionNaturallyLeadsToExecution : Bool
  spontaneouslyDesistedFromStartedExecution : Bool
  scandalResultedFromThisAttempt : Bool
  otherGraveDamageResultedFromThisAttempt : Bool
  qualifyingDangerResultedFromThisAttempt : Bool

def ActOrOmissionDirectedToOffenseByCanon1328 (c : AttemptedOffenseByCanon1328) : Prop :=
  c.actDirectedToCommittingOffense = true ∨ c.omissionDirectedToCommittingOffense = true

/-- The positive proposition records the local exclusion from the penalty
prescribed for consummation. The absence of this exclusion does not establish
liability. Applicable contrary law and precept judgments are case facts. -/
def FailedAttemptProtectedByCanon1328p1 (c : AttemptedOffenseByCanon1328) : Prop :=
  ActOrOmissionDirectedToOffenseByCanon1328 c ∧ c.offenseCompleted = false ∧
    c.failureToCompleteWasAgainstActorWill = true ∧ c.completedOffensePenaltyPrescribed = true ∧
    c.applicableLawProvidesOtherwiseForThisAttempt = false ∧
    c.applicablePreceptProvidesOtherwiseForThisAttempt = false

def AttemptExecutionGroundByCanon1328p2 (c : AttemptedOffenseByCanon1328) : Prop :=
  c.offenseCompleted = false ∧
    ((c.actDirectedToCommittingOffense = true ∧ c.directedActNaturallyLeadsToExecution = true) ∨
      (c.omissionDirectedToCommittingOffense = true ∧ c.directedOmissionNaturallyLeadsToExecution = true))

def PenalRemedyOrPenancePossibleByCanon1328p2 (c : AttemptedOffenseByCanon1328) : Prop :=
  AttemptExecutionGroundByCanon1328p2 c ∧ c.spontaneouslyDesistedFromStartedExecution = false

inductive AttemptResponseByCanon1328p2 where
  | penalRemedy
  | penance
  deriving DecidableEq

inductive AttemptResponsePermittedByCanon1328p2
    (c : AttemptedOffenseByCanon1328) : AttemptResponseByCanon1328p2 → Prop where
  | remedy : PenalRemedyOrPenancePossibleByCanon1328p2 c →
      AttemptResponsePermittedByCanon1328p2 c .penalRemedy
  | penance : PenalRemedyOrPenancePossibleByCanon1328p2 c →
      AttemptResponsePermittedByCanon1328p2 c .penance

/-- Gravity and the scope of qualifying danger are supplied source-relative
classifications; the three factual routes are kept distinct. -/
def ResultingHarmGroundByCanon1328p2 (c : AttemptedOffenseByCanon1328) : Prop :=
  c.scandalResultedFromThisAttempt = true ∨ c.otherGraveDamageResultedFromThisAttempt = true ∨
    c.qualifyingDangerResultedFromThisAttempt = true

def LesserPenaltyPossibleOnHarmByCanon1328p2 (c : AttemptedOffenseByCanon1328) : Prop :=
  AttemptExecutionGroundByCanon1328p2 c ∧ ResultingHarmGroundByCanon1328p2 c ∧
    c.completedOffensePenaltyPrescribed = true

structure LesserPenaltyChoiceByCanon1328p2 where
  facts : AttemptedOffenseByCanon1328
  justPenaltySelected : Bool
  selectedPenaltyLighterThanCompletedPenalty : Bool

def LesserPenaltyChoicePermittedByCanon1328p2 (c : LesserPenaltyChoiceByCanon1328p2) : Prop :=
  LesserPenaltyPossibleOnHarmByCanon1328p2 c.facts /\
    c.justPenaltySelected = true /\
    c.selectedPenaltyLighterThanCompletedPenalty = true

theorem canon1328p1_uncompleted_attempt_not_penalized_as_completed_without_exception
    (c : AttemptedOffenseByCanon1328)
    (directed : ActOrOmissionDirectedToOffenseByCanon1328 c)
    (notCompleted : c.offenseCompleted = false)
    (againstWill : c.failureToCompleteWasAgainstActorWill = true)
    (prescribed : c.completedOffensePenaltyPrescribed = true)
    (noLawException : c.applicableLawProvidesOtherwiseForThisAttempt = false)
    (noPreceptException : c.applicablePreceptProvidesOtherwiseForThisAttempt = false) :
    FailedAttemptProtectedByCanon1328p1 c :=
  ⟨directed, notCompleted, againstWill, prescribed, noLawException, noPreceptException⟩

theorem canon1328p1_voluntary_failure_does_not_meet_involuntary_attempt_protection
    (c : AttemptedOffenseByCanon1328)
    (voluntary : c.failureToCompleteWasAgainstActorWill = false) :
    ¬ FailedAttemptProtectedByCanon1328p1 c := by
  simp [FailedAttemptProtectedByCanon1328p1, voluntary]

theorem canon1328p1_applicable_contrary_law_or_precept_blocks_this_exclusion
    (c : AttemptedOffenseByCanon1328)
    (exception : c.applicableLawProvidesOtherwiseForThisAttempt = true ∨
      c.applicablePreceptProvidesOtherwiseForThisAttempt = true) :
    ¬ FailedAttemptProtectedByCanon1328p1 c := by
  rcases exception with law | precept
  · simp [FailedAttemptProtectedByCanon1328p1, law]
  · simp [FailedAttemptProtectedByCanon1328p1, precept]

theorem canon1328p2_attempt_permits_either_remedy_or_penance
    (c : AttemptedOffenseByCanon1328)
    (execution : AttemptExecutionGroundByCanon1328p2 c)
    (notDesisted : c.spontaneouslyDesistedFromStartedExecution = false) :
    AttemptResponsePermittedByCanon1328p2 c .penalRemedy ∧
      AttemptResponsePermittedByCanon1328p2 c .penance :=
  ⟨.remedy ⟨execution, notDesisted⟩, .penance ⟨execution, notDesisted⟩⟩

theorem canon1328p2_voluntary_desistance_without_harm_blocks_this_penal_remedy_route
    (c : AttemptedOffenseByCanon1328)
    (desisted : c.spontaneouslyDesistedFromStartedExecution = true)
    (noHarm : ¬ ResultingHarmGroundByCanon1328p2 c) :
    ¬ PenalRemedyOrPenancePossibleByCanon1328p2 c ∧
      ¬ LesserPenaltyPossibleOnHarmByCanon1328p2 c := by
  constructor
  · simp [PenalRemedyOrPenancePossibleByCanon1328p2, desisted]
  · intro lesser
    exact noHarm lesser.2.1

theorem canon1328p2_harm_after_desistance_allows_lesser_route_and_blocks_remedy_or_penance
    (c : AttemptedOffenseByCanon1328)
    (directed : AttemptExecutionGroundByCanon1328p2 c)
    (desisted : c.spontaneouslyDesistedFromStartedExecution = true)
    (harm : ResultingHarmGroundByCanon1328p2 c)
    (prescribed : c.completedOffensePenaltyPrescribed = true) :
    LesserPenaltyPossibleOnHarmByCanon1328p2 c ∧
      ¬ PenalRemedyOrPenancePossibleByCanon1328p2 c := by
  refine ⟨⟨directed, harm, prescribed⟩, ?_⟩
  simp [PenalRemedyOrPenancePossibleByCanon1328p2, desisted]

theorem canon1328p2_harm_route_is_available_with_either_desistance_status
    (c : AttemptedOffenseByCanon1328)
    (directed : AttemptExecutionGroundByCanon1328p2 c)
    (harm : ResultingHarmGroundByCanon1328p2 c)
    (prescribed : c.completedOffensePenaltyPrescribed = true) :
    LesserPenaltyPossibleOnHarmByCanon1328p2
      {c with spontaneouslyDesistedFromStartedExecution := true} ∧
      LesserPenaltyPossibleOnHarmByCanon1328p2
      {c with spontaneouslyDesistedFromStartedExecution := false} :=
  ⟨⟨directed, harm, prescribed⟩, ⟨directed, harm, prescribed⟩⟩

theorem canon1328p2_completed_offense_is_outside_attempt_response_routes
    (c : AttemptedOffenseByCanon1328) (completed : c.offenseCompleted = true) :
    ¬ PenalRemedyOrPenancePossibleByCanon1328p2 c ∧
      ¬ LesserPenaltyPossibleOnHarmByCanon1328p2 c := by
  simp [PenalRemedyOrPenancePossibleByCanon1328p2, LesserPenaltyPossibleOnHarmByCanon1328p2,
    AttemptExecutionGroundByCanon1328p2, completed]

theorem canon1328p2_non_lighter_penalty_is_outside_the_harm_route
    (c : LesserPenaltyChoiceByCanon1328p2)
    (notLighter : c.selectedPenaltyLighterThanCompletedPenalty = false) :
    Not (LesserPenaltyChoicePermittedByCanon1328p2 c) := by
  intro permitted
  exact Bool.noConfusion (notLighter.symm.trans permitted.2.2)

/-! C.1330 establishes a local mandatory classification as unconsummated
for an unperceived declaration or specified manifestation. Perception of the
declaration or manifestation does not by itself establish consummation. -/
inductive ManifestationPerceptionByCanon1330 where
  | noOnePerceived
  | someonePerceived
  | notReviewed
  deriving DecidableEq

structure ManifestationOffenseByCanon1330 where
  offenseConsistsInDeclaration : Bool
  offenseConsistsInOtherManifestationOfWill : Bool
  offenseConsistsInOtherManifestationOfDoctrine : Bool
  offenseConsistsInOtherManifestationOfKnowledge : Bool
  perceptionOfSameDeclarationOrManifestation : ManifestationPerceptionByCanon1330

def ListedManifestationOffenseFormByCanon1330 (c : ManifestationOffenseByCanon1330) : Prop :=
  c.offenseConsistsInDeclaration = true ∨ c.offenseConsistsInOtherManifestationOfWill = true ∨
    c.offenseConsistsInOtherManifestationOfDoctrine = true ∨
    c.offenseConsistsInOtherManifestationOfKnowledge = true

def MustDeemNonConsummatedByCanon1330 (c : ManifestationOffenseByCanon1330) : Prop :=
  ListedManifestationOffenseFormByCanon1330 c ∧
    c.perceptionOfSameDeclarationOrManifestation = .noOnePerceived

theorem canon1330_unperceived_manifestation_must_be_deemed_not_consummated
    (c : ManifestationOffenseByCanon1330)
    (form : ListedManifestationOffenseFormByCanon1330 c)
    (noPerception : c.perceptionOfSameDeclarationOrManifestation = .noOnePerceived) :
    MustDeemNonConsummatedByCanon1330 c :=
  ⟨form, noPerception⟩

theorem canon1330_perceived_or_unreviewed_has_no_classification_under_this_rule
    (c : ManifestationOffenseByCanon1330)
    (notNoPerception : c.perceptionOfSameDeclarationOrManifestation ≠ .noOnePerceived) :
    ¬ MustDeemNonConsummatedByCanon1330 c := by
  intro required
  exact notNoPerception required.2

/-! C.1365's doctrinal classifications are review inputs; this module models
only the stated relation among classification, pertinacity, admonition, and
failure to retract. Qualified theological and canonical review remains needed. -/
inductive Canon1365DoctrineCategory where
  | condemnedByRomanPontiffOrEcumenicalCouncil
  | doctrineOfCanon750p2
  | doctrineOfCanon752
  deriving DecidableEq, Repr

inductive DoctrineAdmonishingAuthorityByCanon1365 where
  | apostolicSee | ordinary
  deriving DecidableEq, Repr

structure TeachingOffenseAssessmentByCanon1365 where
  offender : PhysicalPersonId
  delict : EventId
  doctrine : EventId
  category : Canon1365DoctrineCategory
  outsideNamedFaithOffenseByCanon1364p1 : PhysicalPersonId → EventId → Prop
  actuallyCondemnedByRomanPontiffOrEcumenicalCouncil : EventId → Prop
  actuallyTeachesDoctrine : PhysicalPersonId → EventId → EventId → Prop
  actualDoctrineWithinCanon750p2 : EventId → Prop
  actualDoctrineWithinCanon752 : EventId → Prop
  actuallyRejectsPertinaciously : PhysicalPersonId → EventId → EventId → Prop
  actualAdmonitionByQualifiedAuthority : DoctrineAdmonishingAuthorityByCanon1365 → SubjectId → ActId →
    PhysicalPersonId → EventId → EventId → Prop
  actualRetractionAfterAdmonition : PhysicalPersonId → EventId → EventId → ActId → Prop
  completeReviewOfResponseToAdmonition : PhysicalPersonId → EventId → EventId → ActId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop

def DoctrineConductByCanon1365 (c : TeachingOffenseAssessmentByCanon1365) : Prop :=
  match c.category with
  | .condemnedByRomanPontiffOrEcumenicalCouncil =>
      c.actuallyCondemnedByRomanPontiffOrEcumenicalCouncil c.doctrine ∧ c.actuallyTeachesDoctrine c.offender c.delict c.doctrine
  | .doctrineOfCanon750p2 =>
      c.actualDoctrineWithinCanon750p2 c.doctrine ∧ c.actuallyRejectsPertinaciously c.offender c.delict c.doctrine
  | .doctrineOfCanon752 =>
      c.actualDoctrineWithinCanon752 c.doctrine ∧ c.actuallyRejectsPertinaciously c.offender c.delict c.doctrine

def UnretractedAfterAdmonitionByCanon1365 (c : TeachingOffenseAssessmentByCanon1365) : Prop :=
  ∃ authority actor admonition,
    c.actualAdmonitionByQualifiedAuthority authority actor admonition c.offender c.delict c.doctrine ∧
    c.completeReviewOfResponseToAdmonition c.offender c.delict c.doctrine admonition ∧
    ¬ c.actualRetractionAfterAdmonition c.offender c.delict c.doctrine admonition

def CensureRequiredByCanon1365 (c : TeachingOffenseAssessmentByCanon1365) : Prop :=
  c.outsideNamedFaithOffenseByCanon1364p1 c.offender c.delict ∧ DoctrineConductByCanon1365 c ∧
  UnretractedAfterAdmonitionByCanon1365 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict

def OfficeDeprivationRequiredByCanon1365 (c : TeachingOffenseAssessmentByCanon1365) : Prop :=
  CensureRequiredByCanon1365 c

theorem canon1365_retraction_after_admonition_blocks_this_censure_route
    (c : TeachingOffenseAssessmentByCanon1365)
    (retracted : ∀ authority actor admonition,
      c.actualAdmonitionByQualifiedAuthority authority actor admonition c.offender c.delict c.doctrine →
      c.actualRetractionAfterAdmonition c.offender c.delict c.doctrine admonition) :
    ¬ CensureRequiredByCanon1365 c := by
  intro h
  rcases h.2.2.1 with ⟨authority,actor,admonition,warning,_,noRetraction⟩
  exact noRetraction (retracted authority actor admonition warning)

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
inductive AppealDestinationByCanon1366 where
  | ecumenicalCouncil | collegeOfBishops
  deriving DecidableEq, Repr

structure AppealAgainstPontificalActByCanon1366 where
  offender : PhysicalPersonId
  appeal : EventId
  challengedAct : ActId
  destination : AppealDestinationByCanon1366
  actualActOfRomanPontiff : ActId → Prop
  actualRecourseAgainstActToDestination : PhysicalPersonId → EventId → ActId → AppealDestinationByCanon1366 → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualCensureImposed : PhysicalPersonId → EventId → EventId → Prop

def CensureTriggerByCanon1366 (c : AppealAgainstPontificalActByCanon1366) : Prop :=
  c.actualActOfRomanPontiff c.challengedAct ∧
  c.actualRecourseAgainstActToDestination c.offender c.appeal c.challengedAct c.destination ∧
  c.reviewedGeneralPenaltyConditions c.offender c.appeal

theorem canon1366_appeal_to_council_or_college_triggers_censure
    (c : AppealAgainstPontificalActByCanon1366)
    (act : c.actualActOfRomanPontiff c.challengedAct)
    (appeal : c.actualRecourseAgainstActToDestination c.offender c.appeal c.challengedAct c.destination)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.appeal) :
    CensureTriggerByCanon1366 c := ⟨act, appeal, reviewed⟩

inductive ChildHandoverPurpose where
  | baptism | education
  deriving DecidableEq, Repr

inductive ChildHandoverPenaltySourceTrack where
  | original1366 | revised1367
  deriving DecidableEq, Repr

structure ChildHandoverOffenseCase where
  offender : PhysicalPersonId
  child : PhysicalPersonId
  handover : EventId
  purpose : ChildHandoverPurpose
  actualParent : PhysicalPersonId → PhysicalPersonId → Prop
  actuallyTakesParentPlace : PhysicalPersonId → PhysicalPersonId → Prop
  actualHandoverForNonCatholicReligiousPurpose : PhysicalPersonId → PhysicalPersonId → EventId → ChildHandoverPurpose → Prop
  reviewedGeneralPenaltyConditions : ChildHandoverPenaltySourceTrack → PhysicalPersonId → EventId → Prop
  actualCensureImposedForOffense : PhysicalPersonId → EventId → EventId → Prop
  actualOtherJustPenaltyImposedForOffense : PhysicalPersonId → EventId → EventId → Prop

def ChildHandoverPenaltyDuty (c : ChildHandoverOffenseCase) (track : ChildHandoverPenaltySourceTrack) : Prop :=
  (c.actualParent c.offender c.child ∨ c.actuallyTakesParentPlace c.offender c.child) ∧
  c.actualHandoverForNonCatholicReligiousPurpose c.offender c.child c.handover c.purpose ∧
  c.reviewedGeneralPenaltyConditions track c.offender c.handover

def ChildHandoverPenaltyDutyFulfilled (c : ChildHandoverOffenseCase) (track : ChildHandoverPenaltySourceTrack) : Prop :=
  ChildHandoverPenaltyDuty c track ∧ ∃ penalty,
    c.actualCensureImposedForOffense c.offender c.handover penalty ∨ c.actualOtherJustPenaltyImposedForOffense c.offender c.handover penalty

abbrev ChildReligiousUpbringingByCanon1367 := ChildHandoverOffenseCase

def PenalTriggerByCanon1367 (c : ChildReligiousUpbringingByCanon1367) : Prop :=
  ChildHandoverPenaltyDuty c .revised1367

def Canon1367PenaltyDirective (c : ChildReligiousUpbringingByCanon1367) : Prop :=
  PenalTriggerByCanon1367 c

def Canon1367PenaltyDirectiveFulfilled (c : ChildReligiousUpbringingByCanon1367) : Prop :=
  ChildHandoverPenaltyDutyFulfilled c .revised1367

theorem canon1367_parent_or_guardian_transfer_for_noncatholic_upbringing_creates_penalty_directive
    (c : ChildReligiousUpbringingByCanon1367)
    (responsible : c.actualParent c.offender c.child ∨ c.actuallyTakesParentPlace c.offender c.child)
    (handedOver : c.actualHandoverForNonCatholicReligiousPurpose c.offender c.child c.handover c.purpose)
    (reviewed : c.reviewedGeneralPenaltyConditions .revised1367 c.offender c.handover) :
    Canon1367PenaltyDirective c := ⟨responsible, handedOver, reviewed⟩

theorem canon1367_no_parental_or_guardian_role_no_trigger
    (c : ChildReligiousUpbringingByCanon1367)
    (notParent : ¬ c.actualParent c.offender c.child)
    (notInParentPlace : ¬ c.actuallyTakesParentPlace c.offender c.child) :
    ¬ PenalTriggerByCanon1367 c :=
  fun trigger => trigger.1.elim notParent notInParentPlace

theorem canon1367_nonresponsible_actor_has_no_penalty_directive
    (c : ChildReligiousUpbringingByCanon1367)
    (notParent : ¬ c.actualParent c.offender c.child)
    (notInParentPlace : ¬ c.actuallyTakesParentPlace c.offender c.child) :
    ¬ Canon1367PenaltyDirective c :=
  canon1367_no_parental_or_guardian_role_no_trigger c notParent notInParentPlace

inductive PublicReligiousOffenseMedium where
  | publicSpectacle | publicAssembly | publiclyPublishedWriting | otherSocialCommunication
  deriving DecidableEq, Repr

inductive ReligionOrChurchOffenseTarget where
  | religion | church
  deriving DecidableEq, Repr

inductive PublicReligiousOffenseForm where
  | blasphemy
  | graveInjuryToGoodMorals
  | insult (target : ReligionOrChurchOffenseTarget)
  | incitementToHatred (target : ReligionOrChurchOffenseTarget)
  | incitementToContempt (target : ReligionOrChurchOffenseTarget)
  deriving DecidableEq, Repr

inductive PublicReligiousOffenseSourceTrack where
  | original1369 | revised1368
  deriving DecidableEq, Repr

structure PublicReligiousOffenseCase where
  offender : PhysicalPersonId
  expression : ActId
  delict : EventId
  medium : PublicReligiousOffenseMedium
  form : PublicReligiousOffenseForm
  actualExpressionInListedMedium : PhysicalPersonId → ActId → PublicReligiousOffenseMedium → Prop
  actualListedOffenseThroughExpression : PhysicalPersonId → EventId → ActId → PublicReligiousOffenseForm → Prop
  reviewedGeneralPenaltyConditions : PublicReligiousOffenseSourceTrack → PhysicalPersonId → EventId → Prop
  actualJustPenaltyImposedForOffense : PhysicalPersonId → EventId → EventId → Prop

def PublicReligiousOffensePenaltyDuty (c : PublicReligiousOffenseCase) (track : PublicReligiousOffenseSourceTrack) : Prop :=
  c.actualExpressionInListedMedium c.offender c.expression c.medium ∧
  c.actualListedOffenseThroughExpression c.offender c.delict c.expression c.form ∧
  c.reviewedGeneralPenaltyConditions track c.offender c.delict

def PublicReligiousOffensePenaltyDutyFulfilled (c : PublicReligiousOffenseCase) (track : PublicReligiousOffenseSourceTrack) : Prop :=
  PublicReligiousOffensePenaltyDuty c track ∧ ∃ penalty, c.actualJustPenaltyImposedForOffense c.offender c.delict penalty

abbrev PublicReligiousOffenseByCanon1368 := PublicReligiousOffenseCase

def PenalTriggerByCanon1368 (c : PublicReligiousOffenseByCanon1368) : Prop :=
  PublicReligiousOffensePenaltyDuty c .revised1368

def Canon1368JustPenaltyDirective (c : PublicReligiousOffenseByCanon1368) : Prop :=
  PenalTriggerByCanon1368 c

theorem canon1368_public_expression_with_listed_offense_creates_just_penalty_directive
    (c : PublicReligiousOffenseByCanon1368)
    (publicContext : c.actualExpressionInListedMedium c.offender c.expression c.medium)
    (listed : c.actualListedOffenseThroughExpression c.offender c.delict c.expression c.form)
    (reviewed : c.reviewedGeneralPenaltyConditions .revised1368 c.offender c.delict) :
    Canon1368JustPenaltyDirective c := ⟨publicContext, listed, reviewed⟩

theorem canon1368_no_actual_listed_medium_no_public_offense_penalty_directive
    (c : PublicReligiousOffenseByCanon1368)
    (noMedium : ¬ c.actualExpressionInListedMedium c.offender c.expression c.medium) :
    ¬ Canon1368JustPenaltyDirective c :=
  fun directive => noMedium directive.1

structure SacredObjectIdByCanon1369 where
  key : String
  deriving DecidableEq, Repr

inductive SacredObjectKindByCanon1369 where
  | movable | immovable
  deriving DecidableEq, Repr

structure ProfanationByCanon1369 where
  offender : PhysicalPersonId
  delict : EventId
  object : SacredObjectIdByCanon1369
  kind : SacredObjectKindByCanon1369
  actualSacredObjectOfKind : SacredObjectIdByCanon1369 → SacredObjectKindByCanon1369 → Prop
  actualProfanationOfObject : PhysicalPersonId → EventId → SacredObjectIdByCanon1369 → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualJustPenaltyImposedForOffense : PhysicalPersonId → EventId → EventId → Prop

def PenalTriggerByCanon1369 (c : ProfanationByCanon1369) : Prop :=
  c.actualSacredObjectOfKind c.object c.kind ∧ c.actualProfanationOfObject c.offender c.delict c.object ∧
  c.reviewedGeneralPenaltyConditions c.offender c.delict

def Canon1369JustPenaltyDirective (c : ProfanationByCanon1369) : Prop :=
  PenalTriggerByCanon1369 c

def Canon1369JustPenaltyDirectiveFulfilled (c : ProfanationByCanon1369) : Prop :=
  Canon1369JustPenaltyDirective c ∧ ∃ penalty, c.actualJustPenaltyImposedForOffense c.offender c.delict penalty

theorem canon1369_profanation_of_sacred_movable_or_immovable_object_creates_just_penalty_directive
    (c : ProfanationByCanon1369)
    (sacred : c.actualSacredObjectOfKind c.object c.kind)
    (profaned : c.actualProfanationOfObject c.offender c.delict c.object)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    Canon1369JustPenaltyDirective c := ⟨sacred, profaned, reviewed⟩

theorem canon1369_nonprofane_conduct_does_not_meet_trigger
    (c : ProfanationByCanon1369) (notProfaned : ¬ c.actualProfanationOfObject c.offender c.delict c.object) :
    ¬ PenalTriggerByCanon1369 c :=
  fun trigger => notProfaned trigger.2.1

theorem canon1369_nonprofane_conduct_has_no_profanation_penalty_directive
    (c : ProfanationByCanon1369) (notProfaned : ¬ c.actualProfanationOfObject c.offender c.delict c.object) :
    ¬ Canon1369JustPenaltyDirective c :=
  canon1369_nonprofane_conduct_does_not_meet_trigger c notProfaned

/-! C.1371 separates disobedience after warning, violation of penal duties,
perjury, pontifical secrecy, failure to execute penal decisions, and failure
to report when canon law imposes that duty. -/
inductive DisobedienceDirectiveAuthorityByCanon1371 where
  | apostolicSee | ordinary | superior
  deriving DecidableEq, Repr

inductive DisobedienceDirectiveKindByCanon1371 where
  | command | prohibition
  deriving DecidableEq, Repr

inductive DisobedienceSourceTrackByCanon1371 where
  | original1983 | amended1998 | revised2021
  deriving DecidableEq, Repr

structure WarnedDisobedienceCaseByCanon1371 where
  offender : PhysicalPersonId
  delict : EventId
  directive : ActId
  issuer : SubjectId
  authorityKind : DisobedienceDirectiveAuthorityByCanon1371
  directiveKind : DisobedienceDirectiveKindByCanon1371
  warning : ActId
  warningAt : Instant
  persistedAt : Instant
  actualLawfulDirectiveByAuthority : SubjectId → DisobedienceDirectiveAuthorityByCanon1371 → ActId →
    PhysicalPersonId → DisobedienceDirectiveKindByCanon1371 → Prop
  actualDisobedienceToDirective : PhysicalPersonId → EventId → ActId → Prop
  actualWarningOfDisobedience : PhysicalPersonId → EventId → ActId → ActId → Instant → Prop
  actualPersistenceAfterWarning : PhysicalPersonId → EventId → ActId → ActId → Instant → Prop
  reviewedOtherDisobedienceByCanon1371i2 : DisobedienceSourceTrackByCanon1371 → PhysicalPersonId → EventId → ActId → Prop

def SameWarnedDisobedienceByCanon1371 (c : WarnedDisobedienceCaseByCanon1371) : Prop :=
  c.actualLawfulDirectiveByAuthority c.issuer c.authorityKind c.directive c.offender c.directiveKind ∧
  c.actualDisobedienceToDirective c.offender c.delict c.directive ∧
  c.actualWarningOfDisobedience c.offender c.delict c.directive c.warning c.warningAt ∧
  c.actualPersistenceAfterWarning c.offender c.delict c.directive c.warning c.persistedAt ∧
  c.warningAt.tick < c.persistedAt.tick

def HistoricalOtherWarnedDisobedienceByCanon1371i2 (c : WarnedDisobedienceCaseByCanon1371)
    (track : DisobedienceSourceTrackByCanon1371) : Prop :=
  SameWarnedDisobedienceByCanon1371 c ∧
  c.reviewedOtherDisobedienceByCanon1371i2 track c.offender c.delict c.directive

structure PenalObligationViolationCaseByCanon1371p2 where
  offender : PhysicalPersonId
  delict : EventId
  priorPenalty : EventId
  obligation : EventId
  actualObligationImposedOnPersonByPenalty : PhysicalPersonId -> EventId -> EventId -> Prop
  actualViolationOfThatObligation : PhysicalPersonId -> EventId -> EventId -> EventId -> Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId -> EventId -> Prop

inductive PerjuryActKindByCanon1371p3 where
  | asserting | promising
  deriving DecidableEq

structure PerjuryCaseByCanon1371p3 where
  offender : PhysicalPersonId
  delict : EventId
  declarationAct : EventId
  authority : SubjectId
  kind : PerjuryActKindByCanon1371p3
  actualAssertionOrPromiseBeforeEcclesiasticalAuthority : PhysicalPersonId → EventId → SubjectId → PerjuryActKindByCanon1371p3 → Prop
  actualPerjuryInThatDeclaration : PhysicalPersonId → EventId → EventId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop

structure PontificalSecretViolationCaseByCanon1371p4 where
  offender : PhysicalPersonId
  delict : EventId
  information : EventId
  actualDutyToObservePontificalSecret : PhysicalPersonId → EventId → Prop
  actualViolationOfPontificalSecretDuty : PhysicalPersonId → EventId → EventId → Prop
  reviewed2019InstructionApplies : Prop
  actualAccusationTrialOrDecisionConcerningListedDelict : EventId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop

/-- External source: 6 December 2019 Instruction nn.1–2 qualifies the
pontifical-secret obligation, including listed offenses in conjunction
with other offenses. Office confidentiality is separate. -/
def ExcludedPontificalSecretBy2019Instruction (c : PontificalSecretViolationCaseByCanon1371p4) : Prop :=
  c.reviewed2019InstructionApplies ∧ c.actualAccusationTrialOrDecisionConcerningListedDelict c.information

inductive ExecutablePenalDecisionKindByCanon1371p5 where
  | executableSentence | executablePenalDecree
  deriving DecidableEq

structure ExecutionDutyViolationCaseByCanon1371p5 where
  offender : PhysicalPersonId
  delict : EventId
  decision : ActId
  decisionKind : ExecutablePenalDecisionKindByCanon1371p5
  actualExecutableDecision : ActId → ExecutablePenalDecisionKindByCanon1371p5 → Prop
  actualDutyToExecuteThatDecision : PhysicalPersonId → ActId → Prop
  actualBreachOfExecutionDuty : PhysicalPersonId → EventId → ActId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop

/-- Revised c.1371 section 6 refers to neglect to communicate the
information about a delict that a canonical law requires this person
to communicate. The omission is distinct from the underlying delict. -/
structure ReportingFailureCaseByCanon1371p6 where
  offender : PhysicalPersonId
  omissionDelict : EventId
  underlyingDelict : EventId
  information : EventId
  canonicalLaw : VersionId
  actualInformationAboutDelict : EventId → EventId → Prop
  operativeCanonicalDutyToCommunicate : VersionId → PhysicalPersonId → EventId → EventId → Prop
  actualNegligentOmissionOfRequiredCommunication : PhysicalPersonId → EventId → EventId → EventId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  reviewedExternalForumInformationForReportingDuty : PhysicalPersonId → EventId → Prop

structure EcclesialObligationOffensesByCanon1371 where
  disobedienceReview : WarnedDisobedienceCaseByCanon1371
  reviewedRevisedDisobediencePenaltyConditions : PhysicalPersonId → EventId → Prop
  penalObligationReview : PenalObligationViolationCaseByCanon1371p2
  perjuryReview : PerjuryCaseByCanon1371p3
  pontificalSecretReview : PontificalSecretViolationCaseByCanon1371p4
  executionDutyReview : ExecutionDutyViolationCaseByCanon1371p5
  reportingFailureReview : ReportingFailureCaseByCanon1371p6

def DisobedienceTriggerByCanon1371p1 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  SameWarnedDisobedienceByCanon1371 c.disobedienceReview ∧
  c.reviewedRevisedDisobediencePenaltyConditions c.disobedienceReview.offender c.disobedienceReview.delict

def PenalObligationViolationByCanon1371p2 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  c.penalObligationReview.actualObligationImposedOnPersonByPenalty c.penalObligationReview.offender
    c.penalObligationReview.priorPenalty c.penalObligationReview.obligation /\
  c.penalObligationReview.actualViolationOfThatObligation c.penalObligationReview.offender
    c.penalObligationReview.delict c.penalObligationReview.priorPenalty c.penalObligationReview.obligation /\
  c.penalObligationReview.reviewedGeneralPenaltyConditions c.penalObligationReview.offender c.penalObligationReview.delict

def PerjuryTriggerByCanon1371p3 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  c.perjuryReview.actualAssertionOrPromiseBeforeEcclesiasticalAuthority c.perjuryReview.offender
    c.perjuryReview.declarationAct c.perjuryReview.authority c.perjuryReview.kind ∧
  c.perjuryReview.actualPerjuryInThatDeclaration c.perjuryReview.offender c.perjuryReview.delict c.perjuryReview.declarationAct ∧
  c.perjuryReview.reviewedGeneralPenaltyConditions c.perjuryReview.offender c.perjuryReview.delict

def PontificalSecretViolationByCanon1371p4 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  c.pontificalSecretReview.actualDutyToObservePontificalSecret c.pontificalSecretReview.offender c.pontificalSecretReview.information ∧
  c.pontificalSecretReview.actualViolationOfPontificalSecretDuty c.pontificalSecretReview.offender
    c.pontificalSecretReview.delict c.pontificalSecretReview.information ∧
  ¬ ExcludedPontificalSecretBy2019Instruction c.pontificalSecretReview ∧
  c.pontificalSecretReview.reviewedGeneralPenaltyConditions c.pontificalSecretReview.offender c.pontificalSecretReview.delict

def NonexecutionTriggerByCanon1371p5 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  c.executionDutyReview.actualExecutableDecision c.executionDutyReview.decision c.executionDutyReview.decisionKind ∧
  c.executionDutyReview.actualDutyToExecuteThatDecision c.executionDutyReview.offender c.executionDutyReview.decision ∧
  c.executionDutyReview.actualBreachOfExecutionDuty c.executionDutyReview.offender c.executionDutyReview.delict c.executionDutyReview.decision ∧
  c.executionDutyReview.reviewedGeneralPenaltyConditions c.executionDutyReview.offender c.executionDutyReview.delict

def FailureToReportTriggerByCanon1371p6 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  c.reportingFailureReview.actualInformationAboutDelict c.reportingFailureReview.information
    c.reportingFailureReview.underlyingDelict ∧
  c.reportingFailureReview.operativeCanonicalDutyToCommunicate c.reportingFailureReview.canonicalLaw
    c.reportingFailureReview.offender c.reportingFailureReview.information c.reportingFailureReview.underlyingDelict ∧
  c.reportingFailureReview.actualNegligentOmissionOfRequiredCommunication c.reportingFailureReview.offender
    c.reportingFailureReview.omissionDelict c.reportingFailureReview.information c.reportingFailureReview.underlyingDelict ∧
  c.reportingFailureReview.reviewedGeneralPenaltyConditions c.reportingFailureReview.offender
    c.reportingFailureReview.omissionDelict ∧
  c.reportingFailureReview.reviewedExternalForumInformationForReportingDuty c.reportingFailureReview.offender
    c.reportingFailureReview.information

inductive RevisedJustPenaltyDutyByCanon1371
    (c : EcclesialObligationOffensesByCanon1371) : Prop where
  | warnedDisobedience : DisobedienceTriggerByCanon1371p1 c ->
      RevisedJustPenaltyDutyByCanon1371 c
  | penalObligationViolation : PenalObligationViolationByCanon1371p2 c ->
      RevisedJustPenaltyDutyByCanon1371 c
  | perjury : PerjuryTriggerByCanon1371p3 c -> RevisedJustPenaltyDutyByCanon1371 c
  | pontificalSecretViolation : PontificalSecretViolationByCanon1371p4 c ->
      RevisedJustPenaltyDutyByCanon1371 c
  | nonexecution : NonexecutionTriggerByCanon1371p5 c ->
      RevisedJustPenaltyDutyByCanon1371 c
  | failureToReport : FailureToReportTriggerByCanon1371p6 c ->
      RevisedJustPenaltyDutyByCanon1371 c

theorem canon1371p1_revised_warned_disobedience_generates_just_penalty_duty
    (c : EcclesialObligationOffensesByCanon1371)
    (trigger : DisobedienceTriggerByCanon1371p1 c) :
    RevisedJustPenaltyDutyByCanon1371 c := .warnedDisobedience trigger

theorem canon1371p2_revised_penal_obligation_violation_generates_just_penalty_duty
    (c : EcclesialObligationOffensesByCanon1371)
    (trigger : PenalObligationViolationByCanon1371p2 c) :
    RevisedJustPenaltyDutyByCanon1371 c := .penalObligationViolation trigger

theorem canon1371p3_revised_perjury_generates_just_penalty_duty
    (c : EcclesialObligationOffensesByCanon1371)
    (trigger : PerjuryTriggerByCanon1371p3 c) :
    RevisedJustPenaltyDutyByCanon1371 c := .perjury trigger

theorem canon1371p4_revised_pontifical_secret_violation_generates_just_penalty_duty
    (c : EcclesialObligationOffensesByCanon1371)
    (trigger : PontificalSecretViolationByCanon1371p4 c) :
    RevisedJustPenaltyDutyByCanon1371 c := .pontificalSecretViolation trigger

theorem canon1371p5_revised_nonexecution_generates_just_penalty_duty
    (c : EcclesialObligationOffensesByCanon1371)
    (trigger : NonexecutionTriggerByCanon1371p5 c) :
    RevisedJustPenaltyDutyByCanon1371 c := .nonexecution trigger

theorem canon1371p6_revised_failure_to_report_generates_just_penalty_duty
    (c : EcclesialObligationOffensesByCanon1371)
    (trigger : FailureToReportTriggerByCanon1371p6 c) :
    RevisedJustPenaltyDutyByCanon1371 c := .failureToReport trigger

theorem canon1371p1_disobedience_trigger_requires_warning_and_continuance
    (c : EcclesialObligationOffensesByCanon1371)
    (notWarned : ¬ c.disobedienceReview.actualWarningOfDisobedience c.disobedienceReview.offender
      c.disobedienceReview.delict c.disobedienceReview.directive c.disobedienceReview.warning c.disobedienceReview.warningAt) :
    ¬ DisobedienceTriggerByCanon1371p1 c :=
  fun trigger => notWarned trigger.1.2.2.1

theorem canon1371p6_no_canonical_reporting_duty_no_reporting_offense
    (c : EcclesialObligationOffensesByCanon1371)
    (noDuty : ¬ c.reportingFailureReview.operativeCanonicalDutyToCommunicate c.reportingFailureReview.canonicalLaw
      c.reportingFailureReview.offender c.reportingFailureReview.information c.reportingFailureReview.underlyingDelict) :
    Not (FailureToReportTriggerByCanon1371p6 c) :=
  fun trigger => noDuty trigger.2.1

/-! Cc.1372-1375 distinguish interference with ecclesial liberty, public
incitement, association, and usurpation or unlawful retention of office. -/
structure MinistryOrSacredUseCaseByCanon1372p1i1 where
  ministryOrPowerActivity : EventId
  useActivity : EventId
  sacredThingOrGoods : EventId
  intimidatedPerson : PhysicalPersonId
  priorExercise : EventId
  exerciseAt : Instant
  intimidationAt : Instant
  actualImpedimentToMinistryFreedom : PhysicalPersonId → EventId → EventId → Prop
  actualImpedimentToEcclesiasticalPowerExercise : PhysicalPersonId → EventId → EventId → Prop
  actualLawfulUseOfSacredThing : EventId → EventId → Prop
  actualLawfulUseOfEcclesiasticalGoods : EventId → EventId → Prop
  actualImpedimentToThatUse : PhysicalPersonId → EventId → EventId → EventId → Prop
  actualPriorExerciseOfEcclesiasticalPower : PhysicalPersonId → EventId → Instant → Prop
  actualPriorExerciseOfEcclesiasticalMinistry : PhysicalPersonId → EventId → Instant → Prop
  actualIntimidationOfPerson : PhysicalPersonId → EventId → PhysicalPersonId → Instant → Prop

structure ElectionInterferenceCaseByCanon1372p1i2 where
  election : EventId
  intimidatedPerson : PhysicalPersonId
  actualCanonicalElection : EventId → Prop
  actualHindranceOfElectionFreedom : PhysicalPersonId → EventId → EventId → Prop
  actualElectorForElection : PhysicalPersonId → EventId → Prop
  actualElectedInElection : PhysicalPersonId → EventId → Prop
  actualIntimidationOfElectionParticipant : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Prop

structure EcclesialLibertyInterferenceByCanon1372 where
  offender : PhysicalPersonId
  delict : EventId
  ministryOrUseReview : MinistryOrSacredUseCaseByCanon1372p1i1
  electionReview : ElectionInterferenceCaseByCanon1372p1i2
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop

def MinistryPowerOrLawfulUseImpedimentByCanon1372p1i1 (c : EcclesialLibertyInterferenceByCanon1372) : Prop :=
  let m := c.ministryOrUseReview
  m.actualImpedimentToMinistryFreedom c.offender c.delict m.ministryOrPowerActivity ∨
  m.actualImpedimentToEcclesiasticalPowerExercise c.offender c.delict m.ministryOrPowerActivity ∨
  ((m.actualLawfulUseOfSacredThing m.useActivity m.sacredThingOrGoods ∨
    m.actualLawfulUseOfEcclesiasticalGoods m.useActivity m.sacredThingOrGoods) ∧
   m.actualImpedimentToThatUse c.offender c.delict m.useActivity m.sacredThingOrGoods)

/-- The person intimidated must be the person who actually exercised
ecclesiastical power or ministry. The temporal order reflects exercuit
and is corroborated by the Dicastery's User Guide, section 104. -/
def SubsequentMinistryOrPowerIntimidationByCanon1372p1i1 (c : EcclesialLibertyInterferenceByCanon1372) : Prop :=
  let m := c.ministryOrUseReview
  (m.actualPriorExerciseOfEcclesiasticalPower m.intimidatedPerson m.priorExercise m.exerciseAt ∨
   m.actualPriorExerciseOfEcclesiasticalMinistry m.intimidatedPerson m.priorExercise m.exerciseAt) ∧
  m.actualIntimidationOfPerson c.offender c.delict m.intimidatedPerson m.intimidationAt ∧
  m.exerciseAt.tick < m.intimidationAt.tick

def MinistryOrSacredUseInterferenceByCanon1372p1i1
    (c : EcclesialLibertyInterferenceByCanon1372) : Prop :=
  MinistryPowerOrLawfulUseImpedimentByCanon1372p1i1 c ∨ SubsequentMinistryOrPowerIntimidationByCanon1372p1i1 c

def ElectionFreedomImpedimentByCanon1372p1i2 (c : EcclesialLibertyInterferenceByCanon1372) : Prop :=
  c.electionReview.actualCanonicalElection c.electionReview.election ∧
  c.electionReview.actualHindranceOfElectionFreedom c.offender c.delict c.electionReview.election

def ElectionParticipantIntimidationByCanon1372p1i2 (c : EcclesialLibertyInterferenceByCanon1372) : Prop :=
  let e := c.electionReview
  e.actualCanonicalElection e.election ∧
  (e.actualElectorForElection e.intimidatedPerson e.election ∨
   e.actualElectedInElection e.intimidatedPerson e.election) ∧
  e.actualIntimidationOfElectionParticipant c.offender c.delict e.election e.intimidatedPerson

/-- The source protects the freedom of a canonical election or its
actual elector or elected person. It does not require a separate
declaration of invalidity of the election (cf. Dicastery Guide §106). -/
def ElectionInterferenceByCanon1372p1i2 (c : EcclesialLibertyInterferenceByCanon1372) : Prop :=
  ElectionFreedomImpedimentByCanon1372p1i2 c ∨ ElectionParticipantIntimidationByCanon1372p1i2 c

theorem canon1372p1i2_no_interference_or_intimidation_no_election_offense
    (c : EcclesialLibertyInterferenceByCanon1372)
    (freeElection : ¬ ElectionFreedomImpedimentByCanon1372p1i2 c)
    (noIntimidation : ¬ ElectionParticipantIntimidationByCanon1372p1i2 c) :
    ¬ ElectionInterferenceByCanon1372p1i2 c :=
  fun offense => offense.elim freeElection noIntimidation

/-- Revised c.1373 drops `subditorum` and `subditos`, and specifies
an act of ecclesiastical office or duty. The separate disobedience
alternative is corroborated by the Dicastery Guide, section 107. -/
structure PublicIncitementByCanon1373 where
  offender : PhysicalPersonId
  delict : EventId
  target : SubjectId
  audience : SubjectId
  provokingAct : ActId
  actualApostolicSee : SubjectId → Prop
  actualOrdinary : SubjectId → Prop
  actualPublicIncitement : PhysicalPersonId → EventId → SubjectId → Prop
  actuallyIncitesAnimosities : PhysicalPersonId → EventId → SubjectId → SubjectId → Prop
  actuallyIncitesHatred : PhysicalPersonId → EventId → SubjectId → SubjectId → Prop
  actualActOfEcclesiasticalOffice : ActId → Prop
  actualActOfEcclesiasticalDuty : ActId → Prop
  sameIncitementBecauseOfAct : PhysicalPersonId → EventId → SubjectId → ActId → Prop
  actuallyProvokesDisobedience : PhysicalPersonId → EventId → SubjectId → SubjectId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualInterdictImposed : PhysicalPersonId → EventId → EventId → Prop
  actualOtherJustPenaltyImposed : PhysicalPersonId → EventId → EventId → Prop

def RevisedTargetByCanon1373 (c : PublicIncitementByCanon1373) : Prop :=
  c.actualApostolicSee c.target ∨ c.actualOrdinary c.target

def RevisedPublicHostilityIncitementByCanon1373 (c : PublicIncitementByCanon1373) : Prop :=
  RevisedTargetByCanon1373 c ∧ c.actualPublicIncitement c.offender c.delict c.audience ∧
  (c.actuallyIncitesAnimosities c.offender c.delict c.audience c.target ∨
   c.actuallyIncitesHatred c.offender c.delict c.audience c.target) ∧
  (c.actualActOfEcclesiasticalOffice c.provokingAct ∨ c.actualActOfEcclesiasticalDuty c.provokingAct) ∧
  c.sameIncitementBecauseOfAct c.offender c.delict c.target c.provokingAct

def RevisedDisobedienceProvocationByCanon1373 (c : PublicIncitementByCanon1373) : Prop :=
  RevisedTargetByCanon1373 c ∧ c.actuallyProvokesDisobedience c.offender c.delict c.audience c.target

def PenalTriggerByCanon1373 (c : PublicIncitementByCanon1373) : Prop :=
  RevisedPublicHostilityIncitementByCanon1373 c ∨ RevisedDisobedienceProvocationByCanon1373 c

def RevisedInterdictOrJustPenaltyDutyByCanon1373 (c : PublicIncitementByCanon1373) : Prop :=
  PenalTriggerByCanon1373 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict

def RevisedInterdictOrJustPenaltyDutyFulfilledByCanon1373 (c : PublicIncitementByCanon1373) : Prop :=
  RevisedInterdictOrJustPenaltyDutyByCanon1373 c ∧
  (∃ penalty, c.actualInterdictImposed c.offender c.delict penalty ∨
    c.actualOtherJustPenaltyImposed c.offender c.delict penalty)

theorem canon1373_nonpublic_conduct_does_not_meet_public_incitement_trigger
    (c : PublicIncitementByCanon1373)
    (notPublic : ¬ c.actualPublicIncitement c.offender c.delict c.audience) :
    ¬ RevisedPublicHostilityIncitementByCanon1373 c :=
  fun h => notPublic h.2.1

theorem canon1373_2021_hostility_or_disobedience_requires_interdict_or_other_just_penalty
    (c : PublicIncitementByCanon1373) (trigger : PenalTriggerByCanon1373 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    RevisedInterdictOrJustPenaltyDutyByCanon1373 c := ⟨trigger, reviewed⟩

/-- Revised c.1374 retains the Latin `promovet vel moderatur`.
The official English uses `promotes or takes office`; actual management
or direction, not office title alone, is the modeled source fact. -/
structure AntiChurchAssociationByCanon1374 where
  offender : PhysicalPersonId
  delict : EventId
  association : InstitutionId
  actualAssociationPlotsAgainstChurch : InstitutionId → EventId → Prop
  actuallyJoinsAssociation : PhysicalPersonId → EventId → InstitutionId → Prop
  actuallyPromotesAssociation : PhysicalPersonId → EventId → InstitutionId → Prop
  actuallyDirectsAssociation : PhysicalPersonId → EventId → InstitutionId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualJustPenaltyImposed : PhysicalPersonId → EventId → EventId → Prop
  actualInterdictImposed : PhysicalPersonId → EventId → EventId → Prop

inductive RevisedAssociationPenaltyKindByCanon1374 where
  | memberJustPenalty | promoterInterdict
  deriving DecidableEq

def RevisedAssociationMembershipOffenseByCanon1374 (c : AntiChurchAssociationByCanon1374) : Prop :=
  c.actualAssociationPlotsAgainstChurch c.association c.delict ∧
  c.actuallyJoinsAssociation c.offender c.delict c.association

def RevisedAssociationPromotionOrDirectionOffenseByCanon1374 (c : AntiChurchAssociationByCanon1374) : Prop :=
  c.actualAssociationPlotsAgainstChurch c.association c.delict ∧
  (c.actuallyPromotesAssociation c.offender c.delict c.association ∨
   c.actuallyDirectsAssociation c.offender c.delict c.association)

def PenalTriggerByCanon1374 (c : AntiChurchAssociationByCanon1374) : Prop :=
  RevisedAssociationMembershipOffenseByCanon1374 c ∨ RevisedAssociationPromotionOrDirectionOffenseByCanon1374 c

def RevisedAssociationPenaltyByCanon1374 (c : AntiChurchAssociationByCanon1374)
    (kind : RevisedAssociationPenaltyKindByCanon1374) : Prop :=
  (match kind with
  | .memberJustPenalty => RevisedAssociationMembershipOffenseByCanon1374 c
  | .promoterInterdict => RevisedAssociationPromotionOrDirectionOffenseByCanon1374 c) ∧
  c.reviewedGeneralPenaltyConditions c.offender c.delict

def RevisedAssociationPenaltyDutiesFulfilledByCanon1374 (c : AntiChurchAssociationByCanon1374) : Prop :=
  (∃ kind, RevisedAssociationPenaltyByCanon1374 c kind) ∧
  (RevisedAssociationPenaltyByCanon1374 c .memberJustPenalty →
    ∃ penalty, c.actualJustPenaltyImposed c.offender c.delict penalty) ∧
  (RevisedAssociationPenaltyByCanon1374 c .promoterInterdict →
    ∃ penalty, c.actualInterdictImposed c.offender c.delict penalty)

theorem canon1374_no_association_plot_no_membership_or_promotion_offense
    (c : AntiChurchAssociationByCanon1374)
    (noPlot : ¬ c.actualAssociationPlotsAgainstChurch c.association c.delict) :
    ¬ PenalTriggerByCanon1374 c :=
  fun h => h.elim (fun member => noPlot member.1) (fun promoter => noPlot promoter.1)

theorem canon1374_2021_member_just_penalty_route
    (c : AntiChurchAssociationByCanon1374)
    (member : RevisedAssociationMembershipOffenseByCanon1374 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    RevisedAssociationPenaltyByCanon1374 c .memberJustPenalty := ⟨member, reviewed⟩

theorem canon1374_2021_promoter_or_director_interdict_route
    (c : AntiChurchAssociationByCanon1374)
    (promoter : RevisedAssociationPromotionOrDirectionOffenseByCanon1374 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    RevisedAssociationPenaltyByCanon1374 c .promoterInterdict := ⟨promoter, reviewed⟩

/-- Paragraph 2 concerns the same office after a legally effective
loss. The fact of legal effect is supplied to respect, for example,
cc. 184, 186 and 196 rather than infer it from a nominal end date. -/
structure ReviewOfOfficeRetentionByCanon1375p2 where
  lossEvent : EventId
  lossEffectiveAt : Instant
  retentionAt : Instant
  actualPriorHoldingOfSameOffice : PhysicalPersonId → OfficeId → EventId → Prop
  effectiveDeprivationOfOffice : PhysicalPersonId → OfficeId → EventId → Instant → Prop
  effectiveCessationOfOffice : PhysicalPersonId → OfficeId → EventId → Instant → Prop
  actualRetentionOfOffice : PhysicalPersonId → EventId → OfficeId → Instant → Prop
  reviewedIllegitimateRetention : PhysicalPersonId → EventId → OfficeId → Instant → Prop

/-- Revised c.1375 paragraph 1 protects an actual ecclesiastical office.
Actual occupation and the review of its illegitimacy concern the same
offender, conduct, and office; mere absence of a valid appointment is
not itself proof of actual usurpation. -/
structure EcclesiasticalOfficeUsurpationByCanon1375 where
  offender : PhysicalPersonId
  delict : EventId
  office : OfficeId
  actualEcclesiasticalOffice : OfficeId → Prop
  actualOccupationOfOffice : PhysicalPersonId → EventId → OfficeId → Prop
  reviewedIllegitimateOccupation : PhysicalPersonId → EventId → OfficeId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → OfficeId → Prop
  actualJustPenaltyImposed : PhysicalPersonId → EventId → OfficeId → EventId → Prop
  retentionReview : ReviewOfOfficeRetentionByCanon1375p2

def PenalTriggerByCanon1375p1 (c : EcclesiasticalOfficeUsurpationByCanon1375) : Prop :=
  c.actualEcclesiasticalOffice c.office ∧
  c.actualOccupationOfOffice c.offender c.delict c.office ∧
  c.reviewedIllegitimateOccupation c.offender c.delict c.office

/-- Local mandatory just-penalty consequence given independently
reviewed general penal conditions. The Guide, section 109, discusses
prior admonition as a prosecution step, without adding it to the
statutory definition of actual usurpation. -/
def RevisedJustPenaltyDutyByCanon1375p1 (c : EcclesiasticalOfficeUsurpationByCanon1375) : Prop :=
  PenalTriggerByCanon1375p1 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict c.office

def RevisedJustPenaltyDutyFulfilledByCanon1375p1 (c : EcclesiasticalOfficeUsurpationByCanon1375) : Prop :=
  RevisedJustPenaltyDutyByCanon1375p1 c ∧ ∃ penalty, c.actualJustPenaltyImposed c.offender c.delict c.office penalty

theorem canon1375p1_2021_actual_usurpation_requires_just_penalty
    (c : EcclesiasticalOfficeUsurpationByCanon1375)
    (usurpation : PenalTriggerByCanon1375p1 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict c.office) :
    RevisedJustPenaltyDutyByCanon1375p1 c := ⟨usurpation, reviewed⟩

def EquivalentUsurpationByCanon1375p2 (c : EcclesiasticalOfficeUsurpationByCanon1375) : Prop :=
  let r := c.retentionReview
  c.actualEcclesiasticalOffice c.office ∧
  r.actualPriorHoldingOfSameOffice c.offender c.office r.lossEvent ∧
  (r.effectiveDeprivationOfOffice c.offender c.office r.lossEvent r.lossEffectiveAt ∨
    r.effectiveCessationOfOffice c.offender c.office r.lossEvent r.lossEffectiveAt) ∧
  r.lossEffectiveAt.tick < r.retentionAt.tick ∧
  r.actualRetentionOfOffice c.offender c.delict c.office r.retentionAt ∧
  r.reviewedIllegitimateRetention c.offender c.delict c.office r.retentionAt

/-- Equivalence transfers the same local just-penalty consequence of
paragraph 1 without needing to prove separate initial usurpation. This
is not a conclusion of validity of prosecution or cumulative penalties. -/
def RevisedJustPenaltyDutyByCanon1375p2 (c : EcclesiasticalOfficeUsurpationByCanon1375) : Prop :=
  EquivalentUsurpationByCanon1375p2 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict c.office

def RevisedJustPenaltyDutyFulfilledByCanon1375p2 (c : EcclesiasticalOfficeUsurpationByCanon1375) : Prop :=
  RevisedJustPenaltyDutyByCanon1375p2 c ∧ ∃ penalty, c.actualJustPenaltyImposed c.offender c.delict c.office penalty

theorem canon1375p2_2021_equivalent_usurpation_requires_same_kind_of_penalty
    (c : EcclesiasticalOfficeUsurpationByCanon1375)
    (equivalent : EquivalentUsurpationByCanon1375p2 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict c.office) :
    RevisedJustPenaltyDutyByCanon1375p2 c := ⟨equivalent, reviewed⟩

theorem canon1375p2_no_illegal_retention_after_deprivation_no_equivalent_usurpation
    (c : EcclesiasticalOfficeUsurpationByCanon1375)
    (noRetention : ¬ c.retentionReview.actualRetentionOfOffice c.offender c.delict c.office
      c.retentionReview.retentionAt) :
    ¬ EquivalentUsurpationByCanon1375p2 c :=
  fun h => noRetention h.2.2.2.2.1

theorem canon1375p2_no_effective_loss_before_retention_no_equivalence
    (c : EcclesiasticalOfficeUsurpationByCanon1375)
    (notEarlier : ¬ c.retentionReview.lossEffectiveAt.tick < c.retentionReview.retentionAt.tick) :
    ¬ EquivalentUsurpationByCanon1375p2 c :=
  fun h => notEarlier h.2.2.2.1

/-! C.1376 separates intentional appropriation/obstruction, unauthorized
alienation or administration, grave culpability, and serious negligence; the
duty to repair damage remains explicit for each route. -/
structure GoodsIdByCanon1376 where
  key : String
  deriving DecidableEq, Repr

structure GoodsProceedsIdByCanon1376 where
  key : String
  deriving DecidableEq, Repr

/-- The source names required consultation, consent and licence,
followed by other legal requirements imposed for validity or liceity. -/
inductive GoodsAdministrationRequirementKindByCanon1376p1i2 where
  | consultation | consent | licence | otherForValidity | otherForLiceity
  deriving DecidableEq, Repr

structure EcclesiasticalGoodsOffenseByCanon1376 where
  offender : PhysicalPersonId
  delict : EventId
  reviewedDeliberateGoodsOffense : PhysicalPersonId → EventId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualHarmCausedByDelict : PhysicalPersonId → EventId → EventId → Prop
  reviewedRepairLiabilityForHarm : PhysicalPersonId → EventId → EventId → Prop
  actualReviewedSatisfactionOfRepairObligation : PhysicalPersonId → EventId → EventId → Prop
  goods : GoodsIdByCanon1376
  proceeds : GoodsProceedsIdByCanon1376
  entitledRecipient : SubjectId
  actualEcclesiasticalGoods : GoodsIdByCanon1376 → Prop
  actualUnlawfulSubtractionOfGoods : PhysicalPersonId → EventId → GoodsIdByCanon1376 → Prop
  actualProceedsOfGoods : GoodsIdByCanon1376 → GoodsProceedsIdByCanon1376 → Prop
  actualEntitlementToReceiveProceeds : SubjectId → GoodsProceedsIdByCanon1376 → Prop
  actualPreventionOfProceedsReceipt : PhysicalPersonId → EventId → GoodsIdByCanon1376 → GoodsProceedsIdByCanon1376 → SubjectId → Prop
  administrationAct : ActId
  actualAlienationOfGoods : PhysicalPersonId → EventId → ActId → GoodsIdByCanon1376 → Prop
  actualAdministrationActOnGoods : PhysicalPersonId → EventId → ActId → GoodsIdByCanon1376 → Prop
  actualPrescribedRequirementForAct : ActId → GoodsIdByCanon1376 → EventId → GoodsAdministrationRequirementKindByCanon1376p1i2 → Prop
  actualFailureToMeetRequirement : PhysicalPersonId → EventId → ActId → GoodsIdByCanon1376 → EventId → GoodsAdministrationRequirementKindByCanon1376p1i2 → Prop
  reviewedGravePersonalCulpaForRequirementOmission : PhysicalPersonId → EventId → ActId → GoodsIdByCanon1376 → EventId → GoodsAdministrationRequirementKindByCanon1376p1i2 → Prop
  actualAdministrativeResponsibilityForGoods : PhysicalPersonId → EventId → GoodsIdByCanon1376 → Prop
  actualNegligentAdministrationConduct : PhysicalPersonId → EventId → GoodsIdByCanon1376 → Prop
  reviewedOtherwiseGraveAdministrationNegligence : PhysicalPersonId → EventId → GoodsIdByCanon1376 → Prop

def GoodsSubtractionOffenseByCanon1376p1i1 (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  c.actualEcclesiasticalGoods c.goods ∧ c.actualUnlawfulSubtractionOfGoods c.offender c.delict c.goods

def GoodsProceedsReceiptObstructionByCanon1376p1i1 (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  c.actualEcclesiasticalGoods c.goods ∧ c.actualProceedsOfGoods c.goods c.proceeds ∧
  c.actualEntitlementToReceiveProceeds c.entitledRecipient c.proceeds ∧
  c.actualPreventionOfProceedsReceipt c.offender c.delict c.goods c.proceeds c.entitledRecipient

/-- `eorundem fructus` links the proceeds to the same ecclesiastical
property. The two actual conduct alternatives remain distinct. -/
def GoodsAppropriationOffenseByCanon1376p1i1 (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  GoodsSubtractionOffenseByCanon1376p1i1 c ∨ GoodsProceedsReceiptObstructionByCanon1376p1i1 c

/-- Existence of an actually unfulfilled prescribed requirement for the
same act and goods is required. No optional selection of a requirement
allows an established omission to be bypassed. -/
def UnmetGoodsAdministrationRequirementInstanceByCanon1376p1i2 (c : EcclesiasticalGoodsOffenseByCanon1376)
    (requirement : EventId) (kind : GoodsAdministrationRequirementKindByCanon1376p1i2) : Prop :=
  c.actualPrescribedRequirementForAct c.administrationAct c.goods requirement kind ∧
  c.actualFailureToMeetRequirement c.offender c.delict c.administrationAct c.goods requirement kind

def UnmetGoodsAdministrationRequirementByCanon1376p1i2 (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  ∃ requirement kind, UnmetGoodsAdministrationRequirementInstanceByCanon1376p1i2 c requirement kind

def UnauthorizedGoodsAdministrationByCanon1376p1i2
    (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  c.actualEcclesiasticalGoods c.goods ∧
  (c.actualAlienationOfGoods c.offender c.delict c.administrationAct c.goods ∨
   c.actualAdministrationActOnGoods c.offender c.delict c.administrationAct c.goods) ∧
  UnmetGoodsAdministrationRequirementByCanon1376p1i2 c

/-- `ex sua gravi culpa` is the offender's qualified personal grave fault
causally concerning the omitted required condition of this actual act.
It is a supplied source-level culpa classification, not ordinary
negligence or absence of proof of deliberate wrongdoing. -/
def GravePersonalCulpaForActualOmissionByCanon1376p2i1 (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  ∃ requirement kind,
    UnmetGoodsAdministrationRequirementInstanceByCanon1376p1i2 c requirement kind ∧
    c.reviewedGravePersonalCulpaForRequirementOmission c.offender c.delict c.administrationAct c.goods requirement kind

def GraveFaultGoodsOffenseByCanon1376p2i1
    (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  UnauthorizedGoodsAdministrationByCanon1376p1i2 c ∧ GravePersonalCulpaForActualOmissionByCanon1376p2i1 c ∧
  ¬ c.reviewedDeliberateGoodsOffense c.offender c.delict

/-- `aliter` keeps the residual grave-negligence route distinct for the
same identified delict. Actual administration responsibility and actual
negligent conduct (including omission) are distinct from the reviewed
finding of its gravity. Concrete damage need not arise (Guide §111). -/
def GraveNegligenceGoodsOffenseByCanon1376p2i2
    (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  c.actualEcclesiasticalGoods c.goods ∧
  c.actualAdministrativeResponsibilityForGoods c.offender c.delict c.goods ∧
  c.actualNegligentAdministrationConduct c.offender c.delict c.goods ∧
  c.reviewedOtherwiseGraveAdministrationNegligence c.offender c.delict c.goods ∧
  ¬ GraveFaultGoodsOffenseByCanon1376p2i1 c ∧ ¬ c.reviewedDeliberateGoodsOffense c.offender c.delict

/-- The preserved repair obligation concerns actual harm caused by the
same delict and independently reviewed repair liability (cf. c.128).
Its existence does not depend on the imposition of a penal sanction. -/
def RepairObligationByCanon1376 (c : EcclesiasticalGoodsOffenseByCanon1376) (harm : EventId) : Prop :=
  c.actualHarmCausedByDelict c.offender c.delict harm ∧ c.reviewedRepairLiabilityForHarm c.offender c.delict harm

/-- Actual satisfaction is supplied by qualified review. Section 110 of
the Guide discusses adequate indirect or symbolic repair where direct
full repair cannot be made; selection of a legally adequate remedy is
not inferred from imposition of a penalty or from a bare promise. -/
def OutstandingRepairObligationByCanon1376 (c : EcclesiasticalGoodsOffenseByCanon1376) (harm : EventId) : Prop :=
  RepairObligationByCanon1376 c harm ∧ ¬ c.actualReviewedSatisfactionOfRepairObligation c.offender c.delict harm

theorem canon1376p1i2_no_missing_legal_requirement_no_unauthorized_administration_trigger
    (c : EcclesiasticalGoodsOffenseByCanon1376)
    (noUnmetRequirement : ¬ UnmetGoodsAdministrationRequirementByCanon1376p1i2 c) :
    ¬ UnauthorizedGoodsAdministrationByCanon1376p1i2 c :=
  fun offense => noUnmetRequirement offense.2.2

theorem canon1376p2i1_grave_culpability_is_required_for_the_grave_fault_route
    (c : EcclesiasticalGoodsOffenseByCanon1376)
    (notGrave : ¬ GravePersonalCulpaForActualOmissionByCanon1376p2i1 c) :
    ¬ GraveFaultGoodsOffenseByCanon1376p2i1 c :=
  fun offense => notGrave offense.2.1

/-! C.1377 distinguishes giving/promising and accepting an illicit benefit,
then separately addresses excess charges or personal benefit in exercising
office. -/
inductive BriberyBenefitFormByCanon1377p1 where
  | giftOfferedOrGiven | promise
  deriving DecidableEq, Repr

inductive BriberyRequestedConductByCanon1377p1 where
  | act | omission
  deriving DecidableEq, Repr

inductive BriberyOfficeOrFunctionByCanon1377 where
  | office (office : OfficeId) | function (functionId : EventId)
  deriving DecidableEq, Repr

inductive BriberyPartyByCanon1377p1 where
  | giver | acceptor
  deriving DecidableEq, Repr

structure EcclesialBriberyByCanon1377 where
  giver : PhysicalPersonId
  recipient : PhysicalPersonId
  activeDelict : EventId
  passiveDelict : EventId
  transaction : EventId
  benefit : EventId
  benefitForm : BriberyBenefitFormByCanon1377p1
  requestedAct : ActId
  requestedConduct : BriberyRequestedConductByCanon1377p1
  officeOrFunction : BriberyOfficeOrFunctionByCanon1377
  actualRecipientExercisesChurchOfficeOrFunction : PhysicalPersonId → EventId → BriberyOfficeOrFunctionByCanon1377 → Prop
  actualGiftOrPromise : PhysicalPersonId → EventId → PhysicalPersonId → EventId → EventId → BriberyBenefitFormByCanon1377p1 → Prop
  actualGiftOrPromiseForRequestedConduct : PhysicalPersonId → EventId → PhysicalPersonId → EventId → EventId → BriberyBenefitFormByCanon1377p1 → ActId → BriberyRequestedConductByCanon1377p1 → Prop
  actualUnlawfulRequestedConduct : PhysicalPersonId → BriberyOfficeOrFunctionByCanon1377 → ActId → BriberyRequestedConductByCanon1377p1 → Prop
  actualAcceptanceOfIllicitGiftOrPromise : PhysicalPersonId → EventId → PhysicalPersonId → EventId → EventId → BriberyBenefitFormByCanon1377p1 → ActId → BriberyRequestedConductByCanon1377p1 → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualHarmCausedByDelict : PhysicalPersonId → EventId → EventId → Prop
  reviewedRepairLiabilityForHarm : PhysicalPersonId → EventId → EventId → Prop
  actualReviewedSatisfactionOfRepairObligation : PhysicalPersonId → EventId → EventId → Prop

def BriberyOfferTriggerByCanon1377p1 (c : EcclesialBriberyByCanon1377) : Prop :=
  c.giver ≠ c.recipient ∧
  c.actualRecipientExercisesChurchOfficeOrFunction c.recipient c.transaction c.officeOrFunction ∧
  c.actualGiftOrPromise c.giver c.activeDelict c.recipient c.transaction c.benefit c.benefitForm ∧
  c.actualGiftOrPromiseForRequestedConduct c.giver c.activeDelict c.recipient c.transaction c.benefit c.benefitForm c.requestedAct c.requestedConduct ∧
  c.actualUnlawfulRequestedConduct c.recipient c.officeOrFunction c.requestedAct c.requestedConduct

/-- The passive alternative concerns the same actual illicit gift or
promise. It does not require the giver to have been found punishable, or
the requested unlawful conduct to have been performed. -/
def BriberyAcceptanceTriggerByCanon1377p1 (c : EcclesialBriberyByCanon1377) : Prop :=
  BriberyOfferTriggerByCanon1377p1 c ∧
  c.actualAcceptanceOfIllicitGiftOrPromise c.recipient c.passiveDelict c.giver c.transaction c.benefit
    c.benefitForm c.requestedAct c.requestedConduct

def ActiveBriberyPenaltyDutyByCanon1377p1 (c : EcclesialBriberyByCanon1377) : Prop :=
  BriberyOfferTriggerByCanon1377p1 c ∧ c.reviewedGeneralPenaltyConditions c.giver c.activeDelict

def PassiveBriberyPenaltyDutyByCanon1377p1 (c : EcclesialBriberyByCanon1377) : Prop :=
  BriberyAcceptanceTriggerByCanon1377p1 c ∧ c.reviewedGeneralPenaltyConditions c.recipient c.passiveDelict

def BriberyPartyOffenderByCanon1377p1 (c : EcclesialBriberyByCanon1377) : BriberyPartyByCanon1377p1 → PhysicalPersonId
  | .giver => c.giver
  | .acceptor => c.recipient

def BriberyPartyDelictByCanon1377p1 (c : EcclesialBriberyByCanon1377) : BriberyPartyByCanon1377p1 → EventId
  | .giver => c.activeDelict
  | .acceptor => c.passiveDelict

def BriberyRepairObligationByCanon1377p1 (c : EcclesialBriberyByCanon1377) (party : BriberyPartyByCanon1377p1) (harm : EventId) : Prop :=
  c.actualHarmCausedByDelict (BriberyPartyOffenderByCanon1377p1 c party) (BriberyPartyDelictByCanon1377p1 c party) harm ∧
  c.reviewedRepairLiabilityForHarm (BriberyPartyOffenderByCanon1377p1 c party) (BriberyPartyDelictByCanon1377p1 c party) harm

def OutstandingBriberyRepairObligationByCanon1377p1 (c : EcclesialBriberyByCanon1377) (party : BriberyPartyByCanon1377p1) (harm : EventId) : Prop :=
  BriberyRepairObligationByCanon1377p1 c party harm ∧
  ¬ c.actualReviewedSatisfactionOfRepairObligation (BriberyPartyOffenderByCanon1377p1 c party) (BriberyPartyDelictByCanon1377p1 c party) harm

/-- A demand made while exercising an office or function is distinct
from an illicit offer made to that officeholder by someone else. The
three statutory demand alternatives do not require actual payment. -/
structure EcclesialExcessChargeByCanon1377p2 where
  offender : PhysicalPersonId
  delict : EventId
  officeOrFunction : BriberyOfficeOrFunctionByCanon1377
  exerciseActivity : EventId
  demand : EventId
  requestedFrom : SubjectId
  requestedOffering : Nat
  establishedOffering : Nat
  requestedDenomination : String
  establishedDenomination : String
  requestedBenefit : EventId
  actualExerciseOfOfficeOrFunction : PhysicalPersonId → EventId → BriberyOfficeOrFunctionByCanon1377 → Prop
  actualIllegitimateDemandWithinExercise : PhysicalPersonId → EventId → EventId → BriberyOfficeOrFunctionByCanon1377 → EventId → SubjectId → Prop
  actualOfferingAmountDemanded : PhysicalPersonId → EventId → EventId → SubjectId → Nat → String → Prop
  actualOfferingAmountEstablishedForActivity : BriberyOfficeOrFunctionByCanon1377 → EventId → Nat → String → Prop
  actualAdditionalSumDemanded : PhysicalPersonId → EventId → EventId → SubjectId → Prop
  actualThingDemandedForOwnBenefit : PhysicalPersonId → EventId → EventId → SubjectId → EventId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualHarmCausedByDelict : PhysicalPersonId → EventId → EventId → Prop
  reviewedRepairLiabilityForHarm : PhysicalPersonId → EventId → EventId → Prop
  actualReviewedSatisfactionOfRepairObligation : PhysicalPersonId → EventId → EventId → Prop

def ExcessOfferingDemandByCanon1377p2 (c : EcclesialExcessChargeByCanon1377p2) : Prop :=
  c.actualOfferingAmountDemanded c.offender c.delict c.demand c.requestedFrom c.requestedOffering c.requestedDenomination ∧
  c.actualOfferingAmountEstablishedForActivity c.officeOrFunction c.exerciseActivity c.establishedOffering c.establishedDenomination ∧
  c.requestedDenomination = c.establishedDenomination ∧ c.establishedOffering < c.requestedOffering

def AdditionalSumDemandByCanon1377p2 (c : EcclesialExcessChargeByCanon1377p2) : Prop :=
  c.actualAdditionalSumDemanded c.offender c.delict c.demand c.requestedFrom

def PersonalBenefitDemandByCanon1377p2 (c : EcclesialExcessChargeByCanon1377p2) : Prop :=
  c.actualThingDemandedForOwnBenefit c.offender c.delict c.demand c.requestedFrom c.requestedBenefit

def ExcessChargeTriggerByCanon1377p2 (c : EcclesialExcessChargeByCanon1377p2) : Prop :=
  c.actualExerciseOfOfficeOrFunction c.offender c.exerciseActivity c.officeOrFunction ∧
  c.actualIllegitimateDemandWithinExercise c.offender c.delict c.exerciseActivity c.officeOrFunction c.demand c.requestedFrom ∧
  (ExcessOfferingDemandByCanon1377p2 c ∨ AdditionalSumDemandByCanon1377p2 c ∨ PersonalBenefitDemandByCanon1377p2 c)

def ExcessChargePenaltyDutyByCanon1377p2 (c : EcclesialExcessChargeByCanon1377p2) : Prop :=
  ExcessChargeTriggerByCanon1377p2 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict

def ExcessChargeRepairObligationByCanon1377p2 (c : EcclesialExcessChargeByCanon1377p2) (harm : EventId) : Prop :=
  c.actualHarmCausedByDelict c.offender c.delict harm ∧ c.reviewedRepairLiabilityForHarm c.offender c.delict harm

def OutstandingExcessChargeRepairObligationByCanon1377p2 (c : EcclesialExcessChargeByCanon1377p2) (harm : EventId) : Prop :=
  ExcessChargeRepairObligationByCanon1377p2 c harm ∧ ¬ c.actualReviewedSatisfactionOfRepairObligation c.offender c.delict harm

theorem canon1377p2_no_excess_if_offering_does_not_exceed_established
    (c : EcclesialExcessChargeByCanon1377p2) (notExcess : ¬ c.establishedOffering < c.requestedOffering) :
    ¬ ExcessOfferingDemandByCanon1377p2 c := fun excess => notExcess excess.2.2.2

theorem canon1377p1_no_illicit_intent_no_bribery_offer_trigger
    (c : EcclesialBriberyByCanon1377)
    (noIllicitIntent : ¬ c.actualGiftOrPromiseForRequestedConduct c.giver c.activeDelict c.recipient c.transaction c.benefit c.benefitForm c.requestedAct c.requestedConduct) :
    ¬ BriberyOfferTriggerByCanon1377p1 c := fun offer => noIllicitIntent offer.2.2.2.1

/-! C.1378 distinguishes abuse of ecclesiastical power, office, or function
from culpably negligent illicit acts/omissions that cause damage or scandal. -/
inductive AbusedEcclesiasticalCapacityByCanon1378p1 where
  | power (identity : EventId)
  | office (identity : OfficeId)
  | function (identity : EventId)

inductive AbuseConductByCanon1378p1 where
  | act | omission

structure EcclesiasticalAbuseByCanon1378p1 where
  offender : PhysicalPersonId
  delict : EventId
  conduct : EventId
  conductKind : AbuseConductByCanon1378p1
  capacity : AbusedEcclesiasticalCapacityByCanon1378p1
  actualHoldsEcclesiasticalCapacity : PhysicalPersonId → EventId → AbusedEcclesiasticalCapacityByCanon1378p1 → Prop
  actualVoluntaryAbuseOfCapacity : PhysicalPersonId → EventId → EventId → AbuseConductByCanon1378p1 →
    AbusedEcclesiasticalCapacityByCanon1378p1 → Prop
  reviewedCaseNotAlreadyProvidedFor : PhysicalPersonId → EventId → EventId → Prop
  knownCaseAlreadyProvidedFor : PhysicalPersonId → EventId → EventId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualHarmCausedByDelict : PhysicalPersonId → EventId → EventId → Prop
  reviewedRepairLiabilityForHarm : PhysicalPersonId → EventId → EventId → Prop
  actualReviewedSatisfactionOfRepairObligation : PhysicalPersonId → EventId → EventId → Prop

def AbuseTriggerByCanon1378p1 (c : EcclesiasticalAbuseByCanon1378p1) : Prop :=
  c.actualHoldsEcclesiasticalCapacity c.offender c.conduct c.capacity ∧
  c.actualVoluntaryAbuseOfCapacity c.offender c.delict c.conduct c.conductKind c.capacity ∧
  c.reviewedCaseNotAlreadyProvidedFor c.offender c.delict c.conduct ∧
  ¬ c.knownCaseAlreadyProvidedFor c.offender c.delict c.conduct

def AbusePenaltyDutyByCanon1378p1 (c : EcclesiasticalAbuseByCanon1378p1) : Prop :=
  AbuseTriggerByCanon1378p1 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict

def AbuseRepairObligationByCanon1378p1 (c : EcclesiasticalAbuseByCanon1378p1) (harm : EventId) : Prop :=
  c.actualHarmCausedByDelict c.offender c.delict harm ∧ c.reviewedRepairLiabilityForHarm c.offender c.delict harm

def OutstandingAbuseRepairObligationByCanon1378p1 (c : EcclesiasticalAbuseByCanon1378p1) (harm : EventId) : Prop :=
  AbuseRepairObligationByCanon1378p1 c harm ∧ ¬ c.actualReviewedSatisfactionOfRepairObligation c.offender c.delict harm

structure NegligentEcclesiasticalAbuseByCanon1378p2 where
  offender : PhysicalPersonId
  delict : EventId
  conduct : EventId
  conductKind : AbuseConductByCanon1378p1
  capacity : AbusedEcclesiasticalCapacityByCanon1378p1
  actualHoldsEcclesiasticalCapacity : PhysicalPersonId → EventId → AbusedEcclesiasticalCapacityByCanon1378p1 → Prop
  actualActOrOmissionOfCapacity : PhysicalPersonId → EventId → EventId → AbuseConductByCanon1378p1 →
    AbusedEcclesiasticalCapacityByCanon1378p1 → Prop
  reviewedConductIllegitimate : PhysicalPersonId → EventId → EventId → Prop
  reviewedConductThroughCulpableNegligence : PhysicalPersonId → EventId → EventId → Prop
  actualHarmToSubjectFromConduct : PhysicalPersonId → EventId → EventId → SubjectId → EventId → Prop
  actualScandalFromConduct : PhysicalPersonId → EventId → EventId → EventId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  reviewedRepairLiabilityForHarm : PhysicalPersonId → EventId → EventId → SubjectId → EventId → Prop
  actualReviewedSatisfactionOfRepairObligation : PhysicalPersonId → EventId → EventId → SubjectId → EventId → Prop

def NegligentAbuseHarmToAnotherByCanon1378p2 (c : NegligentEcclesiasticalAbuseByCanon1378p2) : Prop :=
  ∃ subject harm, subject ≠ .physical c.offender ∧
    c.actualHarmToSubjectFromConduct c.offender c.delict c.conduct subject harm

def NegligentAbuseScandalByCanon1378p2 (c : NegligentEcclesiasticalAbuseByCanon1378p2) : Prop :=
  ∃ scandal, c.actualScandalFromConduct c.offender c.delict c.conduct scandal

def NegligentAbuseTriggerByCanon1378p2 (c : NegligentEcclesiasticalAbuseByCanon1378p2) : Prop :=
  c.actualHoldsEcclesiasticalCapacity c.offender c.conduct c.capacity ∧
  c.actualActOrOmissionOfCapacity c.offender c.delict c.conduct c.conductKind c.capacity ∧
  c.reviewedConductIllegitimate c.offender c.delict c.conduct ∧
  c.reviewedConductThroughCulpableNegligence c.offender c.delict c.conduct ∧
  (NegligentAbuseHarmToAnotherByCanon1378p2 c ∨ NegligentAbuseScandalByCanon1378p2 c)

def NegligentAbusePenaltyDutyByCanon1378p2 (c : NegligentEcclesiasticalAbuseByCanon1378p2) : Prop :=
  NegligentAbuseTriggerByCanon1378p2 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict

def NegligentAbuseRepairObligationByCanon1378p2 (c : NegligentEcclesiasticalAbuseByCanon1378p2)
    (subject : SubjectId) (harm : EventId) : Prop :=
  c.actualHarmToSubjectFromConduct c.offender c.delict c.conduct subject harm ∧
  c.reviewedRepairLiabilityForHarm c.offender c.delict c.conduct subject harm

def OutstandingNegligentAbuseRepairObligationByCanon1378p2 (c : NegligentEcclesiasticalAbuseByCanon1378p2)
    (subject : SubjectId) (harm : EventId) : Prop :=
  NegligentAbuseRepairObligationByCanon1378p2 c subject harm ∧
  ¬ c.actualReviewedSatisfactionOfRepairObligation c.offender c.delict c.conduct subject harm

theorem canon1378p2_no_damage_or_scandal_no_negligent_abuse_route
    (c : NegligentEcclesiasticalAbuseByCanon1378p2)
    (noHarm : ¬ NegligentAbuseHarmToAnotherByCanon1378p2 c)
    (noScandal : ¬ NegligentAbuseScandalByCanon1378p2 c) :
    ¬ NegligentAbuseTriggerByCanon1378p2 c :=
  fun trigger => trigger.2.2.2.2.elim noHarm noScandal

/-! Cc.1379-1384 concern sacramental conduct. Validity, faculties, and
prohibited-recipient status are supplied classifications and are not decided
by this penal model. -/
inductive RevisedListedSacramentalConductByCanon1379p1 where
  | nonpriestEucharisticAttempt | attemptedIncapableAbsolution | incapableConfessionHearing

inductive RevisedCensureReadingByCanon1379p1 where
  | cumulativeForCleric | statusSpecific

inductive RevisedAutomaticCensureByCanon1379p1 where
  | interdict | suspension

structure RevisedAutomaticCensureCaseByCanon1379p1 where
  offender : PhysicalPersonId
  delict : EventId
  act : EventId
  conduct : RevisedListedSacramentalConductByCanon1379p1
  reading : Option RevisedCensureReadingByCanon1379p1
  reviewedActualListedOffense : PhysicalPersonId → EventId → EventId → RevisedListedSacramentalConductByCanon1379p1 → Prop
  reviewedClericAtConduct : PhysicalPersonId → EventId → Prop
  reviewedNonclericAtConduct : PhysicalPersonId → EventId → Prop
  reviewedRevisedAutomaticIncurrenceConditions : PhysicalPersonId → EventId → EventId → RevisedAutomaticCensureByCanon1379p1 → Prop
  knownRevisedCanon1323Exemption : PhysicalPersonId → EventId → Prop
  knownRevisedCanon1324p3Exclusion : PhysicalPersonId → EventId → Prop

def RevisedCensureStatusGroundByCanon1379p1 (c : RevisedAutomaticCensureCaseByCanon1379p1)
    (reading : RevisedCensureReadingByCanon1379p1) : RevisedAutomaticCensureByCanon1379p1 → Prop
  | .interdict =>
    match reading with
    | .cumulativeForCleric => True
    | .statusSpecific => c.reviewedNonclericAtConduct c.offender c.act ∧ ¬ c.reviewedClericAtConduct c.offender c.act
  | .suspension => c.reviewedClericAtConduct c.offender c.act ∧ ¬ c.reviewedNonclericAtConduct c.offender c.act

def RevisedAutomaticCensureGroundsByCanon1379p1 (c : RevisedAutomaticCensureCaseByCanon1379p1) : Prop :=
  c.reviewedActualListedOffense c.offender c.delict c.act c.conduct ∧
  ¬ c.knownRevisedCanon1323Exemption c.offender c.delict ∧
  ¬ c.knownRevisedCanon1324p3Exclusion c.offender c.delict

def RevisedAutomaticCensureRouteByCanon1379p1 (c : RevisedAutomaticCensureCaseByCanon1379p1)
    (kind : RevisedAutomaticCensureByCanon1379p1) : Prop :=
  RevisedAutomaticCensureGroundsByCanon1379p1 c ∧
  c.reviewedRevisedAutomaticIncurrenceConditions c.offender c.delict c.act kind ∧
  ∃ reading, c.reading = some reading ∧ RevisedCensureStatusGroundByCanon1379p1 c reading kind

theorem canon1379p1_2021_cumulative_reading_supports_both_reviewed_clerical_censures
    (c : RevisedAutomaticCensureCaseByCanon1379p1) (reading : c.reading = some .cumulativeForCleric)
    (grounds : RevisedAutomaticCensureGroundsByCanon1379p1 c)
    (cleric : c.reviewedClericAtConduct c.offender c.act)
    (notNoncleric : ¬ c.reviewedNonclericAtConduct c.offender c.act)
    (interdict : c.reviewedRevisedAutomaticIncurrenceConditions c.offender c.delict c.act .interdict)
    (suspension : c.reviewedRevisedAutomaticIncurrenceConditions c.offender c.delict c.act .suspension) :
    RevisedAutomaticCensureRouteByCanon1379p1 c .interdict ∧ RevisedAutomaticCensureRouteByCanon1379p1 c .suspension :=
  ⟨⟨grounds, interdict, .cumulativeForCleric, reading, True.intro⟩,
    ⟨grounds, suspension, .cumulativeForCleric, reading, cleric, notNoncleric⟩⟩

theorem canon1379p1_2021_status_specific_reading_supports_reviewed_censure
    (c : RevisedAutomaticCensureCaseByCanon1379p1) (kind : RevisedAutomaticCensureByCanon1379p1)
    (reading : c.reading = some .statusSpecific) (grounds : RevisedAutomaticCensureGroundsByCanon1379p1 c)
    (status : RevisedCensureStatusGroundByCanon1379p1 c .statusSpecific kind)
    (reviewed : c.reviewedRevisedAutomaticIncurrenceConditions c.offender c.delict c.act kind) :
    RevisedAutomaticCensureRouteByCanon1379p1 c kind :=
  ⟨grounds, reviewed, .statusSpecific, reading, status⟩

theorem canon1379p1_2021_status_specific_reading_excludes_clerical_interdict
    (c : RevisedAutomaticCensureCaseByCanon1379p1) (reading : c.reading = some .statusSpecific)
    (cleric : c.reviewedClericAtConduct c.offender c.act) :
    ¬ RevisedAutomaticCensureRouteByCanon1379p1 c .interdict := by
  intro route
  obtain ⟨selected, same, status⟩ := route.2.2
  have eq : selected = .statusSpecific := Option.some.inj (same.symm.trans reading)
  rw [eq] at status
  exact status.2 cleric

theorem canon1379p1_2021_no_reviewed_reading_no_automatic_censure_route
    (c : RevisedAutomaticCensureCaseByCanon1379p1) (unreviewed : c.reading = none)
    (kind : RevisedAutomaticCensureByCanon1379p1) :
    ¬ RevisedAutomaticCensureRouteByCanon1379p1 c kind := by
  intro route
  obtain ⟨reading, same, _⟩ := route.2.2
  rw [unreviewed] at same
  cases same

structure RevisedNonpriestEucharisticAttemptByCanon1379p1i1 where
  offender : PhysicalPersonId
  delict : EventId
  act : EventId
  reviewedNotPromotedToPriestlyOrder : PhysicalPersonId → EventId → Prop
  knownPromotedToPriestlyOrder : PhysicalPersonId → EventId → Prop
  actualLiturgicalEucharisticSacrificeAttempt : PhysicalPersonId → EventId → EventId → Prop

def RevisedEucharisticAttemptByCanon1379p1i1 (c : RevisedNonpriestEucharisticAttemptByCanon1379p1i1) : Prop :=
  c.reviewedNotPromotedToPriestlyOrder c.offender c.act ∧
  ¬ c.knownPromotedToPriestlyOrder c.offender c.act ∧
  c.actualLiturgicalEucharisticSacrificeAttempt c.offender c.delict c.act

def RevisedEucharisticAttemptCensureRouteByCanon1379p1i1
    (facts : RevisedNonpriestEucharisticAttemptByCanon1379p1i1)
    (heading : RevisedAutomaticCensureCaseByCanon1379p1) (kind : RevisedAutomaticCensureByCanon1379p1) : Prop :=
  facts.offender = heading.offender ∧ facts.delict = heading.delict ∧ facts.act = heading.act ∧
  heading.conduct = .nonpriestEucharisticAttempt ∧ RevisedEucharisticAttemptByCanon1379p1i1 facts ∧
  RevisedAutomaticCensureRouteByCanon1379p1 heading kind

theorem canon1379p1i1_2021_established_priesthood_excludes_nonpriest_attempt
    (c : RevisedNonpriestEucharisticAttemptByCanon1379p1i1)
    (priest : c.knownPromotedToPriestlyOrder c.offender c.act) :
    ¬ RevisedEucharisticAttemptByCanon1379p1i1 c := fun offense => offense.2.1 priest

theorem canon1379p1i1_2021_reviewed_nonpriest_actual_attempt_is_listed
    (c : RevisedNonpriestEucharisticAttemptByCanon1379p1i1)
    (notPromoted : c.reviewedNotPromotedToPriestlyOrder c.offender c.act)
    (noKnownPromotion : ¬ c.knownPromotedToPriestlyOrder c.offender c.act)
    (attempt : c.actualLiturgicalEucharisticSacrificeAttempt c.offender c.delict c.act) :
    RevisedEucharisticAttemptByCanon1379p1i1 c := ⟨notPromoted, noKnownPromotion, attempt⟩

inductive RevisedAbsolutionCapacityGroundByCanon1379p1i2 where
  | ordinaryFacultyAndOrders | dangerOfDeathByCanon976 | suppliedFacultyByCanon144 | otherReviewedGround

structure RevisedIncapablePenanceFactsByCanon1379p1i2 where
  offender : PhysicalPersonId
  delict : EventId
  act : EventId
  penitent : PhysicalPersonId
  actualAbsolutionAttempt : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Prop
  actualSacramentalConfessionHeard : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Prop
  reviewedUnableValidlyToAbsolve : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Prop
  reviewedValidCapacityGround : PhysicalPersonId → EventId → EventId → PhysicalPersonId →
    RevisedAbsolutionCapacityGroundByCanon1379p1i2 → Prop
  reviewedOutsideCanon1384 : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Prop
  knownCanon1384Case : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Prop

def RevisedIncapablePenanceConductByCanon1379p1i2 (c : RevisedIncapablePenanceFactsByCanon1379p1i2) :
    RevisedListedSacramentalConductByCanon1379p1 → Prop
  | .attemptedIncapableAbsolution => c.actualAbsolutionAttempt c.offender c.delict c.act c.penitent
  | .incapableConfessionHearing => c.actualSacramentalConfessionHeard c.offender c.delict c.act c.penitent
  | .nonpriestEucharisticAttempt => False

def RevisedIncapablePenanceOffenseByCanon1379p1i2 (c : RevisedIncapablePenanceFactsByCanon1379p1i2)
    (conduct : RevisedListedSacramentalConductByCanon1379p1) : Prop :=
  c.reviewedOutsideCanon1384 c.offender c.delict c.act c.penitent ∧
  ¬ c.knownCanon1384Case c.offender c.delict c.act c.penitent ∧
  c.reviewedUnableValidlyToAbsolve c.offender c.delict c.act c.penitent ∧
  (∀ ground, ¬ c.reviewedValidCapacityGround c.offender c.delict c.act c.penitent ground) ∧
  RevisedIncapablePenanceConductByCanon1379p1i2 c conduct

def RevisedIncapablePenanceCensureRouteByCanon1379p1i2
    (facts : RevisedIncapablePenanceFactsByCanon1379p1i2)
    (heading : RevisedAutomaticCensureCaseByCanon1379p1) (kind : RevisedAutomaticCensureByCanon1379p1) : Prop :=
  facts.offender = heading.offender ∧ facts.delict = heading.delict ∧ facts.act = heading.act ∧
  RevisedIncapablePenanceOffenseByCanon1379p1i2 facts heading.conduct ∧
  RevisedAutomaticCensureRouteByCanon1379p1 heading kind

theorem canon1379p1i2_2021_known_canon1384_case_excludes_penance_route
    (c : RevisedIncapablePenanceFactsByCanon1379p1i2) (conduct : RevisedListedSacramentalConductByCanon1379p1)
    (specific : c.knownCanon1384Case c.offender c.delict c.act c.penitent) :
    ¬ RevisedIncapablePenanceOffenseByCanon1379p1i2 c conduct := fun offense => offense.2.1 specific

theorem canon1379p1i2_2021_same_case_reviewed_capacity_excludes_incapacity_offense
    (c : RevisedIncapablePenanceFactsByCanon1379p1i2) (conduct : RevisedListedSacramentalConductByCanon1379p1)
    (ground : RevisedAbsolutionCapacityGroundByCanon1379p1i2)
    (capacity : c.reviewedValidCapacityGround c.offender c.delict c.act c.penitent ground) :
    ¬ RevisedIncapablePenanceOffenseByCanon1379p1i2 c conduct :=
  fun offense => offense.2.2.2.1 ground capacity

theorem canon1379p1i2_2021_incapacity_outside_c1384_and_actual_conduct_is_listed_offense
    (c : RevisedIncapablePenanceFactsByCanon1379p1i2) (conduct : RevisedListedSacramentalConductByCanon1379p1)
    (outside : c.reviewedOutsideCanon1384 c.offender c.delict c.act c.penitent)
    (noSpecific : ¬ c.knownCanon1384Case c.offender c.delict c.act c.penitent)
    (incapable : c.reviewedUnableValidlyToAbsolve c.offender c.delict c.act c.penitent)
    (noCapacity : ∀ ground, ¬ c.reviewedValidCapacityGround c.offender c.delict c.act c.penitent ground)
    (actual : RevisedIncapablePenanceConductByCanon1379p1i2 c conduct) :
    RevisedIncapablePenanceOffenseByCanon1379p1i2 c conduct :=
  ⟨outside, noSpecific, incapable, noCapacity, actual⟩

inductive SacredOrderDegreeByCanon1379p3 where
  | diaconate | presbyterate | episcopate

inductive AttemptedOrdinationPartyByCanon1379p3 where
  | conferrer | recipient

structure AttemptedOrdinationCaseByCanon1379p3 where
  conferrer : PhysicalPersonId
  recipient : PhysicalPersonId
  conferrerDelict : EventId
  recipientDelict : EventId
  act : EventId
  order : SacredOrderDegreeByCanon1379p3
  reviewedRecipientIsWoman : PhysicalPersonId → EventId → Prop
  actualAttemptToConferOrder : PhysicalPersonId → EventId → EventId → PhysicalPersonId → SacredOrderDegreeByCanon1379p3 → Prop
  actualAttemptToReceiveOrder : PhysicalPersonId → EventId → EventId → PhysicalPersonId → SacredOrderDegreeByCanon1379p3 → Prop
  reviewedAutomaticIncurrenceConditions : PhysicalPersonId → EventId → EventId → Prop
  knownRevisedCanon1323Exemption : PhysicalPersonId → EventId → Prop
  knownRevisedCanon1324p3Exclusion : PhysicalPersonId → EventId → Prop
  reviewedOffenderCleric : PhysicalPersonId → EventId → Prop
  knownOffenderNoncleric : PhysicalPersonId → EventId → Prop
  reviewedApplicableDismissal : PhysicalPersonId → EventId → EventId → Prop
  actualDismissalImposed : PhysicalPersonId → EventId → EventId → Prop

def AttemptedOrdinationPartyIdentityByCanon1379p3 (c : AttemptedOrdinationCaseByCanon1379p3) :
    AttemptedOrdinationPartyByCanon1379p3 → PhysicalPersonId × EventId
  | .conferrer => (c.conferrer, c.conferrerDelict)
  | .recipient => (c.recipient, c.recipientDelict)

def ReservedOrderOffenseByCanon1379p3 (c : AttemptedOrdinationCaseByCanon1379p3)
    (party : AttemptedOrdinationPartyByCanon1379p3) : Prop :=
  c.reviewedRecipientIsWoman c.recipient c.act ∧
  match party with
  | .conferrer => c.actualAttemptToConferOrder c.conferrer c.conferrerDelict c.act c.recipient c.order
  | .recipient => c.actualAttemptToReceiveOrder c.recipient c.recipientDelict c.act c.conferrer c.order

def ReservedLataeExcommunicationRouteByCanon1379p3 (c : AttemptedOrdinationCaseByCanon1379p3)
    (party : AttemptedOrdinationPartyByCanon1379p3) : Prop :=
  let (person, delict) := AttemptedOrdinationPartyIdentityByCanon1379p3 c party
  ReservedOrderOffenseByCanon1379p3 c party ∧ c.reviewedAutomaticIncurrenceConditions person delict c.act ∧
  ¬ c.knownRevisedCanon1323Exemption person delict ∧ ¬ c.knownRevisedCanon1324p3Exclusion person delict

def AttemptedOrdinationDismissalPermittedByCanon1379p3 (c : AttemptedOrdinationCaseByCanon1379p3)
    (party : AttemptedOrdinationPartyByCanon1379p3) : Prop :=
  let (person, delict) := AttemptedOrdinationPartyIdentityByCanon1379p3 c party
  ReservedOrderOffenseByCanon1379p3 c party ∧ c.reviewedOffenderCleric person c.act ∧
  ¬ c.knownOffenderNoncleric person c.act ∧ c.reviewedApplicableDismissal person delict c.act

def AttemptedOrdinationDismissalActuallyImposedByCanon1379p3 (c : AttemptedOrdinationCaseByCanon1379p3)
    (party : AttemptedOrdinationPartyByCanon1379p3) : Prop :=
  let (person, delict) := AttemptedOrdinationPartyIdentityByCanon1379p3 c party
  AttemptedOrdinationDismissalPermittedByCanon1379p3 c party ∧ c.actualDismissalImposed person delict c.act

theorem canon1379p3_2021_each_actual_attempt_has_own_reviewed_excommunication_route
    (c : AttemptedOrdinationCaseByCanon1379p3) (party : AttemptedOrdinationPartyByCanon1379p3)
    (offense : ReservedOrderOffenseByCanon1379p3 c party)
    (automatic : let (person, delict) := AttemptedOrdinationPartyIdentityByCanon1379p3 c party
      c.reviewedAutomaticIncurrenceConditions person delict c.act)
    (noExemption : let (person, delict) := AttemptedOrdinationPartyIdentityByCanon1379p3 c party
      ¬ c.knownRevisedCanon1323Exemption person delict)
    (noMitigation : let (person, delict) := AttemptedOrdinationPartyIdentityByCanon1379p3 c party
      ¬ c.knownRevisedCanon1324p3Exclusion person delict) :
    ReservedLataeExcommunicationRouteByCanon1379p3 c party := by
  cases party <;> exact ⟨offense, automatic, noExemption, noMitigation⟩

theorem canon1379p3_2021_reviewed_cleric_may_receive_dismissal
    (c : AttemptedOrdinationCaseByCanon1379p3) (party : AttemptedOrdinationPartyByCanon1379p3)
    (offense : ReservedOrderOffenseByCanon1379p3 c party)
    (cleric : let (person, _) := AttemptedOrdinationPartyIdentityByCanon1379p3 c party
      c.reviewedOffenderCleric person c.act)
    (notNoncleric : let (person, _) := AttemptedOrdinationPartyIdentityByCanon1379p3 c party
      ¬ c.knownOffenderNoncleric person c.act)
    (applicable : let (person, delict) := AttemptedOrdinationPartyIdentityByCanon1379p3 c party
      c.reviewedApplicableDismissal person delict c.act) :
    AttemptedOrdinationDismissalPermittedByCanon1379p3 c party := by
  cases party <;> exact ⟨offense, cleric, notNoncleric, applicable⟩


structure SacredSpeciesOffenseByCanon1382 where
  consecratedSpeciesDiscarded : Bool
  consecratedSpeciesTakenForSacrilegiousPurpose : Bool
  consecratedSpeciesRetainedForSacrilegiousPurpose : Bool
  sacrilegiousConsecrationOfBread : Bool
  sacrilegiousConsecrationOfWine : Bool
  actorIsCleric : Bool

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


structure SacredSpeciesPenaltyResponseByCanon1382 where
  facts : SacredSpeciesOffenseByCanon1382
  reservedLataeSententiaeExcommunicationIncurred : Prop
  clericAdditionalPenaltyMayBeApplied : Prop
  clericalDismissalNotExcluded : Prop
  gravityProportionatePenaltySelected : Prop
  dismissalNotExcludedForSacrilegiousConsecration : Prop

def Canon1382p2PenaltyConsequences (c : SacredSpeciesPenaltyResponseByCanon1382) : Prop :=
  SacrilegiousConsecrationByCanon1382p2 c.facts ->
    c.gravityProportionatePenaltySelected /\ c.dismissalNotExcludedForSacrilegiousConsecration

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
  assessment : OffenseAssessment
  exemptionEstablished : Bool
  mitigationEstablished : Bool
  aggravationEstablished : Bool
  penaltyChoice : Option MassStipendPenaltyChoiceByCanon1383
  authorityCompetent : Bool
  penaltyMode : PenaltyMode
  temperedOrPenanceSubstitutedWhenMitigated : Bool
  penaltyIncreasedWhenAggravated : Bool

def PunishmentRequiredByCanon1383 (c : MassStipendPenaltyResponseByCanon1383) : Prop :=
  PenalTriggerByCanon1383 c.facts /\
    AdjudicativePunishmentScreenByCanon1321p2 c.assessment /\
    c.exemptionEstablished = false

def ConformingPenaltyByCanon1383 (c : MassStipendPenaltyResponseByCanon1383) : Prop :=
  PunishmentRequiredByCanon1383 c /\
    c.penaltyChoice.isSome = true /\
    c.authorityCompetent = true /\
    c.penaltyMode = .ferendaeSententiae /\
    (c.mitigationEstablished = true →
      c.temperedOrPenanceSubstitutedWhenMitigated = true) /\
    (c.aggravationEstablished = true → c.penaltyIncreasedWhenAggravated = true)

theorem canon1383_illicit_mass_stipend_profit_enters_penalty_range
    (c : MassStipendPenaltyResponseByCanon1383)
    (illegitimate : c.facts.profitIllegitimate = true)
    (fromStipend : c.facts.profitDerivedFromMassStipend = true)
    (punishable : AdjudicativePunishmentScreenByCanon1321p2 c.assessment)
    (noExemption : c.exemptionEstablished = false) :
    PunishmentRequiredByCanon1383 c :=
  ⟨⟨illegitimate, fromStipend⟩, punishable, noExemption⟩

theorem canon1383_no_mass_stipend_source_blocks_this_penal_route
    (c : MassStipendPenaltyResponseByCanon1383)
    (unrelated : c.facts.profitDerivedFromMassStipend = false) :
    ¬ PunishmentRequiredByCanon1383 c := by
  intro duty
  exact Bool.noConfusion (unrelated.symm.trans duty.1.2)

theorem canon1383_exemption_blocks_this_penal_route
    (c : MassStipendPenaltyResponseByCanon1383)
    (exempt : c.exemptionEstablished = true) :
    ¬ PunishmentRequiredByCanon1383 c := by
  intro duty
  exact Bool.noConfusion (exempt.symm.trans duty.2.2)

theorem canon1383_selected_censure_or_c1336_penalty_requires_competent_ferendae_route
    (c : MassStipendPenaltyResponseByCanon1383)
    (conforming : ConformingPenaltyByCanon1383 c) :
    c.authorityCompetent = true /\ c.penaltyMode = .ferendaeSententiae /\
      (c.penaltyChoice = some .censure \/
        c.penaltyChoice = some .c1336Paragraphs2To4) := by
  rcases conforming with ⟨_, selected, competent, mode, _, _⟩
  refine ⟨competent, mode, ?_⟩
  cases choice : c.penaltyChoice with
  | none => simp [choice] at selected
  | some value =>
      cases value with
      | censure => exact Or.inl rfl
      | c1336Paragraphs2To4 => exact Or.inr rfl

theorem canon1383_unproved_external_violation_blocks_penal_duty
    (c : MassStipendPenaltyResponseByCanon1383)
    (unproved : ¬ c.assessment.evidenceEstablishesExternalViolation) :
    ¬ PunishmentRequiredByCanon1383 c := by
  intro duty
  exact unproved duty.2.1.2

theorem canon1383_mitigation_and_aggravation_require_distinct_adjustments
    (c : MassStipendPenaltyResponseByCanon1383)
    (conforming : ConformingPenaltyByCanon1383 c)
    (mitigated : c.mitigationEstablished = true)
    (aggravated : c.aggravationEstablished = true) :
    c.temperedOrPenanceSubstitutedWhenMitigated = true ∧
      c.penaltyIncreasedWhenAggravated = true :=
  ⟨conforming.2.2.2.2.1 mitigated, conforming.2.2.2.2.2 aggravated⟩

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
  isAccomplice : Bool
  participatesInOffense : Bool
  commonPlanToCommitOffense : Bool
  expresslyNamedInLawOrPrecept : Bool
  principalPenaltyConstitutedForOffense : Bool
  principalPenaltyMode : PenaltyMode
  offenseWasCommitted : Bool
  accompliceNamedInLawOrPrecept : Bool
  penaltyAttachedToOffense : Bool
  attachedOffensePenaltyMode : PenaltyMode
  offenseWouldHaveOccurredWithoutAccomplice : Bool
  penaltyByNatureCanAffectAccomplice : Bool

def FerendaeAccomplicePenaltyRequiredByCanon1329p1
    (c : AccompliceAssessmentByCanon1329) : Prop :=
  c.participatesInOffense = true ∧ c.commonPlanToCommitOffense = true ∧
    c.expresslyNamedInLawOrPrecept = false ∧ c.principalPenaltyConstitutedForOffense = true ∧
    c.principalPenaltyMode = .ferendaeSententiae

def UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2
    (c : AccompliceAssessmentByCanon1329) : Prop :=
  c.isAccomplice = true ∧ c.participatesInOffense = true ∧ c.offenseWasCommitted = true ∧
    c.accompliceNamedInLawOrPrecept = false ∧ c.penaltyAttachedToOffense = true ∧
    c.attachedOffensePenaltyMode = .lataeSententiae

def UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2
    (c : AccompliceAssessmentByCanon1329) : Prop :=
  UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c ∧
    c.offenseWouldHaveOccurredWithoutAccomplice = false ∧
    c.penaltyByNatureCanAffectAccomplice = true

theorem canon1329p1_no_common_plan_no_ferendae_accomplice_duty_ground
    (c : AccompliceAssessmentByCanon1329) (noPlan : c.commonPlanToCommitOffense = false) :
    Not (FerendaeAccomplicePenaltyRequiredByCanon1329p1 c) := by
  intro liable
  exact Bool.noConfusion (noPlan.symm.trans liable.2.1)

theorem canon1329p2_nonessential_cooperation_excludes_this_automatic_ground
    (c : AccompliceAssessmentByCanon1329)
    (notEssential : c.offenseWouldHaveOccurredWithoutAccomplice = true) :
    ¬ UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2 c := by
  simp [UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2, notEssential]

/-! Original c.1329 §1 specifies the normative subjection of actual
unlisted participants in a common plan. Penalty selection is a separately
reviewed comparison, including the identity of the principal penalty. -/
inductive AccomplicePenaltySelectionByCanon1329p1 where
  | samePrincipalPenalty
  | otherPenaltyEqualGravity
  | otherPenaltyLesserGravity
  | otherPenaltyGreaterGravity
  | comparisonNotEstablished
  deriving DecidableEq

def AccomplicePenaltySelectionWithinScopeByCanon1329p1
    (selection : AccomplicePenaltySelectionByCanon1329p1) : Prop :=
  selection = .samePrincipalPenalty ∨ selection = .otherPenaltyEqualGravity ∨
    selection = .otherPenaltyLesserGravity

structure AccompliceOutcomeByCanon1329p1 where
  facts : AccompliceAssessmentByCanon1329
  reviewedSelection : AccomplicePenaltySelectionByCanon1329p1

def FerendaeAccompliceSelectionCompliesByCanon1329p1
    (c : AccompliceOutcomeByCanon1329p1) : Prop :=
  FerendaeAccomplicePenaltyRequiredByCanon1329p1 c.facts ∧
    AccomplicePenaltySelectionWithinScopeByCanon1329p1 c.reviewedSelection

theorem canon1329p1_2021_established_case_requires_ferendae_penalty
    (c : AccompliceAssessmentByCanon1329)
    (participant : c.participatesInOffense = true)
    (plan : c.commonPlanToCommitOffense = true)
    (unlisted : c.expresslyNamedInLawOrPrecept = false)
    (prescribed : c.principalPenaltyConstitutedForOffense = true)
    (mode : c.principalPenaltyMode = .ferendaeSententiae) :
    FerendaeAccomplicePenaltyRequiredByCanon1329p1 c :=
  ⟨participant, plan, unlisted, prescribed, mode⟩

theorem canon1329p1_2021_established_case_and_within_scope_selection_complies
    (c : AccompliceOutcomeByCanon1329p1)
    (required : FerendaeAccomplicePenaltyRequiredByCanon1329p1 c.facts)
    (selection : AccomplicePenaltySelectionWithinScopeByCanon1329p1 c.reviewedSelection) :
    FerendaeAccompliceSelectionCompliesByCanon1329p1 c :=
  ⟨required, selection⟩

theorem canon1329p1_2021_graver_selection_outside_route
    (c : AccompliceOutcomeByCanon1329p1)
    (graver : c.reviewedSelection = .otherPenaltyGreaterGravity) :
    ¬ FerendaeAccompliceSelectionCompliesByCanon1329p1 c := by
  simp [FerendaeAccompliceSelectionCompliesByCanon1329p1,
    AccomplicePenaltySelectionWithinScopeByCanon1329p1, graver]

abbrev OriginalCanon1329Outcome := AccompliceOutcomeByCanon1329p1

def OriginalFerendaeAccomplicePenaltyByCanon1329p1
    (c : OriginalCanon1329Outcome) : Prop :=
  FerendaeAccompliceSelectionCompliesByCanon1329p1 c

theorem canon1329p1_1983_established_case_requires_ferendae_penalty
    (c : AccompliceAssessmentByCanon1329)
    (participant : c.participatesInOffense = true)
    (plan : c.commonPlanToCommitOffense = true)
    (unlisted : c.expresslyNamedInLawOrPrecept = false)
    (prescribed : c.principalPenaltyConstitutedForOffense = true)
    (mode : c.principalPenaltyMode = .ferendaeSententiae) :
    FerendaeAccomplicePenaltyRequiredByCanon1329p1 c :=
  ⟨participant, plan, unlisted, prescribed, mode⟩

theorem canon1329p1_1983_common_plan_permits_same_or_lesser_gravity
    (c : OriginalCanon1329Outcome)
    (trigger : FerendaeAccomplicePenaltyRequiredByCanon1329p1 c.facts)
    (withinScope : AccomplicePenaltySelectionWithinScopeByCanon1329p1 c.reviewedSelection) :
    OriginalFerendaeAccomplicePenaltyByCanon1329p1 c :=
  ⟨trigger, withinScope⟩

theorem canon1329p1_1983_graver_accomplice_penalty_is_outside_this_route
    (c : OriginalCanon1329Outcome)
    (graver : c.reviewedSelection = .otherPenaltyGreaterGravity) :
    ¬ OriginalFerendaeAccomplicePenaltyByCanon1329p1 c := by
  exact canon1329p1_2021_graver_selection_outside_route c graver

theorem canon1329p1_1983_participation_and_constituted_principal_penalty_required
    (c : AccompliceAssessmentByCanon1329)
    (missingCase : c.participatesInOffense = false ∨ c.principalPenaltyConstitutedForOffense = false) :
    ¬ FerendaeAccomplicePenaltyRequiredByCanon1329p1 c := by
  rcases missingCase with noParticipation | noPenalty
  · simp [FerendaeAccomplicePenaltyRequiredByCanon1329p1, noParticipation]
  · simp [FerendaeAccomplicePenaltyRequiredByCanon1329p1, noPenalty]

def FerendaeFallbackPermittedByCanon1329p2
    (c : AccompliceAssessmentByCanon1329) : Prop :=
  UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c ∧
    (c.offenseWouldHaveOccurredWithoutAccomplice = true ∨
      c.penaltyByNatureCanAffectAccomplice = false)

theorem canon1329p2_2021_indispensable_suitable_cooperator_has_automatic_incurrence_ground
    (c : AccompliceAssessmentByCanon1329)
    (sourceCase : UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c)
    (indispensable : c.offenseWouldHaveOccurredWithoutAccomplice = false)
    (suitable : c.penaltyByNatureCanAffectAccomplice = true) :
    UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2 c :=
  ⟨sourceCase, indispensable, suitable⟩

theorem canon1329p2_2021_nonessential_or_unsuitable_cooperator_has_permissive_fallback
    (c : AccompliceAssessmentByCanon1329)
    (sourceCase : UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c)
    (otherwise : c.offenseWouldHaveOccurredWithoutAccomplice = true ∨
      c.penaltyByNatureCanAffectAccomplice = false) :
    FerendaeFallbackPermittedByCanon1329p2 c :=
  ⟨sourceCase, otherwise⟩

theorem canon1329p2_2021_missing_committed_offense_blocks_both_local_routes
    (c : AccompliceAssessmentByCanon1329) (notCommitted : c.offenseWasCommitted = false) :
    ¬ UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2 c ∧
      ¬ FerendaeFallbackPermittedByCanon1329p2 c := by
  simp [UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2,
    FerendaeFallbackPermittedByCanon1329p2,
    UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2, notCommitted]

def OriginalLataeAccomplicePenaltyByCanon1329p2
    (c : AccompliceAssessmentByCanon1329) : Prop :=
  UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2 c

def OriginalFerendaeFallbackPermittedByCanon1329p2
    (c : AccompliceAssessmentByCanon1329) : Prop :=
  FerendaeFallbackPermittedByCanon1329p2 c

theorem canon1329p2_1983_indispensable_suitable_cooperator_incurs_automatic_penalty
    (c : AccompliceAssessmentByCanon1329)
    (sourceCase : UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c)
    (indispensable : c.offenseWouldHaveOccurredWithoutAccomplice = false)
    (canAffect : c.penaltyByNatureCanAffectAccomplice = true) :
    OriginalLataeAccomplicePenaltyByCanon1329p2 c :=
  ⟨sourceCase, indispensable, canAffect⟩

theorem canon1329p2_1983_nonessential_cooperator_has_imposed_fallback
    (c : AccompliceAssessmentByCanon1329)
    (sourceCase : UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c)
    (nonessential : c.offenseWouldHaveOccurredWithoutAccomplice = true) :
    OriginalFerendaeFallbackPermittedByCanon1329p2 c :=
  ⟨sourceCase, Or.inl nonessential⟩

theorem canon1329p2_1983_unsuitable_automatic_penalty_has_imposed_fallback
    (c : AccompliceAssessmentByCanon1329)
    (sourceCase : UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c)
    (unsuitable : c.penaltyByNatureCanAffectAccomplice = false) :
    OriginalFerendaeFallbackPermittedByCanon1329p2 c :=
  ⟨sourceCase, Or.inr unsuitable⟩

theorem canon1329p2_1983_no_attached_penalty_no_incurrence_or_fallback
    (c : AccompliceAssessmentByCanon1329)
    (none : c.penaltyAttachedToOffense = false) :
    ¬ OriginalLataeAccomplicePenaltyByCanon1329p2 c ∧
      ¬ OriginalFerendaeFallbackPermittedByCanon1329p2 c := by
  simp [OriginalLataeAccomplicePenaltyByCanon1329p2,
    UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2,
    OriginalFerendaeFallbackPermittedByCanon1329p2, FerendaeFallbackPermittedByCanon1329p2,
    UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2, none]

/-! C.1318 constrains the creation of automatic penalties and censures.
Whether a concrete offense meets the legal threshold remains a reviewed input. -/
-- The revised text concerns exceptional intentional offenses and retains a
-- separate restriction for all censures, especially excommunication.
structure Canon1318RevisedLegislationCase where
  isAutomaticPenalty : Bool
  offenseSingular : Bool
  offenseIntentional : Bool
  greaterScandalPossible : Bool
  ferendaePenaltyCannotEffectivelyPunish : Bool
  penaltyIsCensure : Bool
  censureCreatedWithMaximumModeration : Bool
  offenseOfSpecialGravity : Bool

def PassesRevisedCanon1318AutomaticFilter (c : Canon1318RevisedLegislationCase) : Prop :=
  c.isAutomaticPenalty = false ∨
    (c.offenseSingular = true ∧ c.offenseIntentional = true ∧
      (c.greaterScandalPossible = true ∨ c.ferendaePenaltyCannotEffectivelyPunish = true))

def PassesRevisedCanon1318CensureFilter (c : Canon1318RevisedLegislationCase) : Prop :=
  c.penaltyIsCensure = false ∨
    (c.censureCreatedWithMaximumModeration = true ∧ c.offenseOfSpecialGravity = true)

-- These are local necessary restrictions on the proposed law, not a
-- general sufficient permission to enact penalties.
def PassesRevisedCanon1318Filters (c : Canon1318RevisedLegislationCase) : Prop :=
  PassesRevisedCanon1318AutomaticFilter c ∧ PassesRevisedCanon1318CensureFilter c

theorem canon1318_automatic_penalty_requires_singular_intentional_offense
    (c : Canon1318RevisedLegislationCase)
    (automatic : c.isAutomaticPenalty = true)
    (passes : PassesRevisedCanon1318Filters c) :
    c.offenseSingular = true ∧ c.offenseIntentional = true ∧
      (c.greaterScandalPossible = true ∨ c.ferendaePenaltyCannotEffectivelyPunish = true) := by
  rcases passes.1 with ordinary | exceptional
  · exact False.elim (Bool.noConfusion (automatic.symm.trans ordinary))
  · exact exceptional

theorem canon1318_censure_requires_maximum_moderation_and_special_gravity
    (c : Canon1318RevisedLegislationCase) (isCensure : c.penaltyIsCensure = true)
    (passes : PassesRevisedCanon1318Filters c) :
    c.censureCreatedWithMaximumModeration = true ∧ c.offenseOfSpecialGravity = true := by
  rcases passes.2 with notCensure | qualifications
  · exact False.elim (Bool.noConfusion (isCensure.symm.trans notCensure))
  · exact qualifications

/-! Original c.1318 uses its own grave-offense expression. Passing these
filters is only a c.1318 condition on proposed legislation, not a conclusion
that the law has been validly enacted or that a person incurs a sanction. -/
structure Canon1318OriginalLegislationCase where
  isAutomaticPenalty : Bool
  offenseSingularAndIntentional : Bool
  greaterScandalPossible : Bool
  ordinaryPenaltyIneffective : Bool
  isCensure : Bool
  maximumModeration : Bool
  offenseIsGraver : Bool

def PassesOriginalCanon1318AutomaticFilter
    (c : Canon1318OriginalLegislationCase) : Prop :=
  c.isAutomaticPenalty = false ∨
    (c.offenseSingularAndIntentional = true ∧
      (c.greaterScandalPossible = true ∨
        c.ordinaryPenaltyIneffective = true))

def PassesOriginalCanon1318CensureFilter
    (c : Canon1318OriginalLegislationCase) : Prop :=
  c.isCensure = false ∨
    (c.maximumModeration = true ∧ c.offenseIsGraver = true)

def PassesOriginalCanon1318Filters
    (c : Canon1318OriginalLegislationCase) : Prop :=
  PassesOriginalCanon1318AutomaticFilter c ∧
    PassesOriginalCanon1318CensureFilter c

theorem canon1318_1983_ordinary_noncensure_penalty_passes_both_special_filters
    (c : Canon1318OriginalLegislationCase)
    (ordinary : c.isAutomaticPenalty = false)
    (notCensure : c.isCensure = false) :
    PassesOriginalCanon1318Filters c :=
  ⟨Or.inl ordinary, Or.inl notCensure⟩

theorem canon1318_1983_automatic_penalty_needs_exceptional_intentional_offense
    (c : Canon1318OriginalLegislationCase)
    (automatic : c.isAutomaticPenalty = true)
    (passes : PassesOriginalCanon1318Filters c) :
    c.offenseSingularAndIntentional = true ∧
      (c.greaterScandalPossible = true ∨
        c.ordinaryPenaltyIneffective = true) := by
  rcases passes.1 with ordinary | exceptional
  · exact False.elim (Bool.noConfusion (automatic.symm.trans ordinary))
  · exact exceptional

theorem canon1318_1983_censure_needs_moderation_and_graver_offense
    (c : Canon1318OriginalLegislationCase)
    (censure : c.isCensure = true)
    (passes : PassesOriginalCanon1318Filters c) :
    c.maximumModeration = true ∧ c.offenseIsGraver = true := by
  rcases passes.2 with notCensure | qualifications
  · exact False.elim (Bool.noConfusion (censure.symm.trans notCensure))
  · exact qualifications

/-! C.1317 limits penal legislation to what is truly necessary for Church
discipline and excludes dismissal from the clerical state by an inferior
legislator. -/
theorem canon1317_inferior_legislator_cannot_establish_clerical_dismissal
    (c : PenalLegislationByCanon1317)
    (inferior : c.legislatorIsInferior = true)
    (dismissal : c.establishesDismissalFromClericalState = true) :
    Not (PenalLegislationPermittedByCanon1317 c) := by
  intro allowed
  rcases allowed.2 with notInferior | notDismissal
  · exact Bool.noConfusion (inferior.symm.trans notInferior)
  · exact Bool.noConfusion (dismissal.symm.trans notDismissal)

/-! The original 1983 text forbids a *particular law* from establishing
dismissal from the clerical state. The revised text instead names an inferior
legislator, so the historical source receives its own conditional predicate. -/
structure Canon1317OriginalLegislationCase where
  penaltyTrulyNecessaryForDiscipline : Bool
  proposedLawIsParticular : Bool
  establishesClericalDismissal : Bool

inductive OriginalPenaltyLegislationPermittedByCanon1317
    (c : Canon1317OriginalLegislationCase) : Prop where
  | necessaryWithoutForbiddenDismissal :
      c.penaltyTrulyNecessaryForDiscipline = true →
      (c.proposedLawIsParticular = false ∨
        c.establishesClericalDismissal = false) →
        OriginalPenaltyLegislationPermittedByCanon1317 c

theorem canon1317_1983_necessary_nondismissal_penalty_can_be_established
    (c : Canon1317OriginalLegislationCase)
    (necessary : c.penaltyTrulyNecessaryForDiscipline = true)
    (notDismissal : c.establishesClericalDismissal = false) :
    OriginalPenaltyLegislationPermittedByCanon1317 c :=
  .necessaryWithoutForbiddenDismissal necessary (Or.inr notDismissal)

theorem canon1317_1983_unnecessary_penalty_cannot_be_established
    (c : Canon1317OriginalLegislationCase)
    (unnecessary : c.penaltyTrulyNecessaryForDiscipline = false) :
    ¬ OriginalPenaltyLegislationPermittedByCanon1317 c := by
  intro permitted
  cases permitted with
  | necessaryWithoutForbiddenDismissal necessary _ =>
      exact Bool.noConfusion (unnecessary.symm.trans necessary)

theorem canon1317_1983_particular_law_cannot_establish_clerical_dismissal
    (c : Canon1317OriginalLegislationCase)
    (particular : c.proposedLawIsParticular = true)
    (dismissal : c.establishesClericalDismissal = true) :
    ¬ OriginalPenaltyLegislationPermittedByCanon1317 c := by
  intro permitted
  cases permitted with
  | necessaryWithoutForbiddenDismissal _ route =>
      rcases route with notParticular | notDismissal
      · exact Bool.noConfusion (particular.symm.trans notParticular)
      · exact Bool.noConfusion (dismissal.symm.trans notDismissal)

/-! C.1319 links penal precepts to external-forum governance competence and
excludes perpetual expiatory penalties; §2 retains the constraints of cc.1317-1318. -/
/-- Identity of the proposed precept, issuer and penalty under review. The
reference classifications must concern this very proposal. -/
structure PreceptPenaltyProposalIdentityByCanon1319 where
  preceptIdentity : Nat
  issuerIdentity : Nat
  penaltyIdentity : Nat
  deriving DecidableEq, Repr

structure PreceptReferenceReviewByCanon1319 where
  proposed : PreceptPenaltyProposalIdentityByCanon1319
  assessedUnder1317 : PreceptPenaltyProposalIdentityByCanon1319
  assessedUnder1318 : PreceptPenaltyProposalIdentityByCanon1319

def PreceptReferenceReviewMatchesByCanon1319 (review : PreceptReferenceReviewByCanon1319) : Prop :=
  review.assessedUnder1317 = review.proposed ∧ review.assessedUnder1318 = review.proposed

structure PenalPreceptByCanon1319 where
  authorityCanImposeExternalForumPrecepts : Bool
  preceptConformsToCanons48Through58 : Bool
  penaltyIsDeterminate : Bool
  penaltyIsPerpetualExpiatory : Bool
  matterMaturelyConsidered : Bool
  -- These are the supplied c.1317 and c.1318 classifications for the
  -- same proposed penalty and issuer. They do not assert validated law.
  proposedLegislation : PenalLegislationByCanon1317
  proposedPenalty : Canon1318RevisedLegislationCase
  referenceReview : PreceptReferenceReviewByCanon1319

def PenalPreceptAllowedByCanon1319p1 (c : PenalPreceptByCanon1319) : Prop :=
  c.authorityCanImposeExternalForumPrecepts = true ∧ c.penaltyIsDeterminate = true ∧
    c.penaltyIsPerpetualExpiatory = false ∧ c.preceptConformsToCanons48Through58 = true

-- The explicit revised cross-reference is recorded separately from the
-- supplied legal judgment that a proposed precept conforms to those norms.
def PreceptGovernanceReferenceByCanon1319p1 (canon : Nat) : Prop :=
  48 ≤ canon ∧ canon ≤ 58

theorem canon1319p1_revised_precept_requires_canons48_through58_conformity
    (c : PenalPreceptByCanon1319) (allowed : PenalPreceptAllowedByCanon1319p1 c) :
    c.preceptConformsToCanons48Through58 = true :=
  allowed.2.2.2

-- Explicit source-reference conditions on a proposed precept, not a
-- comprehensive judgment of its validity or canonical applicability.
def PenalPreceptAllowedByCanon1319p2 (c : PenalPreceptByCanon1319) : Prop :=
  PenalPreceptAllowedByCanon1319p1 c ∧ c.matterMaturelyConsidered = true ∧
    PenalLegislationPermittedByCanon1317 c.proposedLegislation ∧
    PassesRevisedCanon1318Filters c.proposedPenalty ∧
    PreceptReferenceReviewMatchesByCanon1319 c.referenceReview

theorem canon1319p1_perpetual_expiatory_penalty_cannot_be_threatened_by_precept
    (c : PenalPreceptByCanon1319)
    (perpetual : c.penaltyIsPerpetualExpiatory = true) :
    Not (PenalPreceptAllowedByCanon1319p1 c) := by
  intro allowed
  exact Bool.noConfusion (perpetual.symm.trans allowed.2.2.1)

theorem canon1319p1_indeterminate_penalty_cannot_be_threatened_by_precept
    (c : PenalPreceptByCanon1319)
    (indeterminate : c.penaltyIsDeterminate = false) :
    Not (PenalPreceptAllowedByCanon1319p1 c) := by
  intro allowed
  exact Bool.noConfusion (indeterminate.symm.trans allowed.2.1)

theorem canon1319p1_lack_of_precept_competence_blocks_penal_precept
    (c : PenalPreceptByCanon1319)
    (noCompetence : c.authorityCanImposeExternalForumPrecepts = false) :
    Not (PenalPreceptAllowedByCanon1319p1 c) := by
  intro allowed
  exact Bool.noConfusion (noCompetence.symm.trans allowed.1)

theorem canon1319p2_precept_requires_canon1317_and_canon1318_filters
    (c : PenalPreceptByCanon1319)
    (allowed : PenalPreceptAllowedByCanon1319p2 c) :
    c.matterMaturelyConsidered = true ∧
    PenalLegislationPermittedByCanon1317 c.proposedLegislation ∧
      PassesRevisedCanon1318Filters c.proposedPenalty :=
  ⟨allowed.2.1, allowed.2.2.1, allowed.2.2.2.1⟩

theorem canon1319p2_absent_canon1317_necessity_blocks_penal_precept
    (c : PenalPreceptByCanon1319)
    (notNecessary : c.proposedLegislation.necessaryForEcclesiasticalDiscipline = false) :
    ¬ PenalPreceptAllowedByCanon1319p2 c := by
  intro allowed
  exact Bool.noConfusion (notNecessary.symm.trans allowed.2.2.1.1)

theorem canon1319p2_failed_canon1318_filter_blocks_penal_precept
    (c : PenalPreceptByCanon1319)
    (fails : ¬ PassesRevisedCanon1318Filters c.proposedPenalty) :
    ¬ PenalPreceptAllowedByCanon1319p2 c := by
  intro allowed
  exact fails allowed.2.2.2.1

theorem canon1319p2_unconsidered_matter_fails_precept_conditions
    (c : PenalPreceptByCanon1319)
    (unconsidered : c.matterMaturelyConsidered = false) :
    ¬ PenalPreceptAllowedByCanon1319p2 c := by
  intro allowed
  exact Bool.noConfusion (unconsidered.symm.trans allowed.2.1)

/-! Original c.1319 §1 permits only determined, nonperpetual penalties by a
precept within external-forum governance competence. Section 2 adds mature
consideration and the applicable original cc.1317–1318 constraints. Passing
these tests does not assert that any precept was issued or is in force. -/
structure Canon1319OriginalPreceptCase where
  externalForumPreceptCompetence : Bool
  penaltyDeterminate : Bool
  penaltyPerpetualExpiatory : Bool
  matureConsideration : Bool
  proposedLegislation : Canon1317OriginalLegislationCase
  proposedPenalty : Canon1318OriginalLegislationCase
  referenceReview : PreceptReferenceReviewByCanon1319

def OriginalPreceptThreatPermittedByCanon1319p1
    (c : Canon1319OriginalPreceptCase) : Prop :=
  c.externalForumPreceptCompetence = true ∧
    c.penaltyDeterminate = true ∧
    c.penaltyPerpetualExpiatory = false

def OriginalPreceptIssueConditionsByCanon1319p2
    (c : Canon1319OriginalPreceptCase) : Prop :=
  OriginalPreceptThreatPermittedByCanon1319p1 c ∧
    c.matureConsideration = true ∧
    c.proposedLegislation.proposedLawIsParticular = true ∧
    OriginalPenaltyLegislationPermittedByCanon1317 c.proposedLegislation ∧
    PassesOriginalCanon1318Filters c.proposedPenalty ∧
    PreceptReferenceReviewMatchesByCanon1319 c.referenceReview

theorem canon1319p1_1983_competent_determinate_nonperpetual_precept_route
    (c : Canon1319OriginalPreceptCase)
    (competent : c.externalForumPreceptCompetence = true)
    (determinate : c.penaltyDeterminate = true)
    (notPerpetual : c.penaltyPerpetualExpiatory = false) :
    OriginalPreceptThreatPermittedByCanon1319p1 c :=
  ⟨competent, determinate, notPerpetual⟩

theorem canon1319p1_1983_indeterminate_penalty_cannot_be_threatened_here
    (c : Canon1319OriginalPreceptCase)
    (indeterminate : c.penaltyDeterminate = false) :
    ¬ OriginalPreceptThreatPermittedByCanon1319p1 c := by
  intro permitted
  exact Bool.noConfusion (indeterminate.symm.trans permitted.2.1)

theorem canon1319p1_1983_perpetual_expiatory_penalty_is_excluded
    (c : Canon1319OriginalPreceptCase)
    (perpetual : c.penaltyPerpetualExpiatory = true) :
    ¬ OriginalPreceptThreatPermittedByCanon1319p1 c := by
  intro permitted
  exact Bool.noConfusion (perpetual.symm.trans permitted.2.2)

theorem canon1319p2_1983_maturely_considered_precept_retains_related_limits
    (c : Canon1319OriginalPreceptCase)
    (route : OriginalPreceptThreatPermittedByCanon1319p1 c)
    (considered : c.matureConsideration = true)
    (particularAnalog : c.proposedLegislation.proposedLawIsParticular = true)
    (canon1317 : OriginalPenaltyLegislationPermittedByCanon1317 c.proposedLegislation)
    (penalLimits : PassesOriginalCanon1318Filters c.proposedPenalty)
    (sameProposal : PreceptReferenceReviewMatchesByCanon1319 c.referenceReview) :
    OriginalPreceptIssueConditionsByCanon1319p2 c :=
  ⟨route, considered, particularAnalog, canon1317, penalLimits, sameProposal⟩

theorem canon1319p2_1983_unconsidered_precept_fails_required_conditions
    (c : Canon1319OriginalPreceptCase)
    (notConsidered : c.matureConsideration = false) :
    ¬ OriginalPreceptIssueConditionsByCanon1319p2 c := by
  intro conditions
  exact Bool.noConfusion (notConsidered.symm.trans conditions.2.1)

theorem canon1319p2_1983_canon1318_limits_remain_required
    (c : Canon1319OriginalPreceptCase)
    (conditions : OriginalPreceptIssueConditionsByCanon1319p2 c) :
    PassesOriginalCanon1318Filters c.proposedPenalty :=
  conditions.2.2.2.2.1

theorem canon1319p2_1983_canon1317_limits_remain_required
    (c : Canon1319OriginalPreceptCase)
    (conditions : OriginalPreceptIssueConditionsByCanon1319p2 c) :
    OriginalPenaltyLegislationPermittedByCanon1317 c.proposedLegislation :=
  conditions.2.2.2.1

theorem canon1319p2_1983_particular_dismissal_exclusion_applies_to_precept
    (c : Canon1319OriginalPreceptCase)
    (dismissal : c.proposedLegislation.establishesClericalDismissal = true) :
    ¬ OriginalPreceptIssueConditionsByCanon1319p2 c := by
  intro allowed
  exact (canon1317_1983_particular_law_cannot_establish_clerical_dismissal
    c.proposedLegislation allowed.2.2.1 dismissal) allowed.2.2.2.1

theorem canon1319p2_1983_mismatched_reference_proposal_blocks_precept
    (c : Canon1319OriginalPreceptCase)
    (mismatch : ¬ PreceptReferenceReviewMatchesByCanon1319 c.referenceReview) :
    ¬ OriginalPreceptIssueConditionsByCanon1319p2 c :=
  fun conditions => mismatch conditions.2.2.2.2.2

theorem canon1319p2_2021_mismatched_reference_proposal_blocks_precept
    (c : PenalPreceptByCanon1319)
    (mismatch : ¬ PreceptReferenceReviewMatchesByCanon1319 c.referenceReview) :
    ¬ PenalPreceptAllowedByCanon1319p2 c :=
  fun conditions => mismatch conditions.2.2.2.2

/-! C.1312 distinguishes censures, expiatory penalties, preventive penal
remedies, and penances that substitute for or augment punishment. -/
inductive PenalMeasurePurposeByCanon1312p3 where
  | preventOffenses
  | substituteForPenalty
  | increasePenalty
  deriving DecidableEq, Repr

-- The words "praesertim" and "potius" identify emphasized purposes.
-- These constants do not prohibit secondary purposes of a measure.
def PurposeEmphasizedForPenalRemedyByCanon1312p3 : PenalMeasurePurposeByCanon1312p3 :=
  .preventOffenses

def PurposeEmphasizedForPenanceByCanon1312p3 (purpose : PenalMeasurePurposeByCanon1312p3) : Prop :=
  purpose = .substituteForPenalty \/ purpose = .increasePenalty

theorem canon1312p3_prevention_is_emphasized_for_penal_remedies
    : PurposeEmphasizedForPenalRemedyByCanon1312p3 = .preventOffenses := rfl

theorem canon1312p3_emphasized_remedy_purpose_differs_from_emphasized_penance_purposes
    : Not (PurposeEmphasizedForPenanceByCanon1312p3 PurposeEmphasizedForPenalRemedyByCanon1312p3) := by
  simp [PurposeEmphasizedForPenanceByCanon1312p3, PurposeEmphasizedForPenalRemedyByCanon1312p3]

-- The revised paragraph additionally names these two canon references.
def RemedyAndPenanceReferenceByCanon1312p3 (canon : Nat) : Prop :=
  canon = 1339 ∨ canon = 1340

theorem canon1312p3_remedy_and_penance_references :
    RemedyAndPenanceReferenceByCanon1312p3 1339 ∧
      RemedyAndPenanceReferenceByCanon1312p3 1340 := by
  simp [RemedyAndPenanceReferenceByCanon1312p3]

structure OtherExpiatoryPenaltyByCanon1312p2 where
  constitutedByLaw : Bool
  targetIsChristianFaithful : Bool
  deprivesSpiritualOrTemporalGood : Bool
  consistentWithSupernaturalPurpose : Bool

-- The proposal's source-relative conditions precede exercise of the legislative
-- power. Authority, competence and law-in-force are separate considerations.
def OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2
    (c : OtherExpiatoryPenaltyByCanon1312p2) : Prop :=
  c.targetIsChristianFaithful = true ∧ c.deprivesSpiritualOrTemporalGood = true ∧
    c.consistentWithSupernaturalPurpose = true

-- This separate operative-law gate additionally requires actual constitution.
def OtherExpiatoryPenaltyPermittedByCanon1312p2 (c : OtherExpiatoryPenaltyByCanon1312p2) : Prop :=
  c.constitutedByLaw = true ∧
    OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2 c

theorem canon1312p2_other_expiatory_penalty_needs_law_and_supernatural_compatibility
    (c : OtherExpiatoryPenaltyByCanon1312p2)
    (incompatible : c.consistentWithSupernaturalPurpose = false) :
    Not (OtherExpiatoryPenaltyPermittedByCanon1312p2 c) := by
  intro allowed
  exact Bool.noConfusion (incompatible.symm.trans allowed.2.2.2)

theorem canon1312p2_constitution_conditions_do_not_require_prior_enactment
    (c : OtherExpiatoryPenaltyByCanon1312p2)
    (notYetConstituted : c.constitutedByLaw = false)
    (faithful : c.targetIsChristianFaithful = true)
    (deprivation : c.deprivesSpiritualOrTemporalGood = true)
    (purpose : c.consistentWithSupernaturalPurpose = true) :
    OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2 c ∧
      ¬ OtherExpiatoryPenaltyPermittedByCanon1312p2 c := by
  refine ⟨⟨faithful, deprivation, purpose⟩, ?_⟩
  intro operative
  exact Bool.noConfusion (notYetConstituted.symm.trans operative.1)

theorem canon1312p2_1983_law_may_consider_eligible_other_penalty_before_enactment
    (c : OtherExpiatoryPenaltyByCanon1312p2)
    (faithful : c.targetIsChristianFaithful = true)
    (deprivation : c.deprivesSpiritualOrTemporalGood = true)
    (purpose : c.consistentWithSupernaturalPurpose = true) :
    OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2 c :=
  ⟨faithful, deprivation, purpose⟩

theorem canon1312p2_1983_nonfaithful_target_outside_constitution_conditions
    (c : OtherExpiatoryPenaltyByCanon1312p2)
    (notFaithful : c.targetIsChristianFaithful = false) :
    ¬ OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2 c := by
  intro eligible
  exact Bool.noConfusion (notFaithful.symm.trans eligible.1)

/-! C.1337 §2 conditions the penalty of residence in a place or territory on
the consent of that place's Ordinary, except for the specified penitential
or correctional house. -/
inductive ResidencePenaltyLocationByCanon1336 where
  | specifiedPlace (identity : Nat)
  | specifiedTerritory (identity : Nat)
  deriving DecidableEq, Repr

structure ResidencePrescriptionByCanon1337p2 where
  prescribedLocation : Option ResidencePenaltyLocationByCanon1336
  consentGivenByOrdinaryOfConsentLocation : Bool
  consentLocation : Option ResidencePenaltyLocationByCanon1336
  actualDestinationHouse : Option Nat
  designatedHouseIdentity : Option Nat
  designatedHouseAtPrescribedDestination : Bool
  houseDesignatedForPenitentClerics : Bool
  houseDesignatedForClericsToBeCorrected : Bool
  houseDesignationIncludesExtradiocesanClerics : Bool

def LocalOrdinaryConsentByCanon1337p2 (c : ResidencePrescriptionByCanon1337p2) : Prop :=
  c.consentGivenByOrdinaryOfConsentLocation = true ∧ c.consentLocation = c.prescribedLocation

def DesignatedHouseExceptionByCanon1337p2 (c : ResidencePrescriptionByCanon1337p2) : Prop :=
  c.actualDestinationHouse.isSome = true ∧ c.actualDestinationHouse = c.designatedHouseIdentity ∧
    c.designatedHouseAtPrescribedDestination = true ∧
    (c.houseDesignatedForPenitentClerics = true ∨ c.houseDesignatedForClericsToBeCorrected = true) ∧
    c.houseDesignationIncludesExtradiocesanClerics = true

/-- Consent/exception screen for the specified destination; no assertion of
competent imposition or all conditions under §1. -/
def ResidencePrescriptionPermittedByCanon1337p2 (c : ResidencePrescriptionByCanon1337p2) : Prop :=
  c.prescribedLocation.isSome = true ∧
    (LocalOrdinaryConsentByCanon1337p2 c ∨ DesignatedHouseExceptionByCanon1337p2 c)

theorem canon1337p2_no_local_consent_requires_designated_house_exception
    (c : ResidencePrescriptionByCanon1337p2)
    (noConsent : ¬ LocalOrdinaryConsentByCanon1337p2 c)
    (permitted : ResidencePrescriptionPermittedByCanon1337p2 c) :
    DesignatedHouseExceptionByCanon1337p2 c := by
  rcases permitted.2 with consent | exception
  · exact False.elim (noConsent consent)
  · exact exception

theorem canon1337p2_2021_local_consent_or_designated_house_screen
    (c : ResidencePrescriptionByCanon1337p2)
    (location : c.prescribedLocation.isSome = true)
    (route : LocalOrdinaryConsentByCanon1337p2 c ∨ DesignatedHouseExceptionByCanon1337p2 c) :
    ResidencePrescriptionPermittedByCanon1337p2 c := ⟨location, route⟩

theorem canon1337p2_2021_absent_consent_and_exception_blocks_screen
    (c : ResidencePrescriptionByCanon1337p2)
    (noConsent : ¬ LocalOrdinaryConsentByCanon1337p2 c)
    (noHouse : ¬ DesignatedHouseExceptionByCanon1337p2 c) :
    ¬ ResidencePrescriptionPermittedByCanon1337p2 c :=
  fun permitted => noHouse (canon1337p2_no_local_consent_requires_designated_house_exception c noConsent permitted)

theorem canon1337p2_1983_local_consent_or_designated_house_permits_prescription
    (c : ResidencePrescriptionByCanon1337p2)
    (location : c.prescribedLocation.isSome = true)
    (route : LocalOrdinaryConsentByCanon1337p2 c ∨ DesignatedHouseExceptionByCanon1337p2 c) :
    ResidencePrescriptionPermittedByCanon1337p2 c := ⟨location, route⟩

theorem canon1337p2_1983_absent_consent_and_exception_blocks_prescription
    (c : ResidencePrescriptionByCanon1337p2)
    (noConsent : ¬ LocalOrdinaryConsentByCanon1337p2 c)
    (noHouse : ¬ DesignatedHouseExceptionByCanon1337p2 c) :
    ¬ ResidencePrescriptionPermittedByCanon1337p2 c :=
  fun permitted => noHouse (canon1337p2_no_local_consent_requires_designated_house_exception c noConsent permitted)

/-! C.1343's discretionary penalty selection is separate from c.1326 §3's
mandatory consequence; the discretionary authority may temper a penalty or
substitute a penance when the case admits it. -/
/-! Original c.1343 permits tempering or substitution of a penance when the
law or precept gives the judge a choice whether to apply the penalty. The
original text has no revised c.1326 §3 mandatory-penalty cross-reference. -/
inductive OriginalCanon1343Adjustment where
  | temperPenalty | substitutePenance
  deriving DecidableEq

inductive JudicialChoiceInstrumentKindByCanon1343 where
  | law | precept | otherOrUnreviewed
  deriving DecidableEq, Repr

structure JudicialPenaltyChoiceGrantByCanon1343 where
  penaltyIdentity : Nat
  choiceGrantInstrumentKind : JudicialChoiceInstrumentKindByCanon1343
  choiceGrantedForPenaltyIdentity : Option Nat
  lawOrPreceptGrantsChoiceWhetherToApplyPenalty : Prop
  competentJudgeForThisPenalty : Prop

def JudicialPenaltyChoicePowerByCanon1343 (c : JudicialPenaltyChoiceGrantByCanon1343) : Prop :=
  (c.choiceGrantInstrumentKind = .law ∨ c.choiceGrantInstrumentKind = .precept) ∧
    c.choiceGrantedForPenaltyIdentity = some c.penaltyIdentity ∧
    c.lawOrPreceptGrantsChoiceWhetherToApplyPenalty ∧ c.competentJudgeForThisPenalty

structure OriginalCanon1343ChoiceCase where
  grant : JudicialPenaltyChoiceGrantByCanon1343
  conscienceSupportsAdjustment : OriginalCanon1343Adjustment → Prop
  prudenceSupportsAdjustment : OriginalCanon1343Adjustment → Prop
  actualAdjustmentChosen : Option OriginalCanon1343Adjustment

def OriginalJudicialAdjustmentPowerByCanon1343 (c : OriginalCanon1343ChoiceCase) : Prop :=
  JudicialPenaltyChoicePowerByCanon1343 c.grant

/-- Source-relative reviewed discretionary choice for the particular adjustment.
Actual exercise and other applicable restrictions remain separate. -/
def OriginalAdjustmentPermittedByCanon1343
    (c : OriginalCanon1343ChoiceCase)
    (adjustment : OriginalCanon1343Adjustment) : Prop :=
  OriginalJudicialAdjustmentPowerByCanon1343 c ∧
    c.conscienceSupportsAdjustment adjustment ∧ c.prudenceSupportsAdjustment adjustment

theorem canon1343_1983_choice_permits_tempering_or_penance
    (c : OriginalCanon1343ChoiceCase)
    (choice : OriginalJudicialAdjustmentPowerByCanon1343 c)
    (adjustment : OriginalCanon1343Adjustment)
    (conscience : c.conscienceSupportsAdjustment adjustment)
    (prudent : c.prudenceSupportsAdjustment adjustment) :
    OriginalAdjustmentPermittedByCanon1343 c adjustment :=
  ⟨choice, conscience, prudent⟩

theorem canon1343_1983_no_choice_blocks_both_adjustments
    (c : OriginalCanon1343ChoiceCase)
    (noChoice : ¬ OriginalJudicialAdjustmentPowerByCanon1343 c)
    (adjustment : OriginalCanon1343Adjustment) :
    ¬ OriginalAdjustmentPermittedByCanon1343 c adjustment :=
  fun permitted => noChoice permitted.1

theorem canon1343_1983_unreviewed_conscience_or_prudence_no_adjustment_screen
    (c : OriginalCanon1343ChoiceCase)
    (adjustment : OriginalCanon1343Adjustment)
    (missing : ¬ c.conscienceSupportsAdjustment adjustment ∨ ¬ c.prudenceSupportsAdjustment adjustment) :
    ¬ OriginalAdjustmentPermittedByCanon1343 c adjustment :=
  fun permitted => missing.elim (fun h => h permitted.2.1) (fun h => h permitted.2.2)

inductive RevisedJudicialDispositionByCanon1343 where
  | applyPenalty | notApplyPenalty | temperPenalty | substitutePenance
  deriving DecidableEq, Repr

structure JudicialChoiceByCanon1343 where
  grant : JudicialPenaltyChoiceGrantByCanon1343
  offenseIdentity : Nat
  aggravationReviewedOffenseIdentity : Nat
  aggravationReviewedPenaltyIdentity : Nat
  aggravationReviewCompleteForThisCase : Prop
  aggravationReview : AggravatedPenaltyByCanon1326
  decisionAccordingToConscience : RevisedJudicialDispositionByCanon1343 → Prop
  decisionAccordingToPrudence : RevisedJudicialDispositionByCanon1343 → Prop
  decisionAccordsWithJusticeRestorationRequirements : RevisedJudicialDispositionByCanon1343 → Prop
  decisionAccordsWithOffenderReformRequirements : RevisedJudicialDispositionByCanon1343 → Prop
  decisionAccordsWithScandalRepairRequirements : RevisedJudicialDispositionByCanon1343 → Prop
  caseAdmitsAdjustment : OriginalCanon1343Adjustment → Prop
  actualDispositionChosen : Option RevisedJudicialDispositionByCanon1343
  decisionObservesMandatoryPenaltyUnderCanon1326 : Prop

def Canon1326ReviewMatchesJudicialChoiceByCanon1343 (c : JudicialChoiceByCanon1343) : Prop :=
  c.aggravationReviewedOffenseIdentity = c.offenseIdentity ∧
    c.aggravationReviewedPenaltyIdentity = c.grant.penaltyIdentity ∧
    c.aggravationReviewCompleteForThisCase ∧ c.aggravationReview.facts.delictEstablished ∧
    c.aggravationReview.facts.prescribedPenaltyEstablished ∧
    c.aggravationReview.prescribedPenaltyFacultative = true

def JudicialDecisionRequiredByCanon1343 (c : JudicialChoiceByCanon1343) : Prop :=
  JudicialPenaltyChoicePowerByCanon1343 c.grant

def RevisedOptionalDecisionScreenByCanon1343 (c : JudicialChoiceByCanon1343) : Prop :=
  JudicialDecisionRequiredByCanon1343 c ∧ Canon1326ReviewMatchesJudicialChoiceByCanon1343 c ∧
    ¬ FacultativePenaltyBecomesMandatoryByCanon1326p3 c.aggravationReview

def RevisedDecisionCriteriaByCanon1343
    (c : JudicialChoiceByCanon1343) (decision : RevisedJudicialDispositionByCanon1343) : Prop :=
  c.decisionAccordingToConscience decision ∧ c.decisionAccordingToPrudence decision ∧
    c.decisionAccordsWithJusticeRestorationRequirements decision ∧
    c.decisionAccordsWithOffenderReformRequirements decision ∧
    c.decisionAccordsWithScandalRepairRequirements decision

def dispositionForJudicialAdjustmentByCanon1343
    (adjustment : OriginalCanon1343Adjustment) : RevisedJudicialDispositionByCanon1343 :=
  match adjustment with
  | .temperPenalty => .temperPenalty
  | .substitutePenance => .substitutePenance

def RevisedJudicialAdjustmentScreenByCanon1343
    (c : JudicialChoiceByCanon1343) (adjustment : OriginalCanon1343Adjustment) : Prop :=
  RevisedOptionalDecisionScreenByCanon1343 c ∧ c.caseAdmitsAdjustment adjustment ∧
    RevisedDecisionCriteriaByCanon1343 c (dispositionForJudicialAdjustmentByCanon1343 adjustment)

def RevisedDecisionResponseByCanon1343 (c : JudicialChoiceByCanon1343) : Prop :=
  ∃ decision, c.actualDispositionChosen = some decision ∧
    JudicialDecisionRequiredByCanon1343 c ∧ RevisedDecisionCriteriaByCanon1343 c decision ∧
    (match decision with
      | .applyPenalty => Canon1326ReviewMatchesJudicialChoiceByCanon1343 c ∧
          (FacultativePenaltyBecomesMandatoryByCanon1326p3 c.aggravationReview →
            c.decisionObservesMandatoryPenaltyUnderCanon1326)
      | .notApplyPenalty => RevisedOptionalDecisionScreenByCanon1343 c
      | .temperPenalty => RevisedJudicialAdjustmentScreenByCanon1343 c .temperPenalty
      | .substitutePenance => RevisedJudicialAdjustmentScreenByCanon1343 c .substitutePenance)

def JudicialDecisionDutyUnfulfilledByCanon1343 (c : JudicialChoiceByCanon1343) : Prop :=
  JudicialDecisionRequiredByCanon1343 c ∧ ¬ RevisedDecisionResponseByCanon1343 c

theorem canon1343_2021_optional_penalty_grant_creates_decision_duty
    (c : JudicialChoiceByCanon1343)
    (grant : JudicialPenaltyChoicePowerByCanon1343 c.grant) :
    JudicialDecisionRequiredByCanon1343 c := grant

theorem canon1343_2021_reviewed_optional_and_case_suitable_adjustment
    (c : JudicialChoiceByCanon1343) (adjustment : OriginalCanon1343Adjustment)
    (optional : RevisedOptionalDecisionScreenByCanon1343 c)
    (suitable : c.caseAdmitsAdjustment adjustment)
    (criteria : RevisedDecisionCriteriaByCanon1343 c (dispositionForJudicialAdjustmentByCanon1343 adjustment)) :
    RevisedJudicialAdjustmentScreenByCanon1343 c adjustment :=
  ⟨optional, suitable, criteria⟩

theorem canon1343_mandatory_1326p3_penalty_blocks_discretionary_tempering
    (c : JudicialChoiceByCanon1343) (adjustment : OriginalCanon1343Adjustment)
    (mandatory : FacultativePenaltyBecomesMandatoryByCanon1326p3 c.aggravationReview) :
    ¬ RevisedJudicialAdjustmentScreenByCanon1343 c adjustment :=
  fun screen => screen.1.2.2 mandatory

theorem canon1343_no_authorized_choice_no_tempering_route
    (c : JudicialChoiceByCanon1343) (adjustment : OriginalCanon1343Adjustment)
    (noChoice : ¬ JudicialPenaltyChoicePowerByCanon1343 c.grant) :
    ¬ RevisedJudicialAdjustmentScreenByCanon1343 c adjustment :=
  fun screen => noChoice screen.1.1

theorem canon1343_2021_unfulfilled_decision_duty_without_conforming_response
    (c : JudicialChoiceByCanon1343)
    (required : JudicialDecisionRequiredByCanon1343 c)
    (noResponse : ¬ RevisedDecisionResponseByCanon1343 c) :
    JudicialDecisionDutyUnfulfilledByCanon1343 c := ⟨required, noResponse⟩

/-! C.1348 permits the Ordinary to continue pastoral care or use penal
remedies after acquittal or when no penalty is imposed; neither result itself
establishes offense or guilt. -/
inductive PenalDispositionByCanon1348 where
  | acquittedOfAccusation
  | concludedWithoutImposingPenalty
  | concludedWithPenalty
  | pending
  deriving DecidableEq, Repr

inductive PastoralMeasureByCanon1348 where
  | warning
  | otherPastoralMeans
  | penalRemedy
  deriving DecidableEq, Repr

structure PostDispositionPastoralCareByCanon1348 where
  accused : PhysicalPersonId
  dispositionAccused : PhysicalPersonId
  respondingOrdinary : PhysicalPersonId
  competentOrdinaryForAccused : PhysicalPersonId → PhysicalPersonId → Prop
  disposition : PenalDispositionByCanon1348
  measure : PastoralMeasureByCanon1348
  appropriateToIndividualWelfareAndPublicGood : PastoralMeasureByCanon1348 → Prop
  circumstancesWarrantPenalRemedy : Prop
  offenseEstablished : Prop

def PastoralResponseAvailableByCanon1348 (c : PostDispositionPastoralCareByCanon1348) : Prop :=
  c.dispositionAccused = c.accused ∧ c.competentOrdinaryForAccused c.respondingOrdinary c.accused ∧
  (c.disposition = .acquittedOfAccusation ∨ c.disposition = .concludedWithoutImposingPenalty) ∧
  c.appropriateToIndividualWelfareAndPublicGood c.measure ∧
  (c.measure ≠ .penalRemedy ∨ c.circumstancesWarrantPenalRemedy)

theorem canon1348_qualified_ordinary_may_use_appropriate_post_disposition_measure
    (c : PostDispositionPastoralCareByCanon1348)
    (sameAccused : c.dispositionAccused = c.accused)
    (ordinary : c.competentOrdinaryForAccused c.respondingOrdinary c.accused)
    (disposition : c.disposition = .acquittedOfAccusation ∨
      c.disposition = .concludedWithoutImposingPenalty)
    (appropriate : c.appropriateToIndividualWelfareAndPublicGood c.measure)
    (measureScope : c.measure ≠ .penalRemedy ∨ c.circumstancesWarrantPenalRemedy) :
    PastoralResponseAvailableByCanon1348 c :=
  ⟨sameAccused, ordinary, disposition, appropriate, measureScope⟩

theorem canon1348_penal_remedy_requires_warranting_circumstances
    (c : PostDispositionPastoralCareByCanon1348)
    (h : PastoralResponseAvailableByCanon1348 c) (remedy : c.measure = .penalRemedy) :
    c.circumstancesWarrantPenalRemedy := by
  rcases h.2.2.2.2 with nonRemedy | warranted
  · exact False.elim (nonRemedy remedy)
  · exact warranted

/-- An appropriate post-acquittal response does not require an established
  offence; the permission is neither a finding of guilt nor actual intervention. -/
theorem canon1348_acquittal_does_not_itself_establish_guilt :
    ∃ c : PostDispositionPastoralCareByCanon1348,
      c.disposition = .acquittedOfAccusation ∧
      PastoralResponseAvailableByCanon1348 c ∧ ¬ c.offenseEstablished := by
  let c : PostDispositionPastoralCareByCanon1348 :=
    ⟨⟨"accused"⟩, ⟨"accused"⟩, ⟨"ordinary"⟩, fun _ _ => True,
      .acquittedOfAccusation, .warning, fun _ => True, False, False⟩
  exact ⟨c, rfl, ⟨rfl, True.intro, Or.inl rfl, True.intro, Or.inl (by decide)⟩, id⟩

/-! C.1358 ties remission of a censure to departure from contumacy as
specified by c.1347 §2, while preserving the c.1361 §4 reparation condition. -/
structure CensureRemissionScopeByCanon1358 where
  offender : PhysicalPersonId
  delict : EventId
  censure : EventId
  prospectiveRemitter : SubjectId
  proposedRemission : EventId
  actualAttachedCensureForDelict : PhysicalPersonId → EventId → EventId → Prop
  qualifiedRemitter : SubjectId → PhysicalPersonId → EventId → EventId → Prop
  contumacy : CensureContumacyCaseByCanon1347

def SameCensureContumacyDepartedByCanon1358p1 (c : CensureRemissionScopeByCanon1358) : Prop :=
  c.actualAttachedCensureForDelict c.offender c.delict c.censure ∧
  c.contumacy.offender = c.offender ∧ c.contumacy.delict = c.delict ∧
  ContumacyDepartedByCanon1347p2 c.contumacy

def QualifiedCensureRemitterByCanon1358 (c : CensureRemissionScopeByCanon1358) : Prop :=
  c.qualifiedRemitter c.prospectiveRemitter c.offender c.censure c.proposedRemission

inductive AccompanyingMeasureByCanon1358p2 where
  | pastoral (measure : PastoralMeasureByCanon1348)
  | penance
  deriving DecidableEq, Repr

/-- This provision concerns the identified person remitting the censure.
The pastoral alternatives refer to c.1348's measures and their own
appropriateness conditions without requiring a prior acquittal or waiver of
penalty. Penance is a separately stated alternative. -/
structure CensureRemissionAccompanimentByCanon1358p2 where
  base : CensureRemissionScopeByCanon1358
  measure : AccompanyingMeasureByCanon1358p2
  proposedMeasure : ActId
  actualCensureRemission : SubjectId → PhysicalPersonId → EventId → EventId → Prop
  appropriatePastoralMeasureForWelfareAndPublicGood : PhysicalPersonId → EventId →
    ActId → PastoralMeasureByCanon1348 → Prop
  circumstancesWarrantPenalRemedy : PhysicalPersonId → EventId → ActId → Prop
  qualifiedPenance : PhysicalPersonId → EventId → ActId → Prop

def ActualCensureRemitterByCanon1358p2 (c : CensureRemissionAccompanimentByCanon1358p2) : Prop :=
  QualifiedCensureRemitterByCanon1358 c.base ∧
  c.actualCensureRemission c.base.prospectiveRemitter c.base.offender c.base.censure c.base.proposedRemission

def AccompanyingMeasureConditionByCanon1358p2 (c : CensureRemissionAccompanimentByCanon1358p2) : Prop :=
  match c.measure with
  | .pastoral measure =>
    c.appropriatePastoralMeasureForWelfareAndPublicGood c.base.offender c.base.proposedRemission c.proposedMeasure measure ∧
    (measure ≠ .penalRemedy ∨ c.circumstancesWarrantPenalRemedy c.base.offender c.base.proposedRemission c.proposedMeasure)
  | .penance => c.qualifiedPenance c.base.offender c.base.proposedRemission c.proposedMeasure

def AccompanyingMeasurePermittedByCanon1358p2 (c : CensureRemissionAccompanimentByCanon1358p2) : Prop :=
  ActualCensureRemitterByCanon1358p2 c ∧ AccompanyingMeasureConditionByCanon1358p2 c

structure CensureRemissionReparationByCanon1358 where
  ordinary : SubjectId
  reviewedNoHarmCaused : PhysicalPersonId → EventId → Prop
  ordinaryQualifiedToJudgeRepair : SubjectId → PhysicalPersonId → EventId → EventId → Prop
  harmRepairedInPrudentJudgment : SubjectId → PhysicalPersonId → EventId → EventId → Prop

def ReparationConditionForCensureRemissionByCanon1361p4 (c : CensureRemissionScopeByCanon1358)
    (review : CensureRemissionReparationByCanon1358) : Prop :=
  ReparationConditionForIdentifiedRemissionByCanon1361p4 c.offender c.delict c.proposedRemission
    ⟨review.ordinary, review.reviewedNoHarmCaused, review.ordinaryQualifiedToJudgeRepair,
      review.harmRepairedInPrudentJudgment⟩

structure CensureRemissionCaseByCanon1358 where
  base : CensureRemissionScopeByCanon1358
  reparation : CensureRemissionReparationByCanon1358
  actualRemissionDenied : SubjectId → PhysicalPersonId → EventId → EventId → Prop

def CensureRemissionMayBeGrantedByCanon1358p1 (c : CensureRemissionCaseByCanon1358) : Prop :=
  SameCensureContumacyDepartedByCanon1358p1 c.base ∧
  ReparationConditionForCensureRemissionByCanon1361p4 c.base c.reparation

/-- Separate conditional reading of the Dicastery Penal Sanctions User
Guide, §§76 and 80 (printed pp. 94–95, 98). The guide treats c.1361 §4 as an
external-forum condition and describes possible remission before completion
of reparation. This is recorded as an interpretive witness, independently of
the preceding source-text condition and without a legal applicability claim. -/
structure GuideReparationReviewByCanon1358 where
  externalForumForRemission : EventId → Prop
  repairNotCompleted : PhysicalPersonId → EventId → Prop
  ordinaryAssessesGoodDispositions : SubjectId → PhysicalPersonId → EventId → Prop
  ordinaryReasonablyTrustsRepairCommitment : SubjectId → PhysicalPersonId → EventId → Prop
  ordinaryAssessesNoScandalOrOtherHarmFromRemission : SubjectId → PhysicalPersonId → EventId → Prop

def PossibleEarlyRemissionUnderGuideByCanon1358
    (c : CensureRemissionCaseByCanon1358) (review : GuideReparationReviewByCanon1358) : Prop :=
  SameCensureContumacyDepartedByCanon1358p1 c.base ∧
  QualifiedCensureRemitterByCanon1358 c.base ∧
  review.externalForumForRemission c.base.proposedRemission ∧
  c.reparation.ordinaryQualifiedToJudgeRepair c.reparation.ordinary c.base.offender c.base.delict c.base.proposedRemission ∧
  review.repairNotCompleted c.base.offender c.base.delict ∧
  review.ordinaryAssessesGoodDispositions c.reparation.ordinary c.base.offender c.base.proposedRemission ∧
  review.ordinaryReasonablyTrustsRepairCommitment c.reparation.ordinary c.base.offender c.base.proposedRemission ∧
  review.ordinaryAssessesNoScandalOrOtherHarmFromRemission c.reparation.ordinary c.base.offender c.base.proposedRemission

inductive CensureRemissionNotDeniedByCanon1358p1 (c : CensureRemissionCaseByCanon1358) : Prop where
  | afterDeparture : CensureRemissionMayBeGrantedByCanon1358p1 c →
      QualifiedCensureRemitterByCanon1358 c.base → CensureRemissionNotDeniedByCanon1358p1 c

def NonDenialDutyCompliedWithByCanon1358p1 (c : CensureRemissionCaseByCanon1358) : Prop :=
  CensureRemissionNotDeniedByCanon1358p1 c →
  ¬ c.actualRemissionDenied c.base.prospectiveRemitter c.base.offender c.base.censure c.base.proposedRemission

theorem canon1358p1_remission_cannot_be_denied_after_contumacy_and_reparation
    (c : CensureRemissionCaseByCanon1358)
    (eligible : CensureRemissionMayBeGrantedByCanon1358p1 c)
    (qualified : QualifiedCensureRemitterByCanon1358 c.base) :
    CensureRemissionNotDeniedByCanon1358p1 c := .afterDeparture eligible qualified

theorem canon1358p1_denial_after_contumacy_and_reparation_fails
    (c : CensureRemissionCaseByCanon1358)
    (duty : CensureRemissionNotDeniedByCanon1358p1 c)
    (denied : c.actualRemissionDenied c.base.prospectiveRemitter c.base.offender c.base.censure c.base.proposedRemission) :
    ¬ NonDenialDutyCompliedWithByCanon1358p1 c :=
  fun rule => rule duty denied

def PastoralRemedyMayAccompanyRemissionByCanon1358p2 (c : CensureRemissionAccompanimentByCanon1358p2) : Prop :=
  AccompanyingMeasurePermittedByCanon1358p2 c

theorem canon1358p1_censure_not_remitted_while_contumacy_remains
    (c : CensureRemissionCaseByCanon1358)
    (contumacyRemains : ¬ SameCensureContumacyDepartedByCanon1358p1 c.base) :
    ¬ CensureRemissionMayBeGrantedByCanon1358p1 c :=
  fun remission => contumacyRemains remission.1

theorem canon1358p1_reparation_condition_still_applies_after_contumacy_ends
    (c : CensureRemissionCaseByCanon1358)
    (noReviewedAbsence : ¬ c.reparation.reviewedNoHarmCaused c.base.offender c.base.delict)
    (noPrudentRepairJudgment : ¬ c.reparation.harmRepairedInPrudentJudgment c.reparation.ordinary
      c.base.offender c.base.delict c.base.proposedRemission) :
    ¬ CensureRemissionMayBeGrantedByCanon1358p1 c := by
  intro remission
  rcases remission.2 with noDamage | repaired
  · exact noReviewedAbsence noDamage
  · exact noPrudentRepairJudgment repaired.2

theorem canon1358p2_useful_pastoral_remedy_or_penance_may_accompany_remission
    (c : CensureRemissionAccompanimentByCanon1358p2)
    (remits : ActualCensureRemitterByCanon1358p2 c)
    (measure : AccompanyingMeasureConditionByCanon1358p2 c) :
    PastoralRemedyMayAccompanyRemissionByCanon1358p2 c := ⟨remits, measure⟩

theorem canon1355p1i2_local_ordinary_requires_place_and_consultation
    (c : RemissionCaseByCanon1355) (scope : RevisedLawPenaltyScopeByCanon1355p1 c.base)
    (localRoute : LocalOrdinaryWithConsultationByCanon1355p1i2 c.base c.participation c.localConsultation) :
    CanRemitByCanon1355 c .ordinaryOfPlaceAfterConsultation := ⟨scope, localRoute⟩

theorem canon1355p2i1_ordinary_can_remit_undeclared_automatic_penalty_of_subject
    (c : RemissionCaseByCanon1355) (scope : UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c.base)
    (subordinate : OrdinaryOfSubjectByCanon1355p2 c.base c.undeclaredRelations) :
    CanRemitByCanon1355 c .ordinaryOfSubordinate := ⟨scope, subordinate⟩

theorem canon1355p2i2_local_ordinary_requires_territorial_presence_or_offense
    (c : RemissionCaseByCanon1355) (scope : UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c.base)
    (territorialConnection : OrdinaryOfTerritoryOrOffenseByCanon1355p2 c.base c.undeclaredRelations) :
    CanRemitByCanon1355 c .ordinaryOfTerritoryOrOffensePlace := ⟨scope, territorialConnection⟩

/-! C.1356 keeps remission powers for penalties established by a non-Apostolic
See precept distinct from the law-based powers in c.1355, and requires prior
consultation unless extraordinary circumstances make it impossible. -/
inductive PreceptRemissionRoleByCanon1356 where
  | authorOfPrecept
  | ordinaryWhoPromotedCaseOrImposedPenalty
  | ordinaryOfPlaceWhereOffenderIsPresent
  deriving DecidableEq, Repr

inductive PreceptIssuerReviewByCanon1356 where
  | issuedByApostolicSee | issuedByOtherAuthority | unreviewed
  deriving DecidableEq, Repr

structure PreceptPenaltyScopeByCanon1356 where
  offender : PhysicalPersonId
  penalty : EventId
  precept : ActId
  preceptAuthor : SubjectId
  prospectiveRemitter : SubjectId
  mode : PenaltyMode
  preceptConstitutesPenalty : ActId → EventId → Prop
  actualAuthorOfPrecept : SubjectId → ActId → Prop
  preceptIssuerReview : SubjectId → ActId → PreceptIssuerReviewByCanon1356
  currentPenaltyStageForOffender : PhysicalPersonId → EventId → LawPenaltyAttachmentStageByCanon1355

def PreceptPenaltyAttachedForRemissionByCanon1356 (c : PreceptPenaltyScopeByCanon1356) : Prop :=
  c.currentPenaltyStageForOffender c.offender c.penalty = .imposed ∨
  c.currentPenaltyStageForOffender c.offender c.penalty = .declared ∨
  (c.mode = .lataeSententiae ∧ c.currentPenaltyStageForOffender c.offender c.penalty = .incurredUndeclared)

def ParentPreceptPenaltyScopeByCanon1356p1 (c : PreceptPenaltyScopeByCanon1356) : Prop :=
  c.preceptConstitutesPenalty c.precept c.penalty ∧ c.actualAuthorOfPrecept c.preceptAuthor c.precept ∧
  c.preceptIssuerReview c.preceptAuthor c.precept = .issuedByOtherAuthority ∧
  PreceptPenaltyAttachedForRemissionByCanon1356 c

structure LocalOrdinaryPresenceByCanon1356 where
  territory : TerritoryId
  offenderActuallyPresent : PhysicalPersonId → TerritoryId → Prop
  qualifiedOrdinaryOfPlace : SubjectId → TerritoryId → Prop

def ActualLocalOrdinaryByCanon1356 (c : PreceptPenaltyScopeByCanon1356)
    (facts : LocalOrdinaryPresenceByCanon1356) : Prop :=
  facts.offenderActuallyPresent c.offender facts.territory ∧
  facts.qualifiedOrdinaryOfPlace c.prospectiveRemitter facts.territory

def OrdinaryParticipatedForPreceptPenaltyByCanon1356 (c : PreceptPenaltyScopeByCanon1356)
    (facts : RemissionOrdinaryParticipationReviewByCanon1355p1i1) : Prop :=
  PromotingOrdinaryForIdentifiedPenalty c.offender c.penalty c.prospectiveRemitter facts ∨
  DecreeingOrdinaryForIdentifiedPenalty c.offender c.penalty c.prospectiveRemitter facts

structure PreceptRemissionConsultationByCanon1356 where
  proposedRemission : EventId
  priorConsultationOf : SubjectId → SubjectId → PhysicalPersonId → EventId → ActId → EventId → Prop
  extraordinaryCircumstancesFor : SubjectId → SubjectId → EventId → EventId → Prop
  consultationImpossibleBecauseOfCircumstances : SubjectId → SubjectId → EventId → EventId → Prop

def PriorConsultationForPreceptRemissionByCanon1356 (c : PreceptPenaltyScopeByCanon1356)
    (review : PreceptRemissionConsultationByCanon1356) (consulted : SubjectId) : Prop :=
  review.priorConsultationOf c.prospectiveRemitter consulted c.offender c.penalty c.precept review.proposedRemission

def ExtraordinaryConsultationImpossibilityByCanon1356 (c : PreceptPenaltyScopeByCanon1356)
    (review : PreceptRemissionConsultationByCanon1356) (consulted : SubjectId) : Prop :=
  review.extraordinaryCircumstancesFor c.prospectiveRemitter consulted c.penalty review.proposedRemission ∧
  review.consultationImpossibleBecauseOfCircumstances c.prospectiveRemitter consulted c.penalty review.proposedRemission

structure PreceptPenaltyRemissionByCanon1356 where
  base : PreceptPenaltyScopeByCanon1356
  localOrdinary : LocalOrdinaryPresenceByCanon1356
  participation : RemissionOrdinaryParticipationReviewByCanon1355p1i1
  consultation : PreceptRemissionConsultationByCanon1356
  actualPenaltyImposerOrDeclarant : SubjectId → PhysicalPersonId → EventId → Prop

def CanRemitPreceptPenaltyByCanon1356p1 (c : PreceptPenaltyRemissionByCanon1356) : Prop :=
  ParentPreceptPenaltyScopeByCanon1356p1 c.base

def ConsultationEligibleByCanon1356p2 (c : PreceptPenaltyRemissionByCanon1356) (person : SubjectId) : Prop :=
  (person = c.base.preceptAuthor ∧ c.base.actualAuthorOfPrecept person c.base.precept) ∨
  c.actualPenaltyImposerOrDeclarant person c.base.offender c.base.penalty

def ConsultationSatisfiedByCanon1356p2 (c : PreceptPenaltyRemissionByCanon1356) : Prop :=
  c.base.actualAuthorOfPrecept c.base.preceptAuthor c.base.precept ∧
  ((∃ person, ConsultationEligibleByCanon1356p2 c person ∧
      PriorConsultationForPreceptRemissionByCanon1356 c.base c.consultation person) ∨
    (∀ person, ConsultationEligibleByCanon1356p2 c person →
      ExtraordinaryConsultationImpossibilityByCanon1356 c.base c.consultation person))

theorem canon1356p1_apostolic_see_precept_is_outside_these_remission_powers
    (c : PreceptPenaltyRemissionByCanon1356)
    (issuedBySee : c.base.preceptIssuerReview c.base.preceptAuthor c.base.precept = .issuedByApostolicSee) :
    Not (CanRemitPreceptPenaltyByCanon1356p1 c) := by
  intro canRemit
  have wrong := issuedBySee.symm.trans canRemit.2.2.1
  contradiction

theorem canon1356p1_actual_nonapostolic_precept_penalty_establishes_parent_scope
    (c : PreceptPenaltyRemissionByCanon1356)
    (constituted : c.base.preceptConstitutesPenalty c.base.precept c.base.penalty)
    (author : c.base.actualAuthorOfPrecept c.base.preceptAuthor c.base.precept)
    (issuedByOther : c.base.preceptIssuerReview c.base.preceptAuthor c.base.precept = .issuedByOtherAuthority)
    (attached : PreceptPenaltyAttachedForRemissionByCanon1356 c.base) :
    CanRemitPreceptPenaltyByCanon1356p1 c := ⟨constituted, author, issuedByOther, attached⟩

theorem canon1356p2_consultation_or_extraordinary_impossibility_is_required
    (c : PreceptPenaltyRemissionByCanon1356)
    (noConsultation : ¬ ∃ person, ConsultationEligibleByCanon1356p2 c person ∧
      PriorConsultationForPreceptRemissionByCanon1356 c.base c.consultation person)
    (satisfied : ConsultationSatisfiedByCanon1356p2 c) :
    ∀ person, ConsultationEligibleByCanon1356p2 c person →
      ExtraordinaryConsultationImpossibilityByCanon1356 c.base c.consultation person :=
  satisfied.2.resolve_left noConsultation

theorem canon1356p2_actual_eligible_person_consulted_before_remission
    (c : PreceptPenaltyRemissionByCanon1356) (person : SubjectId)
    (author : c.base.actualAuthorOfPrecept c.base.preceptAuthor c.base.precept)
    (eligible : ConsultationEligibleByCanon1356p2 c person)
    (prior : PriorConsultationForPreceptRemissionByCanon1356 c.base c.consultation person) :
    ConsultationSatisfiedByCanon1356p2 c :=
  ⟨author, Or.inl ⟨person, eligible, prior⟩⟩

def MayRemitPreceptPenaltyByCanon1356p1p2 (c : PreceptPenaltyRemissionByCanon1356) : Prop :=
  CanRemitPreceptPenaltyByCanon1356p1 c /\ ConsultationSatisfiedByCanon1356p2 c

def RevisedPreceptAuthorityRoleByCanon1356 (c : PreceptPenaltyRemissionByCanon1356)
    (role : PreceptRemissionRoleByCanon1356) : Prop :=
  match role with
  | .authorOfPrecept => c.base.prospectiveRemitter = c.base.preceptAuthor
  | .ordinaryWhoPromotedCaseOrImposedPenalty => OrdinaryParticipatedForPreceptPenaltyByCanon1356 c.base c.participation
  | .ordinaryOfPlaceWhereOffenderIsPresent => ActualLocalOrdinaryByCanon1356 c.base c.localOrdinary

def RevisedPreceptCompetenceByCanon1356p1 (c : PreceptPenaltyRemissionByCanon1356)
    (role : PreceptRemissionRoleByCanon1356) : Prop :=
  RevisedPreceptAuthorityRoleByCanon1356 c role ∧
  CanRemitPreceptPenaltyByCanon1356p1 c

/-- Competence together with compliance with the separate prior-consultation
requirement. No conclusion about actual remission or its validity. -/
def MayRemitByCanon1356Role (c : PreceptPenaltyRemissionByCanon1356)
    (role : PreceptRemissionRoleByCanon1356) : Prop :=
  RevisedPreceptAuthorityRoleByCanon1356 c role ∧
  MayRemitPreceptPenaltyByCanon1356p1p2 c

theorem canon1356p1i1_precept_author_may_remit_after_required_consultation
    (c : PreceptPenaltyRemissionByCanon1356)
    (author : c.base.prospectiveRemitter = c.base.preceptAuthor)
    (scope : CanRemitPreceptPenaltyByCanon1356p1 c)
    (consultation : ConsultationSatisfiedByCanon1356p2 c) :
    MayRemitByCanon1356Role c .authorOfPrecept :=
  And.intro author (And.intro scope consultation)

theorem canon1356p1i2_promoting_ordinary_may_remit_after_required_consultation
    (c : PreceptPenaltyRemissionByCanon1356)
    (participated : OrdinaryParticipatedForPreceptPenaltyByCanon1356 c.base c.participation)
    (scope : CanRemitPreceptPenaltyByCanon1356p1 c)
    (consultation : ConsultationSatisfiedByCanon1356p2 c) :
    MayRemitByCanon1356Role c .ordinaryWhoPromotedCaseOrImposedPenalty :=
  And.intro participated (And.intro scope consultation)

theorem canon1356p1i3_local_ordinary_may_remit_after_required_consultation
    (c : PreceptPenaltyRemissionByCanon1356)
    (present : ActualLocalOrdinaryByCanon1356 c.base c.localOrdinary)
    (scope : CanRemitPreceptPenaltyByCanon1356p1 c)
    (consultation : ConsultationSatisfiedByCanon1356p2 c) :
    MayRemitByCanon1356Role c .ordinaryOfPlaceWhereOffenderIsPresent :=
  And.intro present (And.intro scope consultation)

theorem canon1356p2_extraordinary_impossibility_satisfies_consultation_gate
    (c : PreceptPenaltyRemissionByCanon1356)
    (author : c.base.actualAuthorOfPrecept c.base.preceptAuthor c.base.precept)
    (impossible : ∀ person, ConsultationEligibleByCanon1356p2 c person →
      ExtraordinaryConsultationImpossibilityByCanon1356 c.base c.consultation person) :
    ConsultationSatisfiedByCanon1356p2 c := ⟨author, Or.inr impossible⟩

/-! C.1359 distinguishes remission of enumerated penalties from general
remission and excludes penalties maliciously withheld from the petition. -/
inductive RemissionScopeReviewByCanon1359 where
  | particular | general | unreviewed
  deriving DecidableEq, Repr

inductive PenaltyConcealmentReviewByCanon1359 where
  | concealedInBadFaith | notConcealedInBadFaith | unreviewed
  deriving DecidableEq, Repr

structure MultiplePenaltyRemissionByCanon1359 where
  offender : PhysicalPersonId
  remitter : SubjectId
  remission : EventId
  petition : Option EventId
  penaltyHeldBeforeRemission : PhysicalPersonId → EventId → EventId → Prop
  actualRemissionGrant : SubjectId → PhysicalPersonId → EventId → Prop
  otherLegalRequirementsForGrantSatisfied : SubjectId → PhysicalPersonId → EventId → Prop
  remissionScopeReview : EventId → RemissionScopeReviewByCanon1359
  penaltyExpresslyNamedInRemission : EventId → EventId → Prop
  reviewedPetitionRelationship : PhysicalPersonId → Option EventId → EventId → Prop
  concealmentReview : PhysicalPersonId → Option EventId → EventId → PenaltyConcealmentReviewByCanon1359

def SeveralPenaltiesHeldByCanon1359 (c : MultiplePenaltyRemissionByCanon1359) : Prop :=
  ∃ first second, first ≠ second ∧
    c.penaltyHeldBeforeRemission c.offender first c.remission ∧
    c.penaltyHeldBeforeRemission c.offender second c.remission

def PenaltyWithinRemissionScopeByCanon1359 (c : MultiplePenaltyRemissionByCanon1359) (penalty : EventId) : Prop :=
  SeveralPenaltiesHeldByCanon1359 c ∧ c.penaltyHeldBeforeRemission c.offender penalty c.remission ∧
  ((c.remissionScopeReview c.remission = .particular ∧ c.penaltyExpresslyNamedInRemission c.remission penalty) ∨
   (c.remissionScopeReview c.remission = .general ∧
    c.reviewedPetitionRelationship c.offender c.petition c.remission ∧
    c.concealmentReview c.offender c.petition penalty = .notConcealedInBadFaith))

/-- Source-relative result of the same actual grant, with other legal
requirements kept as independent qualified premises. -/
def PenaltyRemittedByCanon1359 (c : MultiplePenaltyRemissionByCanon1359) (penalty : EventId) : Prop :=
  c.actualRemissionGrant c.remitter c.offender c.remission ∧
  c.otherLegalRequirementsForGrantSatisfied c.remitter c.offender c.remission ∧
  PenaltyWithinRemissionScopeByCanon1359 c penalty

theorem canon1359_explicit_remission_does_not_remit_unlisted_penalty
    (c : MultiplePenaltyRemissionByCanon1359) (penalty : EventId)
    (particular : c.remissionScopeReview c.remission = .particular)
    (notNamed : ¬ c.penaltyExpresslyNamedInRemission c.remission penalty) :
    ¬ PenaltyRemittedByCanon1359 c penalty := by
  intro remitted
  rcases remitted.2.2.2.2 with express | general
  · exact notNamed express.2
  · have wrong := particular.symm.trans general.1
    contradiction

theorem canon1359_general_remission_excludes_maliciously_omitted_penalties
    (c : MultiplePenaltyRemissionByCanon1359) (penalty : EventId)
    (general : c.remissionScopeReview c.remission = .general)
    (maliciousOmission : c.concealmentReview c.offender c.petition penalty = .concealedInBadFaith) :
    ¬ PenaltyRemittedByCanon1359 c penalty := by
  intro remitted
  rcases remitted.2.2.2.2 with express | included
  · have wrong := general.symm.trans express.1
    contradiction
  · have wrong := maliciousOmission.symm.trans included.2.2
    contradiction

theorem canon1359_general_remission_includes_held_penalty_not_bad_faith_concealed
    (c : MultiplePenaltyRemissionByCanon1359) (penalty : EventId)
    (grant : c.actualRemissionGrant c.remitter c.offender c.remission)
    (requirements : c.otherLegalRequirementsForGrantSatisfied c.remitter c.offender c.remission)
    (several : SeveralPenaltiesHeldByCanon1359 c)
    (held : c.penaltyHeldBeforeRemission c.offender penalty c.remission)
    (general : c.remissionScopeReview c.remission = .general)
    (petition : c.reviewedPetitionRelationship c.offender c.petition c.remission)
    (notConcealed : c.concealmentReview c.offender c.petition penalty = .notConcealedInBadFaith) :
    PenaltyRemittedByCanon1359 c penalty :=
  ⟨grant, requirements, several, held, Or.inr ⟨general, petition, notConcealed⟩⟩

theorem canon1359_particular_remission_includes_same_held_expressly_named_penalty
    (c : MultiplePenaltyRemissionByCanon1359) (penalty : EventId)
    (grant : c.actualRemissionGrant c.remitter c.offender c.remission)
    (requirements : c.otherLegalRequirementsForGrantSatisfied c.remitter c.offender c.remission)
    (several : SeveralPenaltiesHeldByCanon1359 c)
    (held : c.penaltyHeldBeforeRemission c.offender penalty c.remission)
    (particular : c.remissionScopeReview c.remission = .particular)
    (named : c.penaltyExpresslyNamedInRemission c.remission penalty) :
    PenaltyRemittedByCanon1359 c penalty :=
  ⟨grant, requirements, several, held, Or.inl ⟨particular, named⟩⟩

/-! C.1360: remission extorted by force, grave fear, or fraud is invalid by
the law itself. -/
structure PurportedPenaltyRemissionByCanon1360 where
  remitter : SubjectId
  offender : PhysicalPersonId
  penalty : EventId
  remissionAct : ActId
  actualActPurportingToRemitPenalty : SubjectId → PhysicalPersonId → EventId → ActId → Prop

def ActualPurportedRemissionByCanon1360 (c : PurportedPenaltyRemissionByCanon1360) : Prop :=
  c.actualActPurportingToRemitPenalty c.remitter c.offender c.penalty c.remissionAct

structure GraveFearExtortionReviewByCanon1360 where
  graveFearExperiencedBy : SubjectId → EventId → Prop
  remissionActExtortedThrough : SubjectId → EventId → ActId → Prop

def RemissionExtortedByGraveFearByCanon1360 (c : PurportedPenaltyRemissionByCanon1360)
    (review : GraveFearExtortionReviewByCanon1360) : Prop :=
  ∃ pressure, review.graveFearExperiencedBy c.remitter pressure ∧
    review.remissionActExtortedThrough c.remitter pressure c.remissionAct

structure RemissionCoercionByCanon1360 where
  base : PurportedPenaltyRemissionByCanon1360
  fearReview : GraveFearExtortionReviewByCanon1360
  forceExertedAgainst : SubjectId → EventId → Prop
  fraudPracticedAgainst : SubjectId → EventId → Prop
  remissionActExtortedThrough : SubjectId → EventId → ActId → Prop

def RemissionExtortedByForceByCanon1360 (c : RemissionCoercionByCanon1360) : Prop :=
  ∃ pressure, c.forceExertedAgainst c.base.remitter pressure ∧
    c.remissionActExtortedThrough c.base.remitter pressure c.base.remissionAct

def RemissionExtortedByFraudByCanon1360 (c : RemissionCoercionByCanon1360) : Prop :=
  ∃ pressure, c.fraudPracticedAgainst c.base.remitter pressure ∧
    c.remissionActExtortedThrough c.base.remitter pressure c.base.remissionAct

/-- The three independent statutorily listed grounds establish nullity
ipso iure of the actual purported remission. No converse validity claim. -/
def RemissionInvalidByCanon1360 (c : RemissionCoercionByCanon1360) : Prop :=
  ActualPurportedRemissionByCanon1360 c.base ∧
  (RemissionExtortedByForceByCanon1360 c ∨
   RemissionExtortedByGraveFearByCanon1360 c.base c.fearReview ∨
   RemissionExtortedByFraudByCanon1360 c)

theorem canon1360_force_extorted_remission_is_invalid
    (c : RemissionCoercionByCanon1360)
    (remission : ActualPurportedRemissionByCanon1360 c.base)
    (force : RemissionExtortedByForceByCanon1360 c) :
    RemissionInvalidByCanon1360 c := ⟨remission, Or.inl force⟩

theorem canon1360_grave_fear_extorted_remission_is_invalid
    (c : RemissionCoercionByCanon1360)
    (remission : ActualPurportedRemissionByCanon1360 c.base)
    (fear : RemissionExtortedByGraveFearByCanon1360 c.base c.fearReview) :
    RemissionInvalidByCanon1360 c := ⟨remission, Or.inr (Or.inl fear)⟩

theorem canon1360_fraud_extorted_remission_is_invalid
    (c : RemissionCoercionByCanon1360)
    (remission : ActualPurportedRemissionByCanon1360 c.base)
    (fraud : RemissionExtortedByFraudByCanon1360 c) :
    RemissionInvalidByCanon1360 c := ⟨remission, Or.inr (Or.inr fraud)⟩

/-! C.1357's sacramental-internal-forum route preserves the independent
faculties under cc.508 and 976. Those canons are not prerequisites of the
additional confessor route. Actual sacramental and faculty classifications
remain qualified-review premises. -/
inductive ConfessionalCensureByCanon1357 where
  | excommunication
  | interdict
  | suspension
  | other
  deriving DecidableEq, Repr

structure ConfessionalCensureCaseByCanon1357 where
  penitent : PhysicalPersonId
  censure : EventId
  confession : EventId
  confessor : SubjectId
  proposedRemission : EventId
  censureKind : EventId → ConfessionalCensureByCanon1357
  penaltyMode : EventId → PenaltyMode
  censureAttachmentStage : PhysicalPersonId → EventId → LawPenaltyAttachmentStageByCanon1355
  qualifiedActingConfessor : SubjectId → PhysicalPersonId → EventId → Prop
  remissionInInternalSacramentalForum : SubjectId → PhysicalPersonId → EventId → EventId → EventId → Prop
  competentSuperior : SubjectId
  necessaryWaitingPeriod : EventId
  qualifiedSuperiorForProvision : SubjectId → PhysicalPersonId → EventId → Prop
  periodNecessaryForSuperiorToProvide : SubjectId → EventId → EventId → Prop
  remainingInStateOfGraveSinWouldBeDifficult : PhysicalPersonId → EventId → Prop

def ConfessionalRemissionHardshipByCanon1357p1 (c : ConfessionalCensureCaseByCanon1357) : Prop :=
  c.qualifiedSuperiorForProvision c.competentSuperior c.penitent c.censure ∧
  c.periodNecessaryForSuperiorToProvide c.competentSuperior c.censure c.necessaryWaitingPeriod ∧
  c.remainingInStateOfGraveSinWouldBeDifficult c.penitent c.necessaryWaitingPeriod

inductive ReferralRepairKindByCanon1357 where
  | scandal | harm
  deriving DecidableEq, Repr

structure ConfessionalReferralReviewByCanon1357 where
  remissionTime : Instant
  actualRemissionGrantedByCanon1357p1 : SubjectId → PhysicalPersonId → EventId → EventId → Instant → Prop
  deadline : Instant
  reviewedOneMonthDeadline : Instant → Instant → Prop
  recipient : SubjectId
  competentSuperiorForRecourse : SubjectId → PhysicalPersonId → EventId → Prop
  priestWithRequisiteFaculty : SubjectId → PhysicalPersonId → EventId → Prop
  recourseTime : Instant
  directRecourse : PhysicalPersonId → EventId → EventId → SubjectId → Instant → Prop
  recourseThroughConfessorWithoutName : PhysicalPersonId → EventId → EventId → SubjectId → SubjectId → Instant → Prop
  confessorImposedRecourseAndObedienceUnderReincurrence : SubjectId → PhysicalPersonId → EventId → EventId → Prop
  penitentAbidesByRecipientInstructions : PhysicalPersonId → EventId → EventId → SubjectId → Prop
  confessorImposedAppropriatePenance : SubjectId → PhysicalPersonId → EventId → EventId → Prop
  urgentRepairExtent : PhysicalPersonId → EventId → EventId → ReferralRepairKindByCanon1357 → Prop
  confessorImposedRequiredExtentOfRepair : SubjectId → PhysicalPersonId → EventId → EventId → ReferralRepairKindByCanon1357 → Prop

structure ConfessionalRemissionByCanon1357 where
  base : ConfessionalCensureCaseByCanon1357
  referral : ConfessionalReferralReviewByCanon1357

def ActualConfessionalRemissionByCanon1357 (c : ConfessionalRemissionByCanon1357) : Prop :=
  c.referral.actualRemissionGrantedByCanon1357p1 c.base.confessor c.base.penitent c.base.censure
    c.base.proposedRemission c.referral.remissionTime

def QualifiedRecipientForConfessionalRecourse (penitent : PhysicalPersonId) (censure : EventId)
    (review : ConfessionalReferralReviewByCanon1357) : Prop :=
  review.competentSuperiorForRecourse review.recipient penitent censure ∨
  review.priestWithRequisiteFaculty review.recipient penitent censure

def QualifiedRecourseRecipientByCanon1357p2 (c : ConfessionalRemissionByCanon1357) : Prop :=
  QualifiedRecipientForConfessionalRecourse c.base.penitent c.base.censure c.referral

def AnonymousConfessorRecourseByCanon1357p2 (c : ConfessionalRemissionByCanon1357) : Prop :=
  c.referral.recourseThroughConfessorWithoutName c.base.penitent c.base.censure c.base.proposedRemission
    c.base.confessor c.referral.recipient c.referral.recourseTime

def TimelyIdentifiedConfessionalRecourse (penitent : PhysicalPersonId) (censure remission : EventId)
    (confessor : SubjectId) (start : Instant) (review : ConfessionalReferralReviewByCanon1357) : Prop :=
  review.reviewedOneMonthDeadline start review.deadline ∧
  start.tick ≤ review.recourseTime.tick ∧
  review.recourseTime.tick ≤ review.deadline.tick ∧
  QualifiedRecipientForConfessionalRecourse penitent censure review ∧
  (review.directRecourse penitent censure remission review.recipient review.recourseTime ∨
    review.recourseThroughConfessorWithoutName penitent censure remission confessor review.recipient review.recourseTime)

def TimelyRecourseByCanon1357p2 (c : ConfessionalRemissionByCanon1357) : Prop :=
  TimelyIdentifiedConfessionalRecourse c.base.penitent c.base.censure c.base.proposedRemission
    c.base.confessor c.referral.remissionTime c.referral

def ReferralRepairRequiredByCanon1357p2 (c : ConfessionalRemissionByCanon1357)
    (kind : ReferralRepairKindByCanon1357) : Prop :=
  c.referral.urgentRepairExtent c.base.penitent c.base.censure c.base.proposedRemission kind

def RemissionPermittedInConfessionByCanon1357p1 (c : ConfessionalRemissionByCanon1357) : Prop :=
  (c.base.censureKind c.base.censure = .excommunication ∨ c.base.censureKind c.base.censure = .interdict) ∧
  c.base.penaltyMode c.base.censure = .lataeSententiae ∧
  c.base.censureAttachmentStage c.base.penitent c.base.censure = .incurredUndeclared ∧
  c.base.qualifiedActingConfessor c.base.confessor c.base.penitent c.base.confession ∧
  c.base.remissionInInternalSacramentalForum c.base.confessor c.base.penitent c.base.confession
    c.base.censure c.base.proposedRemission ∧
  ConfessionalRemissionHardshipByCanon1357p1 c.base

theorem canon1357p1_undeclared_excommunication_with_faculty_and_hardship_permits_remission
    (c : ConfessionalRemissionByCanon1357)
    (kind : c.base.censureKind c.base.censure = .excommunication)
    (automatic : c.base.penaltyMode c.base.censure = .lataeSententiae)
    (undeclared : c.base.censureAttachmentStage c.base.penitent c.base.censure = .incurredUndeclared)
    (confessor : c.base.qualifiedActingConfessor c.base.confessor c.base.penitent c.base.confession)
    (forum : c.base.remissionInInternalSacramentalForum c.base.confessor c.base.penitent c.base.confession
      c.base.censure c.base.proposedRemission)
    (hardship : ConfessionalRemissionHardshipByCanon1357p1 c.base) :
    RemissionPermittedInConfessionByCanon1357p1 c :=
  ⟨Or.inl kind, automatic, undeclared, confessor, forum, hardship⟩

theorem canon1357p1_undeclared_interdict_with_faculty_and_hardship_permits_remission
    (c : ConfessionalRemissionByCanon1357)
    (kind : c.base.censureKind c.base.censure = .interdict)
    (automatic : c.base.penaltyMode c.base.censure = .lataeSententiae)
    (undeclared : c.base.censureAttachmentStage c.base.penitent c.base.censure = .incurredUndeclared)
    (confessor : c.base.qualifiedActingConfessor c.base.confessor c.base.penitent c.base.confession)
    (forum : c.base.remissionInInternalSacramentalForum c.base.confessor c.base.penitent c.base.confession
      c.base.censure c.base.proposedRemission)
    (hardship : ConfessionalRemissionHardshipByCanon1357p1 c.base) :
    RemissionPermittedInConfessionByCanon1357p1 c :=
  ⟨Or.inr kind, automatic, undeclared, confessor, forum, hardship⟩

theorem canon1357p1_suspension_has_no_confessional_exception_route
    (c : ConfessionalRemissionByCanon1357)
    (kind : c.base.censureKind c.base.censure = .suspension) :
    ¬ RemissionPermittedInConfessionByCanon1357p1 c := by
  intro route
  rcases route.1 with excommunication | interdict
  · cases kind.symm.trans excommunication
  · cases kind.symm.trans interdict

def ReferralBurdenByCanon1357p2 (c : ConfessionalRemissionByCanon1357) : Prop :=
  ActualConfessionalRemissionByCanon1357 c ∧ TimelyRecourseByCanon1357p2 c ∧
  c.referral.confessorImposedRecourseAndObedienceUnderReincurrence c.base.confessor c.base.penitent
    c.base.censure c.base.proposedRemission ∧
  c.referral.penitentAbidesByRecipientInstructions c.base.penitent c.base.censure
    c.base.proposedRemission c.referral.recipient ∧
  c.referral.confessorImposedAppropriatePenance c.base.confessor c.base.penitent c.base.censure
    c.base.proposedRemission ∧
  (∀ kind, ReferralRepairRequiredByCanon1357p2 c kind →
    c.referral.confessorImposedRequiredExtentOfRepair c.base.confessor c.base.penitent c.base.censure
      c.base.proposedRemission kind)

theorem canon1357p1_declared_censure_cannot_use_undeclared_confessional_remission_route
    (c : ConfessionalRemissionByCanon1357)
    (declared : c.base.censureAttachmentStage c.base.penitent c.base.censure = .declared) :
    Not (RemissionPermittedInConfessionByCanon1357p1 c) := by
  intro remission
  have wrong := declared.symm.trans remission.2.2.1
  contradiction

theorem canon1357p2_failure_to_refer_within_month_fails_referral_burden
    (c : ConfessionalRemissionByCanon1357)
    (notReferred : ¬ TimelyRecourseByCanon1357p2 c) :
    ¬ ReferralBurdenByCanon1357p2 c :=
  fun burden => notReferred burden.2.1

theorem canon1357p2_anonymous_recourse_via_confessor_is_permitted
    (c : ConfessionalRemissionByCanon1357)
    (deadline : c.referral.reviewedOneMonthDeadline c.referral.remissionTime c.referral.deadline)
    (afterGrant : c.referral.remissionTime.tick ≤ c.referral.recourseTime.tick)
    (timely : c.referral.recourseTime.tick ≤ c.referral.deadline.tick)
    (recipient : QualifiedRecourseRecipientByCanon1357p2 c)
    (anonymous : AnonymousConfessorRecourseByCanon1357p2 c) :
    TimelyRecourseByCanon1357p2 c := ⟨deadline, afterGrant, timely, recipient, Or.inr anonymous⟩

/-! C.1354 supplies additional bases of remission competence and requires
strict interpretation when remission is reserved by the Apostolic See. -/
inductive PenalNormByCanon1354 where
  | law (version : VersionId)
  | precept (act : ActId)
  deriving DecidableEq, Repr

structure DispensationRemissionCaseByCanon1354p1 where
  authority : SubjectId
  offender : PhysicalPersonId
  norm : PenalNormByCanon1354
  associatedPenalty : EventId
  normConstitutesOrThreatensPenalty : PenalNormByCanon1354 → EventId → Prop
  canDispenseFromPenalLawForPerson : SubjectId → PhysicalPersonId → VersionId → Prop
  canExemptFromPenalPreceptForPerson : SubjectId → PhysicalPersonId → ActId → Prop

def DispensationOrExemptionPowerByCanon1354p1 (c : DispensationRemissionCaseByCanon1354p1) : Prop :=
  match c.norm with
  | .law version => c.canDispenseFromPenalLawForPerson c.authority c.offender version
  | .precept act => c.canExemptFromPenalPreceptForPerson c.authority c.offender act

/-- An additional basis of competence, for that norm's penalty. Separate
reservation, applicable law, and individual conditions for remission remain
subject to qualified review; no dispensing act is required for this basis. -/
def RemissionCompetenceByCanon1354p1 (c : DispensationRemissionCaseByCanon1354p1) : Prop :=
  c.normConstitutesOrThreatensPenalty c.norm c.associatedPenalty ∧ DispensationOrExemptionPowerByCanon1354p1 c

structure PenalNormRemissionGrantByCanon1354p2 where
  norm : PenalNormByCanon1354
  penalty : EventId
  normValidlyConstitutesPenalty : PenalNormByCanon1354 → EventId → Prop
  proposedRemittingAuthority : SubjectId
  subjectOfRemission : PhysicalPersonId
  actualGrantForThisScope : PenalNormByCanon1354 → EventId → SubjectId → PhysicalPersonId → Prop

/-- Constituting norm has capacity to include a remission grant. Actual
inclusion and qualified individual scope are a separate competence basis. -/
def MayGrantRemissionPowerByCanon1354p2 (c : PenalNormRemissionGrantByCanon1354p2) : Prop :=
  c.normValidlyConstitutesPenalty c.norm c.penalty

def RemissionCompetenceByCanon1354p2 (c : PenalNormRemissionGrantByCanon1354p2) : Prop :=
  MayGrantRemissionPowerByCanon1354p2 c ∧
  c.actualGrantForThisScope c.norm c.penalty c.proposedRemittingAuthority c.subjectOfRemission

theorem canon1354p2_2021_constituting_norm_can_grant_remission_power
    (c : PenalNormRemissionGrantByCanon1354p2)
    (constituting : c.normValidlyConstitutesPenalty c.norm c.penalty) :
    MayGrantRemissionPowerByCanon1354p2 c := constituting

theorem canon1354p2_2021_actual_grant_establishes_additional_competence
    (c : PenalNormRemissionGrantByCanon1354p2) (constituting : MayGrantRemissionPowerByCanon1354p2 c)
    (grant : c.actualGrantForThisScope c.norm c.penalty c.proposedRemittingAuthority c.subjectOfRemission) :
    RemissionCompetenceByCanon1354p2 c := ⟨constituting, grant⟩

theorem canon1354p2_without_specific_law_or_precept_empowerment_no_competence
    (c : PenalNormRemissionGrantByCanon1354p2)
    (notEmpowered : ¬ c.actualGrantForThisScope c.norm c.penalty c.proposedRemittingAuthority c.subjectOfRemission) :
    ¬ RemissionCompetenceByCanon1354p2 c := fun competence => notEmpowered competence.2

inductive ReservedRemissionRecipientByCanon1354p3 where
  | apostolicSee
  | otherAuthority (authority : SubjectId)
  deriving DecidableEq, Repr

structure ApostolicRemissionReservationByCanon1354p3 where
  reservation : ActId
  penalty : EventId
  recipient : ReservedRemissionRecipientByCanon1354p3
  actualApostolicSeeReservation : ActId → EventId → ReservedRemissionRecipientByCanon1354p3 → Prop
  strictlyInterpretedScope : PhysicalPersonId → SubjectId → Prop
  proposedInterpretationScope : PhysicalPersonId → SubjectId → Prop
  qualifiedStrictInterpretationReviewed : Prop

def StrictReservationInterpretationDutyByCanon1354p3 (c : ApostolicRemissionReservationByCanon1354p3) : Prop :=
  c.actualApostolicSeeReservation c.reservation c.penalty c.recipient

/-- Strict scope itself is a supplied canonical interpretation; this local
screen checks the proposed interpretation against it for the actual
reservation and does not decide who may effect a particular remission. -/
def ReservationRespectedByCanon1354p3 (c : ApostolicRemissionReservationByCanon1354p3) : Prop :=
  StrictReservationInterpretationDutyByCanon1354p3 c ∧ c.qualifiedStrictInterpretationReviewed ∧
  ∀ person authority, c.proposedInterpretationScope person authority ↔ c.strictlyInterpretedScope person authority

theorem canon1354p1_2021_same_norm_dispensation_or_exemption_establishes_competence
    (c : DispensationRemissionCaseByCanon1354p1)
    (samePenalty : c.normConstitutesOrThreatensPenalty c.norm c.associatedPenalty)
    (power : DispensationOrExemptionPowerByCanon1354p1 c) :
    RemissionCompetenceByCanon1354p1 c := ⟨samePenalty, power⟩

theorem canon1354p1_no_power_to_dispense_or_exempt_no_general_remission_competence
    (c : DispensationRemissionCaseByCanon1354p1) (noPower : ¬ DispensationOrExemptionPowerByCanon1354p1 c) :
    ¬ RemissionCompetenceByCanon1354p1 c := fun h => noPower h.2

theorem canon1354p3_reservation_must_be_interpreted_strictly
    (c : ApostolicRemissionReservationByCanon1354p3)
    (reserved : c.actualApostolicSeeReservation c.reservation c.penalty c.recipient) :
    StrictReservationInterpretationDutyByCanon1354p3 c := reserved

theorem canon1354p3_2021_qualified_strict_scope_respects_reservation
    (c : ApostolicRemissionReservationByCanon1354p3) (duty : StrictReservationInterpretationDutyByCanon1354p3 c)
    (reviewed : c.qualifiedStrictInterpretationReviewed)
    (matchingScope : ∀ p a, c.proposedInterpretationScope p a ↔ c.strictlyInterpretedScope p a) :
    ReservationRespectedByCanon1354p3 c := ⟨duty, reviewed, matchingScope⟩

theorem canon1354p3_no_extra_case_under_respected_strict_interpretation
    (c : ApostolicRemissionReservationByCanon1354p3) (respected : ReservationRespectedByCanon1354p3 c)
    (person : PhysicalPersonId) (authority : SubjectId)
    (included : c.proposedInterpretationScope person authority) :
    c.strictlyInterpretedScope person authority := (respected.2.2 person authority).mp included

/-! C.1338 excludes certain effects from the available penal form: deprivation
of the power of orders and academic degrees, and nullity as a consequence of
the c.1336 §3 prohibitions. -/
inductive Canon1338PenaltyEffect where
  | prohibitExerciseOfOrderPower
  | prohibitExerciseOfSomeOrderActs
  | depriveOrderPower
  | depriveAcademicDegree
  | prohibitOtherRightOrOffice
  deriving DecidableEq, Repr

/-- The permitted kind of order-power restriction only: other competence,
penalty-establishment and case conditions are separate. -/
def OrderExerciseProhibitionRecognizedByCanon1338p2 : Canon1338PenaltyEffect → Prop
  | .prohibitExerciseOfOrderPower => True
  | .prohibitExerciseOfSomeOrderActs => True
  | _ => False

def DeprivationExcludedByCanon1338p2 : Canon1338PenaltyEffect → Prop
  | .depriveOrderPower => True
  | .depriveAcademicDegree => True
  | _ => False

theorem canon1338p2_order_exercise_whole_or_some_acts_recognized :
    OrderExerciseProhibitionRecognizedByCanon1338p2 .prohibitExerciseOfOrderPower ∧
      OrderExerciseProhibitionRecognizedByCanon1338p2 .prohibitExerciseOfSomeOrderActs :=
  ⟨True.intro, True.intro⟩

theorem canon1338p2_order_power_and_academic_degree_deprivation_forbidden :
    DeprivationExcludedByCanon1338p2 .depriveOrderPower ∧
      DeprivationExcludedByCanon1338p2 .depriveAcademicDegree :=
  ⟨True.intro, True.intro⟩

theorem canon1338p2_recognized_order_prohibition_not_excluded_deprivation
    (effect : Canon1338PenaltyEffect)
    (recognized : OrderExerciseProhibitionRecognizedByCanon1338p2 effect) :
    ¬ DeprivationExcludedByCanon1338p2 effect := by
  cases effect <;> simp_all [OrderExerciseProhibitionRecognizedByCanon1338p2, DeprivationExcludedByCanon1338p2]

theorem canon1338p2_1983_order_power_and_academic_degree_deprivation_forbidden :
    OrderExerciseProhibitionRecognizedByCanon1338p2 .prohibitExerciseOfOrderPower ∧
      OrderExerciseProhibitionRecognizedByCanon1338p2 .prohibitExerciseOfSomeOrderActs ∧
      DeprivationExcludedByCanon1338p2 .depriveOrderPower ∧
      DeprivationExcludedByCanon1338p2 .depriveAcademicDegree := by
  exact ⟨True.intro, True.intro, True.intro, True.intro⟩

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
abbrev InterdictProhibitedActByCanon1332p1 := ExcommunicationForbiddenActByCanon1331p1

inductive InterdictScopeByCanon1332 where
  | fullDefault
  | limitedByLawOrPrecept
  | notReviewed
  deriving DecidableEq

inductive LimitedInterdictTargetByCanon1332p2 where
  | particularAction (identity : Nat) (kind : InterdictProhibitedActByCanon1332p1)
  | otherIndividualRight (identity : Nat)
  deriving DecidableEq

def LimitedInterdictTargetWithinSourceScopeByCanon1332p2
    (target : LimitedInterdictTargetByCanon1332p2) : Prop :=
  match target with
  | .particularAction _ kind => ExcommunicationActUnderFirstFourItemsByCanon1331 kind
  | .otherIndividualRight _ => True

inductive LimitedInterdictNormSourceByCanon1332p2 where
  | law
  | precept
  deriving DecidableEq

structure LimitedInterdictDefinitionByCanon1332p2 where
  source : LimitedInterdictNormSourceByCanon1332p2
  specifiedTarget : LimitedInterdictTargetByCanon1332p2 → Prop

/-- Scope of the proposed norm only: particular listed actions or other
individual rights. The supplied target identities and membership are legal
and factual classifications, not an assertion of competent enactment. -/
def LimitedInterdictScopeWithinSourceByCanon1332p2
    (definition : LimitedInterdictDefinitionByCanon1332p2) : Prop :=
  (∃ target, definition.specifiedTarget target) ∧
    ∀ target, definition.specifiedTarget target →
      LimitedInterdictTargetWithinSourceScopeByCanon1332p2 target

structure InterdictCaseByCanon1332 where
  currentlyBoundByInterdict : Prop
  scope : InterdictScopeByCanon1332
  limitedDefinition : Option LimitedInterdictDefinitionByCanon1332p2

/-- The default rule is applicable to the referenced first four items in
a reviewed unrestricted interdict. A limited interdict is treated separately
by the law or precept that specifies its scope. -/
def ProhibitedByInterdictByCanon1332p1
    (c : InterdictCaseByCanon1332) (act : InterdictProhibitedActByCanon1332p1) : Prop :=
  c.currentlyBoundByInterdict ∧ c.scope = .fullDefault ∧
    ExcommunicationActUnderFirstFourItemsByCanon1331 act

def ProhibitedUnderLimitedInterdictByCanon1332p2
    (c : InterdictCaseByCanon1332) (target : LimitedInterdictTargetByCanon1332p2) : Prop :=
  c.currentlyBoundByInterdict ∧ c.scope = .limitedByLawOrPrecept ∧
    ∃ definition, c.limitedDefinition = some definition ∧
      LimitedInterdictScopeWithinSourceByCanon1332p2 definition ∧
      definition.specifiedTarget target

theorem canon1332p1_interdict_carries_the_first_four_liturgical_prohibitions
    (c : InterdictCaseByCanon1332) (act : InterdictProhibitedActByCanon1332p1)
    (interdict : c.currentlyBoundByInterdict)
    (fullScope : c.scope = .fullDefault)
    (listed : ExcommunicationActUnderFirstFourItemsByCanon1331 act) :
    ProhibitedByInterdictByCanon1332p1 c act :=
  ⟨interdict, fullScope, listed⟩

theorem canon1332p1_nondefault_scope_no_default_prohibition
    (c : InterdictCaseByCanon1332) (act : InterdictProhibitedActByCanon1332p1)
    (notDefault : c.scope ≠ .fullDefault) :
    ¬ ProhibitedByInterdictByCanon1332p1 c act := by
  intro prohibited
  exact notDefault prohibited.2.1

theorem canon1332p2_limited_scope_definition_requires_only_source_targets
    (definition : LimitedInterdictDefinitionByCanon1332p2)
    (hasTarget : ∃ target, definition.specifiedTarget target)
    (allAllowed : ∀ target, definition.specifiedTarget target →
      LimitedInterdictTargetWithinSourceScopeByCanon1332p2 target) :
    LimitedInterdictScopeWithinSourceByCanon1332p2 definition :=
  ⟨hasTarget, allAllowed⟩

theorem canon1332p2_reviewed_limited_scope_prohibits_exact_specified_target
    (c : InterdictCaseByCanon1332) (target : LimitedInterdictTargetByCanon1332p2)
    (definition : LimitedInterdictDefinitionByCanon1332p2)
    (bound : c.currentlyBoundByInterdict)
    (limited : c.scope = .limitedByLawOrPrecept)
    (actualDefinition : c.limitedDefinition = some definition)
    (withinScope : LimitedInterdictScopeWithinSourceByCanon1332p2 definition)
    (specified : definition.specifiedTarget target) :
    ProhibitedUnderLimitedInterdictByCanon1332p2 c target :=
  ⟨bound, limited, definition, actualDefinition, withinScope, specified⟩

theorem canon1332p2_limited_interdict_requires_this_target_to_be_specified
    (c : InterdictCaseByCanon1332) (target : LimitedInterdictTargetByCanon1332p2)
    (definition : LimitedInterdictDefinitionByCanon1332p2)
    (actualDefinition : c.limitedDefinition = some definition)
    (prohibited : ProhibitedUnderLimitedInterdictByCanon1332p2 c target) :
    definition.specifiedTarget target := by
  rcases prohibited.2.2 with ⟨chosen, chosenDefinition, _, selected⟩
  have same : chosen = definition := Option.some.inj (chosenDefinition.symm.trans actualDefinition)
  subst chosen
  exact selected

theorem canon1332p2_no_reviewed_definition_no_limited_prohibition
    (c : InterdictCaseByCanon1332) (target : LimitedInterdictTargetByCanon1332p2)
    (noDefinition : c.limitedDefinition = none) :
    ¬ ProhibitedUnderLimitedInterdictByCanon1332p2 c target := by
  intro prohibited
  rcases prohibited.2.2 with ⟨definition, defined, _⟩
  rw [noDefinition] at defined
  cases defined

structure InterdictLiturgicalActionByCanon1332p3 where
  interdict : InterdictCaseByCanon1332
  proposedActionIdentity : Nat
  proposedActionKind : InterdictProhibitedActByCanon1332p1
  referencedCanon1331p2ContextAppliesToThisInterdict : Prop
  wishesToPerformThisAction : Prop
  graveCauseObstructsRequiredResponse : Prop

def InterdictActuallyProhibitsReferencedActionByCanon1332p3
    (c : InterdictLiturgicalActionByCanon1332p3) : Prop :=
  ExcommunicationActUnderFirstFourItemsByCanon1331 c.proposedActionKind ∧
    (ProhibitedByInterdictByCanon1332p1 c.interdict c.proposedActionKind ∨
      ProhibitedUnderLimitedInterdictByCanon1332p2 c.interdict
        (.particularAction c.proposedActionIdentity c.proposedActionKind))

/-- The incorporated c.1331 §2 n.1 context requires qualified review as
applied to an interdict, including its public-stage scope. No excommunication
status or decision about the precise imported public-stage rule is inferred. -/
def InterdictRestraintRequiredByCanon1332p3 (c : InterdictLiturgicalActionByCanon1332p3) : Prop :=
  InterdictActuallyProhibitsReferencedActionByCanon1332p3 c ∧
    c.referencedCanon1331p2ContextAppliesToThisInterdict ∧
    c.wishesToPerformThisAction ∧ ¬ c.graveCauseObstructsRequiredResponse

theorem canon1332p3_referenced_action_and_reviewed_context_requires_response
    (c : InterdictLiturgicalActionByCanon1332p3)
    (prohibited : InterdictActuallyProhibitsReferencedActionByCanon1332p3 c)
    (context : c.referencedCanon1331p2ContextAppliesToThisInterdict)
    (wishes : c.wishesToPerformThisAction)
    (noGraveCause : ¬ c.graveCauseObstructsRequiredResponse) :
    InterdictRestraintRequiredByCanon1332p3 c :=
  ⟨prohibited, context, wishes, noGraveCause⟩

theorem canon1332p3_grave_cause_exception_limits_interdict_liturgical_restraint
    (c : InterdictLiturgicalActionByCanon1332p3)
    (graveCause : c.graveCauseObstructsRequiredResponse) :
    ¬ InterdictRestraintRequiredByCanon1332p3 c := by
  intro required
  exact required.2.2.2 graveCause

theorem canon1332p3_unreviewed_reference_context_no_response_duty
    (c : InterdictLiturgicalActionByCanon1332p3)
    (noContext : ¬ c.referencedCanon1331p2ContextAppliesToThisInterdict) :
    ¬ InterdictRestraintRequiredByCanon1332p3 c := by
  intro required
  exact noContext required.2.1

/-! The original c.1332 refers only to original c.1331 §1 nn.1–2 and adds
the §2 n.1 restraint after imposition or declaration. -/
inductive OriginalInterdictActByCanon1332 where
  | ministerialParticipation (participation : OriginalWorshipParticipationByCanon1331p1i1)
  | sacramentalAct (act : OriginalSacramentalActByCanon1331p1i2)
  | unrelatedAct

def OriginalInterdictActWithinReferencedItemsByCanon1332
    (act : OriginalInterdictActByCanon1332) : Prop :=
  match act with
  | .ministerialParticipation participation =>
      OriginalMinisterialParticipationWithinSourceScopeByCanon1331p1i1 participation
  | .sacramentalAct sacramental => OriginalSacramentalActWithinSourceScopeByCanon1331p1i2 sacramental
  | .unrelatedAct => False

structure OriginalInterdictCaseByCanon1332 where
  currentlyBoundByInterdict : Prop
  interdictImposed : Prop
  interdictDeclared : Prop
  proposedMinisterialParticipation : OriginalWorshipParticipationByCanon1331p1i1
  wishesToEngageInThisParticipation : Prop
  graveCauseObstructsRequiredResponse : Prop

def OriginalInterdictProhibitsByCanon1332
    (c : OriginalInterdictCaseByCanon1332)
    (act : OriginalInterdictActByCanon1332) : Prop :=
  c.currentlyBoundByInterdict ∧ OriginalInterdictActWithinReferencedItemsByCanon1332 act

def OriginalInterdictRestraintByCanon1332
    (c : OriginalInterdictCaseByCanon1332) : Prop :=
  OriginalInterdictProhibitsByCanon1332 c (.ministerialParticipation c.proposedMinisterialParticipation) ∧
    (c.interdictImposed ∨ c.interdictDeclared) ∧ c.wishesToEngageInThisParticipation ∧
    ¬ c.graveCauseObstructsRequiredResponse

theorem canon1332_1983_interdict_carries_two_original_excommunication_groups
    (c : OriginalInterdictCaseByCanon1332)
    (interdict : c.currentlyBoundByInterdict)
    (act : OriginalInterdictActByCanon1332)
    (referenced : OriginalInterdictActWithinReferencedItemsByCanon1332 act) :
    OriginalInterdictProhibitsByCanon1332 c act :=
  ⟨interdict, referenced⟩

theorem canon1332_1983_public_interdict_adds_liturgical_restraint
    (c : OriginalInterdictCaseByCanon1332)
    (prohibited : OriginalInterdictProhibitsByCanon1332 c
      (.ministerialParticipation c.proposedMinisterialParticipation))
    (publicStage : c.interdictImposed ∨ c.interdictDeclared)
    (wishes : c.wishesToEngageInThisParticipation)
    (noGraveCause : ¬ c.graveCauseObstructsRequiredResponse) :
    OriginalInterdictRestraintByCanon1332 c :=
  ⟨prohibited, publicStage, wishes, noGraveCause⟩

theorem canon1332_1983_no_current_interdict_no_liturgical_restraint_duty
    (c : OriginalInterdictCaseByCanon1332) (notBound : ¬ c.currentlyBoundByInterdict) :
    ¬ OriginalInterdictRestraintByCanon1332 c := by
  intro restraint
  exact notBound restraint.1.1

inductive SuspensionRestrictionObjectByCanon1333p3i1 where
  | office
  | governancePower
  | otherObject
  deriving DecidableEq

structure SuspensionExclusionByCanon1333p3 where
  restrictionObjectAtIssue : SuspensionRestrictionObjectByCanon1333p3i1
  outsideAuthorityOfSuperiorConstitutingThisPenalty : Bool
  offenderHoldsResidenceRightAtIssue : Bool
  residenceRightAtIssueHeldByReasonOfOffice : Bool
  lataeSententiaeSuspension : Bool
  offenderHoldsAdministrationRightAtIssue : Bool
  goodsAtIssuePertainingToOffendersOwnOffice : Bool

def OfficeOrGovernanceOutsideConstitutingSuperiorByCanon1333p3i1
    (c : SuspensionExclusionByCanon1333p3) : Prop :=
  (c.restrictionObjectAtIssue = .office ∨ c.restrictionObjectAtIssue = .governancePower) ∧
    c.outsideAuthorityOfSuperiorConstitutingThisPenalty = true

def OfficeBasedResidenceRightExcludedByCanon1333p3i2
    (c : SuspensionExclusionByCanon1333p3) : Prop :=
  c.offenderHoldsResidenceRightAtIssue = true ∧ c.residenceRightAtIssueHeldByReasonOfOffice = true

def ExcludedFromSuspensionByCanon1333p3i3 (c : SuspensionExclusionByCanon1333p3) : Prop :=
  c.lataeSententiaeSuspension = true ∧ c.offenderHoldsAdministrationRightAtIssue = true ∧
    c.goodsAtIssuePertainingToOffendersOwnOffice = true

theorem canon1333p3i3_latae_suspension_excludes_administration_of_office_goods
    (c : SuspensionExclusionByCanon1333p3)
    (automatic : c.lataeSententiaeSuspension = true)
    (right : c.offenderHoldsAdministrationRightAtIssue = true)
    (goods : c.goodsAtIssuePertainingToOffendersOwnOffice = true) :
    ExcludedFromSuspensionByCanon1333p3i3 c := ⟨automatic, right, goods⟩

theorem canon1333p3i3_ferendae_suspension_has_no_this_automatic_goods_exclusion
    (c : SuspensionExclusionByCanon1333p3)
    (ferendae : c.lataeSententiaeSuspension = false) :
    Not (ExcludedFromSuspensionByCanon1333p3i3 c) := by
  intro excluded
  exact Bool.noConfusion (ferendae.symm.trans excluded.1)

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

inductive Canon1327LawForm where
  | generalNorm | individualOffense
  deriving DecidableEq

structure Canon1327Case where
  rule : CircumstanceRuleByCanon1327
  lawForm : Canon1327LawForm
  crossReferencedCasesBeyond1323To1326 : Bool

/-- Both witnesses explicitly distinguish two independent authority routes.
The legal classification of additional circumstances and own-penalty identity
are supplied case facts. -/
def CircumstanceRuleAuthorizedByCanon1327 (c : Canon1327Case) : Prop :=
  (c.rule.source = .particularLaw ∧ c.crossReferencedCasesBeyond1323To1326 = true) ∨
    (c.rule.source = .penalPrecept ∧ c.rule.preceptConstitutesThePenaltyAtIssue = true)

theorem canon1327_2021_particular_law_may_add_each_effect_in_either_form
    (c : Canon1327Case) (law : c.rule.source = .particularLaw)
    (beyond : c.crossReferencedCasesBeyond1323To1326 = true) :
    CircumstanceRuleAuthorizedByCanon1327 c :=
  Or.inl ⟨law, beyond⟩

theorem canon1327_2021_precept_own_penalty_route
    (c : Canon1327Case) (precept : c.rule.source = .penalPrecept)
    (ownPenalty : c.rule.preceptConstitutesThePenaltyAtIssue = true) :
    CircumstanceRuleAuthorizedByCanon1327 c :=
  Or.inr ⟨precept, ownPenalty⟩

theorem canon1327_precept_circumstance_must_be_tied_to_penalty_it_constitutes
    (c : Canon1327Case)
    (precept : c.rule.source = .penalPrecept)
    (authorized : CircumstanceRuleAuthorizedByCanon1327 c) :
    c.rule.preceptConstitutesThePenaltyAtIssue = true := by
  rcases authorized with ⟨law, _⟩ | ⟨_, penalty⟩
  · have contradiction : Canon1327NormSource.penalPrecept = .particularLaw :=
      precept.symm.trans law
    cases contradiction
  · exact penalty

/-! The original wording is independently matched to the same two authority
routes; its source identity and proof mapping remain historical. -/
abbrev OriginalCanon1327LawForm := Canon1327LawForm
abbrev OriginalCanon1327Case := Canon1327Case

def OriginalCircumstanceRuleAuthorizedByCanon1327
    (c : OriginalCanon1327Case) : Prop :=
  CircumstanceRuleAuthorizedByCanon1327 c

theorem canon1327_1983_particular_law_may_add_each_effect_in_either_form
    (c : OriginalCanon1327Case)
    (law : c.rule.source = .particularLaw)
    (beyond : c.crossReferencedCasesBeyond1323To1326 = true) :
    OriginalCircumstanceRuleAuthorizedByCanon1327 c :=
  Or.inl ⟨law, beyond⟩

theorem canon1327_1983_precept_own_penalty_route
    (c : OriginalCanon1327Case)
    (precept : c.rule.source = .penalPrecept)
    (ownPenalty : c.rule.preceptConstitutesThePenaltyAtIssue = true) :
    OriginalCircumstanceRuleAuthorizedByCanon1327 c :=
  Or.inr ⟨precept, ownPenalty⟩

theorem canon1327_1983_precept_effect_requires_its_own_penalty
    (c : OriginalCanon1327Case)
    (precept : c.rule.source = .penalPrecept)
    (authorized : OriginalCircumstanceRuleAuthorizedByCanon1327 c) :
    c.rule.preceptConstitutesThePenaltyAtIssue = true :=
  canon1327_precept_circumstance_must_be_tied_to_penalty_it_constitutes c precept authorized

/-! C.1337 §1 distinguishes prohibition of residence, which can affect
clerics or religious, from prescription of residence, whose personal scope is
specified more narrowly in the canon. -/
inductive ResidencePenaltyClericalStatusByCanon1337p1 where
  | nonCleric | secularCleric | otherCleric
  deriving DecidableEq, Repr

structure ResidencePenaltyTargetByCanon1337p1 where
  clericalStatus : ResidencePenaltyClericalStatusByCanon1337p1
  isReligious : Bool

inductive ResidencePenaltyKindByCanon1337p1 where
  | prohibitResidence
  | prescribeResidence
  deriving DecidableEq, Repr

def TargetCoveredByResidencePenaltyByCanon1337p1
    (kind : ResidencePenaltyKindByCanon1337p1) (target : ResidencePenaltyTargetByCanon1337p1)
    (withinReligiousConstitutions : Bool) : Prop :=
  match kind with
  | .prohibitResidence =>
      target.clericalStatus ≠ .nonCleric ∨ target.isReligious = true
  | .prescribeResidence =>
      target.clericalStatus = .secularCleric ∨
        (target.isReligious = true ∧ withinReligiousConstitutions = true)

theorem canon1337p1_residence_penalty_excludes_noncleric_nonreligious
    (kind : ResidencePenaltyKindByCanon1337p1) :
    ¬ TargetCoveredByResidencePenaltyByCanon1337p1 kind ⟨.nonCleric, false⟩ false := by
  cases kind <;> simp [TargetCoveredByResidencePenaltyByCanon1337p1]

theorem canon1337p1_1983_residence_prohibition_covers_cleric_and_religious
    (target : ResidencePenaltyTargetByCanon1337p1)
    (withinConstitutions : Bool)
    (covered : target.clericalStatus ≠ .nonCleric ∨ target.isReligious = true) :
    TargetCoveredByResidencePenaltyByCanon1337p1 .prohibitResidence target withinConstitutions :=
  covered

theorem canon1337p1_1983_residence_prescription_for_religious_needs_constitutional_scope
    (target : ResidencePenaltyTargetByCanon1337p1)
    (notSecular : target.clericalStatus ≠ .secularCleric)
    (withinConstitutions : Bool)
    (outside : withinConstitutions = false) :
    ¬ TargetCoveredByResidencePenaltyByCanon1337p1
      .prescribeResidence target withinConstitutions := by
  intro covered
  rcases covered with secular | religious
  · exact notSecular secular
  · exact Bool.noConfusion (outside.symm.trans religious.2)

/-! C.1340 differentiates an external-forum penance's positive character
from the absolute bar on imposing public penance for a hidden transgression. -/
structure PenanceWorkCaseByCanon1340p1 where
  externalForum : Prop
  specificWorkToBePerformed : Prop
  workOfReligion : Prop
  workOfPiety : Prop
  workOfCharity : Prop

/-- A single work may satisfy more than one named source category. -/
def PenanceWorkCategoryByCanon1340p1 (c : PenanceWorkCaseByCanon1340p1) : Prop :=
  c.workOfReligion ∨ c.workOfPiety ∨ c.workOfCharity

/-- The definition of a work to be performed as an external-forum penance.
Classification is not evidence of actual imposition or performance. -/
def IsExternalPenanceWorkByCanon1340 (c : PenanceWorkCaseByCanon1340p1) : Prop :=
  c.externalForum ∧ c.specificWorkToBePerformed ∧ PenanceWorkCategoryByCanon1340p1 c

theorem canon1340p1_external_penance_is_work_of_religion_piety_or_charity
    (c : PenanceWorkCaseByCanon1340p1)
    (external : c.externalForum)
    (work : c.specificWorkToBePerformed)
    (category : PenanceWorkCategoryByCanon1340p1 c) :
    IsExternalPenanceWorkByCanon1340 c := ⟨external, work, category⟩

theorem canon1340p1_external_penance_requires_specific_work_and_named_category
    (c : PenanceWorkCaseByCanon1340p1)
    (penance : IsExternalPenanceWorkByCanon1340 c) :
    c.specificWorkToBePerformed ∧ PenanceWorkCategoryByCanon1340p1 c :=
  penance.2

theorem canon1340p1_outside_external_forum_no_this_definition
    (c : PenanceWorkCaseByCanon1340p1)
    (outside : ¬ c.externalForum) :
    ¬ IsExternalPenanceWorkByCanon1340 c :=
  fun qualifies => outside qualifies.1

inductive TransgressionOccultStatusByCanon1340p2 where
  | occult | nonoccult | notReviewed
  deriving DecidableEq, Repr

inductive PenancePublicStatusByCanon1340p2 where
  | publicPenance | nonpublicPenance | notReviewed
  deriving DecidableEq, Repr

structure PenanceImpositionByCanon1340 where
  transgressionForWhichPenanceImposed : Nat
  reviewedTransgressionIdentity : Nat
  transgressionStatus : TransgressionOccultStatusByCanon1340p2
  penancePublicStatus : PenancePublicStatusByCanon1340p2

/-- Absolute exclusion for public penance due to the same occult transgression.
The absence of this established exclusion supplies no permission to impose. -/
def PublicPenanceExcludedByCanon1340p2 (c : PenanceImpositionByCanon1340) : Prop :=
  c.reviewedTransgressionIdentity = c.transgressionForWhichPenanceImposed ∧
    c.transgressionStatus = .occult ∧ c.penancePublicStatus = .publicPenance

theorem canon1340p2_occult_transgression_never_gets_public_penance
    (c : PenanceImpositionByCanon1340)
    (sameTransgression : c.reviewedTransgressionIdentity = c.transgressionForWhichPenanceImposed)
    (occult : c.transgressionStatus = .occult)
    (publicPenance : c.penancePublicStatus = .publicPenance) :
    PublicPenanceExcludedByCanon1340p2 c :=
  ⟨sameTransgression, occult, publicPenance⟩

theorem canon1340p2_nonpublic_penance_outside_this_exclusion
    (c : PenanceImpositionByCanon1340)
    (nonpublic : c.penancePublicStatus = .nonpublicPenance) :
    ¬ PublicPenanceExcludedByCanon1340p2 c := by
  intro excluded
  exact PenancePublicStatusByCanon1340p2.noConfusion (nonpublic.symm.trans excluded.2.2)

structure OrdinaryPenanceAdditionByCanon1340p3 where
  competentOrdinaryForThisRemedy : Prop
  remedyKind : RecordedRemedyKindByCanon1339p3
  identifiedPenalRemedyForSubject : Prop
  prudentJudgmentSupportsThisPenanceAddition : Prop
  proposedPenance : PenanceWorkCaseByCanon1340p1
  penanceActuallyAddedToThisRemedy : Prop

def PenanceAdditionPowerByCanon1340p3 (c : OrdinaryPenanceAdditionByCanon1340p3) : Prop :=
  c.competentOrdinaryForThisRemedy ∧ c.identifiedPenalRemedyForSubject ∧
    (c.remedyKind = .warning ∨ c.remedyKind = .correction)

/-- The prudent exercise of this discretionary power is considered separately
from actual addition and independently from other substantive/legal limits. -/
def PenanceAdditionPrudentChoiceScreenByCanon1340p3 (c : OrdinaryPenanceAdditionByCanon1340p3) : Prop :=
  PenanceAdditionPowerByCanon1340p3 c ∧ c.prudentJudgmentSupportsThisPenanceAddition ∧
    IsExternalPenanceWorkByCanon1340 c.proposedPenance

theorem canon1340p3_ordinary_has_discretionary_power_for_listed_penal_remedy
    (c : OrdinaryPenanceAdditionByCanon1340p3)
    (ordinary : c.competentOrdinaryForThisRemedy)
    (remedy : c.identifiedPenalRemedyForSubject)
    (listed : c.remedyKind = .warning ∨ c.remedyKind = .correction) :
    PenanceAdditionPowerByCanon1340p3 c := ⟨ordinary, remedy, listed⟩

theorem canon1340p3_1983_ordinary_may_add_penance_to_warning_or_correction
    (c : OrdinaryPenanceAdditionByCanon1340p3)
    (power : PenanceAdditionPowerByCanon1340p3 c)
    (prudent : c.prudentJudgmentSupportsThisPenanceAddition)
    (work : IsExternalPenanceWorkByCanon1340 c.proposedPenance) :
    PenanceAdditionPrudentChoiceScreenByCanon1340p3 c := ⟨power, prudent, work⟩

theorem canon1340p3_2021_ordinary_may_add_penance_to_warning_or_correction
    (c : OrdinaryPenanceAdditionByCanon1340p3)
    (power : PenanceAdditionPowerByCanon1340p3 c)
    (prudent : c.prudentJudgmentSupportsThisPenanceAddition)
    (work : IsExternalPenanceWorkByCanon1340 c.proposedPenance) :
    PenanceAdditionPrudentChoiceScreenByCanon1340p3 c := ⟨power, prudent, work⟩

theorem canon1340p3_no_reviewed_prudent_choice_no_this_addition_screen
    (c : OrdinaryPenanceAdditionByCanon1340p3)
    (noPrudent : ¬ c.prudentJudgmentSupportsThisPenanceAddition) :
    ¬ PenanceAdditionPrudentChoiceScreenByCanon1340p3 c :=
  fun permitted => noPrudent permitted.2.1

/-! C.1342 permits a decree route only where a just cause obstructs a
judicial process, while retaining the specified defense and moral-certainty
requirements; perpetual penalties are excluded from this route. -/
inductive DecreePenaltyDurationStatusByCanon1342p2 where
  | perpetual | nonperpetual | notReviewed
  deriving DecidableEq, Repr

inductive ConstitutingInstrumentKindByCanon1342p2 where
  | law | precept | otherOrUnreviewed
  deriving DecidableEq, Repr

inductive ConstitutingDecreeBarStatusByCanon1342p2 where
  | forbids | doesNotForbid | notReviewed
  deriving DecidableEq, Repr

structure DecreePenaltyExclusionReviewByCanon1342p2 where
  reviewedPenaltyIdentity : Nat
  duration : DecreePenaltyDurationStatusByCanon1342p2
  constitutingInstrumentKind : ConstitutingInstrumentKindByCanon1342p2
  penaltyActuallyConstitutedByThisInstrument : Option Nat
  decreeBarStatus : ConstitutingDecreeBarStatusByCanon1342p2

def DecreeConstitutingInstrumentMatchesByCanon1342p2
    (penaltyIdentity : Nat) (r : DecreePenaltyExclusionReviewByCanon1342p2) : Prop :=
  (r.constitutingInstrumentKind = .law ∨ r.constitutingInstrumentKind = .precept) ∧
    r.penaltyActuallyConstitutedByThisInstrument = some penaltyIdentity

/-- A direct absolute exclusion, either because the actual penalty has
perpetual duration or its own constituting law/precept forbids a decree. -/
def DecreePenaltyHasExclusionByCanon1342p2
    (penaltyIdentity : Nat) (r : DecreePenaltyExclusionReviewByCanon1342p2) : Prop :=
  r.reviewedPenaltyIdentity = penaltyIdentity ∧
    (r.duration = .perpetual ∨
      (DecreeConstitutingInstrumentMatchesByCanon1342p2 penaltyIdentity r ∧ r.decreeBarStatus = .forbids))

/-- Survival of this particular source screen requires a matched reviewed
nonperpetual penalty and a constituting instrument that does not forbid
the decree route. Other legal conditions remain independently required. -/
def DecreePenaltySurvivesExclusionReviewByCanon1342p2
    (penaltyIdentity : Nat) (r : DecreePenaltyExclusionReviewByCanon1342p2) : Prop :=
  r.reviewedPenaltyIdentity = penaltyIdentity ∧ r.duration = .nonperpetual ∧
    DecreeConstitutingInstrumentMatchesByCanon1342p2 penaltyIdentity r ∧
    r.decreeBarStatus = .doesNotForbid

theorem canon1342p2_established_exclusion_no_survival
    (penaltyIdentity : Nat) (r : DecreePenaltyExclusionReviewByCanon1342p2)
    (excluded : DecreePenaltyHasExclusionByCanon1342p2 penaltyIdentity r) :
    ¬ DecreePenaltySurvivesExclusionReviewByCanon1342p2 penaltyIdentity r := by
  intro survives
  rcases excluded.2 with perpetual | forbidden
  · exact DecreePenaltyDurationStatusByCanon1342p2.noConfusion (perpetual.symm.trans survives.2.1)
  · exact ConstitutingDecreeBarStatusByCanon1342p2.noConfusion (forbidden.2.symm.trans survives.2.2.2)

structure DecreeProcedureReviewByCanon1342p1 where
  reviewedProceedingIdentity : EventId
  reviewedIssuerIdentity : Nat
  reviewedAccusedIdentity : Nat
  properlySummonedAccusedNeglectedAppearance : Prop
  assessorOneIdentity : Nat
  assessorTwoIdentity : Nat
  allProofsAndArgumentsCarefullyWeighedWithTheseAssessors : Prop
  delictCertainlyEstablished : Prop
  criminalActionNotExtinguished : Prop
  legalAndFactualReasonsSetOut : Prop
  moralCertaintyDrawnFromActsAndProofs : Prop
  proofsEvaluatedAccordingToConscienceAndLaw : Prop
  remainingApplicablePenalDecreeRulesSatisfied : Prop

structure DecreePenaltyPrerequisitesByCanon1342 where
  justCauseObstructsJudicialProcess : Bool
  accusationAndEvidenceCommunicated : Bool
  defenseOpportunityProvided : Bool
  decreeIssuerHasMoralCertainty : Bool
  penaltyIdentity : Nat
  penaltyExclusionReview : DecreePenaltyExclusionReviewByCanon1342p2
  proceedingIdentity : EventId
  decreeIssuerIdentity : Nat
  accusedIdentity : Nat
  procedureReview : Option DecreeProcedureReviewByCanon1342p1

def DecreeNoticeDefenseOrNonappearanceByCanon1342p1
    (c : DecreePenaltyPrerequisitesByCanon1342)
    (r : DecreeProcedureReviewByCanon1342p1) : Prop :=
  (c.accusationAndEvidenceCommunicated = true ∧ c.defenseOpportunityProvided = true) ∨
    r.properlySummonedAccusedNeglectedAppearance

def DecreeProcedureObservedByCanon1342p1 (c : DecreePenaltyPrerequisitesByCanon1342) : Prop :=
  ∃ r, c.procedureReview = some r ∧
    r.reviewedProceedingIdentity = c.proceedingIdentity ∧
    r.reviewedIssuerIdentity = c.decreeIssuerIdentity ∧
    r.reviewedAccusedIdentity = c.accusedIdentity ∧
    DecreeNoticeDefenseOrNonappearanceByCanon1342p1 c r ∧
    r.assessorOneIdentity ≠ r.assessorTwoIdentity ∧
    r.allProofsAndArgumentsCarefullyWeighedWithTheseAssessors ∧
    r.delictCertainlyEstablished ∧ r.criminalActionNotExtinguished ∧
    r.legalAndFactualReasonsSetOut ∧ r.moralCertaintyDrawnFromActsAndProofs ∧
    r.proofsEvaluatedAccordingToConscienceAndLaw ∧ r.remainingApplicablePenalDecreeRulesSatisfied

/-- Joint procedural screen, including the separately stated §2 limits.
The §1 source route and the direct §2 exclusions are represented separately. -/
def DecreeMayImposeOrDeclarePenaltyByCanon1342 (c : DecreePenaltyPrerequisitesByCanon1342) : Prop :=
  c.justCauseObstructsJudicialProcess = true ∧
    DecreeProcedureObservedByCanon1342p1 c ∧ c.decreeIssuerHasMoralCertainty = true ∧
    DecreePenaltySurvivesExclusionReviewByCanon1342p2 c.penaltyIdentity c.penaltyExclusionReview

theorem canon1342p1_no_just_cause_blocks_penalty_decree_route
    (c : DecreePenaltyPrerequisitesByCanon1342)
    (noJustCause : c.justCauseObstructsJudicialProcess = false) :
    ¬ DecreeMayImposeOrDeclarePenaltyByCanon1342 c := by
  intro decree
  exact Bool.noConfusion (noJustCause.symm.trans decree.1)

theorem canon1342p2_perpetual_penalty_cannot_be_imposed_by_decree
    (c : DecreePenaltyPrerequisitesByCanon1342)
    (matched : c.penaltyExclusionReview.reviewedPenaltyIdentity = c.penaltyIdentity)
    (perpetual : c.penaltyExclusionReview.duration = .perpetual) :
    ¬ DecreeMayImposeOrDeclarePenaltyByCanon1342 c :=
  fun screen => canon1342p2_established_exclusion_no_survival _ _
    ⟨matched, Or.inl perpetual⟩ screen.2.2.2

/-! Original c.1342 §1 separates decree-based penalty imposition or
declaration, which needs a just cause obstructing a judicial process, from
application of remedies and penances by decree in any case. The Book VII
procedure inputs remain explicit for a penal decision. -/
inductive OriginalCanon1342DecreeAct where
  | imposePenalty | declarePenalty | applyPenalRemedy | applyPenance
  deriving DecidableEq, Repr

structure OriginalCanon1342DecreeCase where
  competentSuperior : Bool
  penalty : DecreePenaltyPrerequisitesByCanon1342

/-- The original §1 route screen only. Other legal conditions (including
§2 and Book VII safeguards) remain independently applicable. -/
def OriginalDecreeSourceRouteByCanon1342p1
    (c : OriginalCanon1342DecreeCase)
    (act : OriginalCanon1342DecreeAct) : Prop :=
  c.competentSuperior = true ∧
    match act with
    | .imposePenalty | .declarePenalty => c.penalty.justCauseObstructsJudicialProcess = true
    | .applyPenalRemedy | .applyPenance => True

def OriginalDecreePenaltyProcedureScreenByCanon1342
    (c : OriginalCanon1342DecreeCase)
    (act : OriginalCanon1342DecreeAct) : Prop :=
  OriginalDecreeSourceRouteByCanon1342p1 c act ∧
    (act = .imposePenalty ∨ act = .declarePenalty) ∧
    DecreeMayImposeOrDeclarePenaltyByCanon1342 c.penalty

theorem canon1342p1_1983_just_cause_opens_imposition_or_declaration_source_route
    (c : OriginalCanon1342DecreeCase)
    (superior : c.competentSuperior = true)
    (cause : c.penalty.justCauseObstructsJudicialProcess = true) :
    OriginalDecreeSourceRouteByCanon1342p1 c .imposePenalty ∧
      OriginalDecreeSourceRouteByCanon1342p1 c .declarePenalty :=
  ⟨⟨superior, cause⟩, ⟨superior, cause⟩⟩

theorem canon1342p1_1983_just_cause_and_procedure_allow_penalty_decree
    (c : OriginalCanon1342DecreeCase) (act : OriginalCanon1342DecreeAct)
    (superior : c.competentSuperior = true)
    (penalAct : act = .imposePenalty ∨ act = .declarePenalty)
    (safeguards : DecreeMayImposeOrDeclarePenaltyByCanon1342 c.penalty) :
    OriginalDecreePenaltyProcedureScreenByCanon1342 c act := by
  refine ⟨?_, penalAct, safeguards⟩
  rcases penalAct with impose | declare
  · rw [impose]
    exact ⟨superior, safeguards.1⟩
  · rw [declare]
    exact ⟨superior, safeguards.1⟩

theorem canon1342p1_1983_remedy_or_penance_decree_has_no_just_cause_gate
    (c : OriginalCanon1342DecreeCase)
    (superior : c.competentSuperior = true) :
    OriginalDecreeSourceRouteByCanon1342p1 c .applyPenalRemedy ∧
      OriginalDecreeSourceRouteByCanon1342p1 c .applyPenance :=
  ⟨⟨superior, True.intro⟩, ⟨superior, True.intro⟩⟩

theorem canon1342p1_1983_no_just_cause_no_penalty_decree_source_route
    (c : OriginalCanon1342DecreeCase)
    (noCause : c.penalty.justCauseObstructsJudicialProcess = false) :
    ¬ OriginalDecreeSourceRouteByCanon1342p1 c .imposePenalty ∧
      ¬ OriginalDecreeSourceRouteByCanon1342p1 c .declarePenalty := by
  constructor <;> intro route
  · exact Bool.noConfusion (noCause.symm.trans route.2)
  · exact Bool.noConfusion (noCause.symm.trans route.2)

/-- The revised §1 route: unlike the original textual clause, express
observance of c.1720 and c.1608 is part of the penal decree route. -/
def RevisedDecreeSourceRouteByCanon1342p1
    (c : OriginalCanon1342DecreeCase) (act : OriginalCanon1342DecreeAct) : Prop :=
  c.competentSuperior = true ∧
    match act with
    | .imposePenalty | .declarePenalty =>
        c.penalty.justCauseObstructsJudicialProcess = true ∧
          DecreeProcedureObservedByCanon1342p1 c.penalty ∧
          c.penalty.decreeIssuerHasMoralCertainty = true
    | .applyPenalRemedy | .applyPenance => True

theorem canon1342p1_2021_penalty_decrees_require_just_cause_and_referred_procedure
    (c : OriginalCanon1342DecreeCase)
    (superior : c.competentSuperior = true)
    (cause : c.penalty.justCauseObstructsJudicialProcess = true)
    (procedure : DecreeProcedureObservedByCanon1342p1 c.penalty)
    (certainty : c.penalty.decreeIssuerHasMoralCertainty = true) :
    RevisedDecreeSourceRouteByCanon1342p1 c .imposePenalty ∧
      RevisedDecreeSourceRouteByCanon1342p1 c .declarePenalty :=
  ⟨⟨superior, cause, procedure, certainty⟩, ⟨superior, cause, procedure, certainty⟩⟩

theorem canon1342p1_2021_missing_procedure_review_blocks_penalty_decree_route
    (c : OriginalCanon1342DecreeCase)
    (missing : ¬ DecreeProcedureObservedByCanon1342p1 c.penalty) :
    ¬ RevisedDecreeSourceRouteByCanon1342p1 c .imposePenalty ∧
      ¬ RevisedDecreeSourceRouteByCanon1342p1 c .declarePenalty :=
  ⟨fun route => missing route.2.2.1, fun route => missing route.2.2.1⟩

theorem canon1342p1_2021_remedy_and_penance_routes_have_no_penalty_just_cause_gate
    (c : OriginalCanon1342DecreeCase)
    (superior : c.competentSuperior = true) :
    RevisedDecreeSourceRouteByCanon1342p1 c .applyPenalRemedy ∧
      RevisedDecreeSourceRouteByCanon1342p1 c .applyPenance :=
  ⟨⟨superior, True.intro⟩, ⟨superior, True.intro⟩⟩

def DecreePenaltyActExcludedByCanon1342p2
    (penaltyIdentity : Nat) (r : DecreePenaltyExclusionReviewByCanon1342p2)
    (act : OriginalCanon1342DecreeAct) : Prop :=
  (act = .imposePenalty ∨ act = .declarePenalty) ∧
    DecreePenaltyHasExclusionByCanon1342p2 penaltyIdentity r

theorem canon1342p2_1983_perpetual_or_forbidden_penalty_cannot_use_decree
    (penaltyIdentity : Nat) (r : DecreePenaltyExclusionReviewByCanon1342p2)
    (excluded : DecreePenaltyHasExclusionByCanon1342p2 penaltyIdentity r) :
    DecreePenaltyActExcludedByCanon1342p2 penaltyIdentity r .imposePenalty ∧
      DecreePenaltyActExcludedByCanon1342p2 penaltyIdentity r .declarePenalty :=
  ⟨⟨Or.inl rfl, excluded⟩, ⟨Or.inr rfl, excluded⟩⟩

theorem canon1342p2_2021_perpetual_or_forbidden_penalty_cannot_use_decree
    (penaltyIdentity : Nat) (r : DecreePenaltyExclusionReviewByCanon1342p2)
    (excluded : DecreePenaltyHasExclusionByCanon1342p2 penaltyIdentity r) :
    DecreePenaltyActExcludedByCanon1342p2 penaltyIdentity r .imposePenalty ∧
      DecreePenaltyActExcludedByCanon1342p2 penaltyIdentity r .declarePenalty :=
  ⟨⟨Or.inl rfl, excluded⟩, ⟨Or.inr rfl, excluded⟩⟩

theorem canon1342p2_1983_excluded_penalty_blocks_combined_decree_screen
    (c : DecreePenaltyPrerequisitesByCanon1342)
    (excluded : DecreePenaltyHasExclusionByCanon1342p2 c.penaltyIdentity c.penaltyExclusionReview) :
    ¬ DecreeMayImposeOrDeclarePenaltyByCanon1342 c :=
  fun screen => canon1342p2_established_exclusion_no_survival _ _ excluded screen.2.2.2

inductive JudgeRuleInstrumentKindByCanon1342p3 where
  | law | precept | otherOrUnreviewed
  deriving DecidableEq, Repr

inductive JudgeRuleContraryStatusByCanon1342p3 where
  | otherwiseEstablished | notOtherwiseEstablished | notReviewed
  deriving DecidableEq, Repr

inductive JudgeRuleProcedureStatusByCanon1342p3 where
  | procedureOnly | notProcedureOnly | notReviewed
  deriving DecidableEq, Repr

structure Canon1342p3TransferCase where
  judgeRuleIdentity : Nat
  ruleInstrument : JudgeRuleInstrumentKindByCanon1342p3
  ruleConcernsJudicialPenaltyForThisCase : Prop
  judicialPenalActConcerned : OriginalCanon1342DecreeAct
  superiorCompetentForThisExtraJudicialDecree : Prop
  superiorUsesExtraJudicialDecree : Prop
  superiorPenalAct : OriginalCanon1342DecreeAct
  actualDecisionIdentity : EventId
  reviewedRuleIdentity : Nat
  reviewedDecisionIdentity : EventId
  contraryStatus : JudgeRuleContraryStatusByCanon1342p3
  procedureStatus : JudgeRuleProcedureStatusByCanon1342p3
  superiorActuallyObservesTransferredRule : Prop

def JudgeRuleTransferredToSuperiorByCanon1342p3 (c : Canon1342p3TransferCase) : Prop :=
  (c.ruleInstrument = .law ∨ c.ruleInstrument = .precept) ∧
    c.ruleConcernsJudicialPenaltyForThisCase ∧
    (c.judicialPenalActConcerned = .imposePenalty ∨ c.judicialPenalActConcerned = .declarePenalty) ∧
    c.superiorCompetentForThisExtraJudicialDecree ∧ c.superiorUsesExtraJudicialDecree ∧
    c.superiorPenalAct = c.judicialPenalActConcerned ∧
    c.reviewedRuleIdentity = c.judgeRuleIdentity ∧
    c.reviewedDecisionIdentity = c.actualDecisionIdentity ∧
    c.contraryStatus = .notOtherwiseEstablished ∧ c.procedureStatus = .notProcedureOnly

/-- Transfer establishes applicability of the rule, not actual compliance
or an obligation to exercise a discretionary permission granted by it. -/
def ApplicableTransferredRuleUnobservedByCanon1342p3 (c : Canon1342p3TransferCase) : Prop :=
  JudgeRuleTransferredToSuperiorByCanon1342p3 c ∧ ¬ c.superiorActuallyObservesTransferredRule

theorem canon1342p3_1983_nonprocedural_judge_rule_transfers_to_decree_superior
    (c : Canon1342p3TransferCase)
    (instrument : c.ruleInstrument = .law ∨ c.ruleInstrument = .precept)
    (penalRule : c.ruleConcernsJudicialPenaltyForThisCase)
    (penalAct : c.judicialPenalActConcerned = .imposePenalty ∨ c.judicialPenalActConcerned = .declarePenalty)
    (superior : c.superiorCompetentForThisExtraJudicialDecree)
    (decree : c.superiorUsesExtraJudicialDecree)
    (matchedAct : c.superiorPenalAct = c.judicialPenalActConcerned)
    (matchedRule : c.reviewedRuleIdentity = c.judgeRuleIdentity)
    (matchedDecision : c.reviewedDecisionIdentity = c.actualDecisionIdentity)
    (noContrary : c.contraryStatus = .notOtherwiseEstablished)
    (notProcedureOnly : c.procedureStatus = .notProcedureOnly) :
    JudgeRuleTransferredToSuperiorByCanon1342p3 c :=
  ⟨instrument, penalRule, penalAct, superior, decree, matchedAct, matchedRule, matchedDecision,
    noContrary, notProcedureOnly⟩

theorem canon1342p3_2021_nonprocedural_judge_rule_transfers_to_decree_superior
    (c : Canon1342p3TransferCase)
    (instrument : c.ruleInstrument = .law ∨ c.ruleInstrument = .precept)
    (penalRule : c.ruleConcernsJudicialPenaltyForThisCase)
    (penalAct : c.judicialPenalActConcerned = .imposePenalty ∨ c.judicialPenalActConcerned = .declarePenalty)
    (superior : c.superiorCompetentForThisExtraJudicialDecree)
    (decree : c.superiorUsesExtraJudicialDecree)
    (matchedAct : c.superiorPenalAct = c.judicialPenalActConcerned)
    (matchedRule : c.reviewedRuleIdentity = c.judgeRuleIdentity)
    (matchedDecision : c.reviewedDecisionIdentity = c.actualDecisionIdentity)
    (noContrary : c.contraryStatus = .notOtherwiseEstablished)
    (notProcedureOnly : c.procedureStatus = .notProcedureOnly) :
    JudgeRuleTransferredToSuperiorByCanon1342p3 c :=
  ⟨instrument, penalRule, penalAct, superior, decree, matchedAct, matchedRule, matchedDecision,
    noContrary, notProcedureOnly⟩

theorem canon1342p3_procedure_only_rule_does_not_transfer
    (c : Canon1342p3TransferCase)
    (procedureOnly : c.procedureStatus = .procedureOnly) :
    ¬ JudgeRuleTransferredToSuperiorByCanon1342p3 c :=
  fun transferred => JudgeRuleProcedureStatusByCanon1342p3.noConfusion
    (procedureOnly.symm.trans transferred.2.2.2.2.2.2.2.2.2)

theorem canon1342p3_contrary_established_rule_does_not_transfer
    (c : Canon1342p3TransferCase)
    (contrary : c.contraryStatus = .otherwiseEstablished) :
    ¬ JudgeRuleTransferredToSuperiorByCanon1342p3 c :=
  fun transferred => JudgeRuleContraryStatusByCanon1342p3.noConfusion
    (contrary.symm.trans transferred.2.2.2.2.2.2.2.2.1)

/-! C.1351: a penalty's continuing force is separate from whether the law,
precept, or authority that constituted or declared it remains in office. -/
inductive AuthorityRoleByCanon1351 where
  | constituted | imposed | declared
  deriving DecidableEq, Repr

inductive ExpressExceptionReviewByCanon1351 where
  | noneApplicable | applicable | unreviewed
  deriving DecidableEq, Repr

structure ContinuingPenaltyByCanon1351 where
  offender : PhysicalPersonId
  penalty : EventId
  penaltyActuallyAttachedToOffender : PhysicalPersonId → EventId → Prop
  noIndependentTerminationOfPenaltyReviewed : PhysicalPersonId → EventId → Prop
  expressExceptionReview : PhysicalPersonId → EventId → TerritoryId → ExpressExceptionReviewByCanon1351
  authorityPerformedRoleForPenalty : PhysicalPersonId → AuthorityRoleByCanon1351 → EventId → Prop
  authorityRightHasEnded : PhysicalPersonId → Prop

/-- The underlying attachment and legal cessation review are actual supplied
facts. Personal continuity under this clause is independent of a location or
of an authority's continuing right and does not decide other suspensions. -/
def PersonalPenaltyContinuityGroundByCanon1351 (c : ContinuingPenaltyByCanon1351) : Prop :=
  c.penaltyActuallyAttachedToOffender c.offender c.penalty ∧
  c.noIndependentTerminationOfPenaltyReviewed c.offender c.penalty

def PenaltyBindsAtLocationByCanon1351 (c : ContinuingPenaltyByCanon1351) (location : TerritoryId) : Prop :=
  PersonalPenaltyContinuityGroundByCanon1351 c ∧
  c.expressExceptionReview c.offender c.penalty location = .noneApplicable

def PenaltyContinuesByCanon1351 (c : ContinuingPenaltyByCanon1351) : Prop :=
  ∀ location, PenaltyBindsAtLocationByCanon1351 c location

theorem canon1351_penalty_survives_authority_ceasing_unless_law_says_otherwise
    (c : ContinuingPenaltyByCanon1351)
    (attached : c.penaltyActuallyAttachedToOffender c.offender c.penalty)
    (notTerminated : c.noIndependentTerminationOfPenaltyReviewed c.offender c.penalty)
    (noException : ∀ location, c.expressExceptionReview c.offender c.penalty location = .noneApplicable) :
    PenaltyContinuesByCanon1351 c := fun location => ⟨⟨attached, notTerminated⟩, noException location⟩

def RevisedAuthorityRightEndedForPenaltyByCanon1351
    (c : ContinuingPenaltyByCanon1351) (authority : PhysicalPersonId) (role : AuthorityRoleByCanon1351) : Prop :=
  c.authorityPerformedRoleForPenalty authority role c.penalty ∧ c.authorityRightHasEnded authority

theorem canon1351_2021_declaring_authority_right_ceasing_does_not_end_penalty
    (c : ContinuingPenaltyByCanon1351) (authority : PhysicalPersonId)
    (_ended : RevisedAuthorityRightEndedForPenaltyByCanon1351 c authority .declared)
    (attached : c.penaltyActuallyAttachedToOffender c.offender c.penalty)
    (notTerminated : c.noIndependentTerminationOfPenaltyReviewed c.offender c.penalty)
    (noException : ∀ location, c.expressExceptionReview c.offender c.penalty location = .noneApplicable) :
    PenaltyContinuesByCanon1351 c :=
  canon1351_penalty_survives_authority_ceasing_unless_law_says_otherwise c attached notTerminated noException

theorem canon1351_2021_penalty_binds_at_place_without_applicable_exception
    (c : ContinuingPenaltyByCanon1351) (location : TerritoryId)
    (attached : c.penaltyActuallyAttachedToOffender c.offender c.penalty)
    (notTerminated : c.noIndependentTerminationOfPenaltyReviewed c.offender c.penalty)
    (noException : c.expressExceptionReview c.offender c.penalty location = .noneApplicable) :
    PenaltyBindsAtLocationByCanon1351 c location := ⟨⟨attached, notTerminated⟩, noException⟩

theorem canon1351_express_legal_exception_blocks_continuity_rule
    (c : ContinuingPenaltyByCanon1351) (location : TerritoryId)
    (exception : c.expressExceptionReview c.offender c.penalty location = .applicable) :
    ¬ PenaltyBindsAtLocationByCanon1351 c location := by
  intro continuing
  have incompatible : ExpressExceptionReviewByCanon1351.applicable = .noneApplicable :=
    exception.symm.trans continuing.2
  contradiction

/-! C.1353: appeal or recourse against a judicial sentence or decree
imposing or declaring a penalty has suspensive effect. -/
inductive PenalDecisionKindByCanon1353 where
  | judicialSentence | penalAdministrativeDecree | otherDecision
  deriving DecidableEq, Repr

inductive PenalDecisionActionByCanon1353 where
  | imposition | declaration | otherAction
  deriving DecidableEq, Repr

inductive PenalChallengeKindByCanon1353 where
  | judicialAppeal | hierarchicalRecourse
  deriving DecidableEq, Repr

structure PenalChallengeByCanon1353 where
  challengeIdentity : EventId
  contestedDecision : EventId
  kind : PenalChallengeKindByCanon1353
  coveredPenalty : EventId → Prop
  qualifiedActualChallengeFiled : Prop
  filedAt : Instant
  definitivelyResolvedAt : Option Instant

structure PenalAppealByCanon1353 where
  decision : EventId
  offender : PhysicalPersonId
  penalty : EventId
  decisionKind : PenalDecisionKindByCanon1353
  decisionAction : PenalDecisionActionByCanon1353
  actualDecisionActsOnPenaltyForOffender : EventId → PhysicalPersonId → EventId → Prop
  challenge : Option PenalChallengeByCanon1353

def MatchingPenalChallengeRouteByCanon1353
    (decision : PenalDecisionKindByCanon1353) (challenge : PenalChallengeKindByCanon1353) : Prop :=
  (decision = .judicialSentence ∧ challenge = .judicialAppeal) ∨
  (decision = .penalAdministrativeDecree ∧ challenge = .hierarchicalRecourse)

def ActivePenalChallengeByCanon1353 (c : PenalAppealByCanon1353) (ch : PenalChallengeByCanon1353)
    (atTime : Instant) : Prop :=
  ch.contestedDecision = c.decision ∧ ch.coveredPenalty c.penalty ∧
  MatchingPenalChallengeRouteByCanon1353 c.decisionKind ch.kind ∧ ch.qualifiedActualChallengeFiled ∧
  ch.filedAt.tick ≤ atTime.tick ∧ ∀ resolvedAt, ch.definitivelyResolvedAt = some resolvedAt → atTime.tick < resolvedAt.tick

/-- Suspensive effect of the challenged penalty-imposing or -declaring decision;
this does not itself remove an independently incurred automatic penalty or a
separate provisional measure. Procedural admissibility is supplied. -/
def PenalDecisionSuspensiveEffectByCanon1353 (c : PenalAppealByCanon1353) (atTime : Instant) : Prop :=
  c.actualDecisionActsOnPenaltyForOffender c.decision c.offender c.penalty ∧
  (c.decisionAction = .imposition ∨ c.decisionAction = .declaration) ∧
  ∃ ch, c.challenge = some ch ∧ ActivePenalChallengeByCanon1353 c ch atTime

abbrev ExecutionSuspendedByCanon1353 := PenalDecisionSuspensiveEffectByCanon1353

theorem canon1353_filed_appeal_or_recourse_suspends_execution
    (c : PenalAppealByCanon1353) (atTime : Instant) (ch : PenalChallengeByCanon1353)
    (decision : c.actualDecisionActsOnPenaltyForOffender c.decision c.offender c.penalty)
    (penalty : c.decisionAction = .imposition ∨ c.decisionAction = .declaration)
    (challenge : c.challenge = some ch) (active : ActivePenalChallengeByCanon1353 c ch atTime) :
    PenalDecisionSuspensiveEffectByCanon1353 c atTime := ⟨decision, penalty, ch, challenge, active⟩

theorem canon1353_no_appeal_means_no_suspensive_effect_under_this_rule
    (c : PenalAppealByCanon1353) (atTime : Instant) (noAppeal : c.challenge = none) :
    ¬ PenalDecisionSuspensiveEffectByCanon1353 c atTime := by
  intro suspended
  obtain ⟨_, filed, _⟩ := suspended.2.2
  rw [noAppeal] at filed
  contradiction

/-! C.1333 limits suspension to specified powers, rights, or duties; loss of
validity for governance acts requires the additional legislative/decretal
condition in §2. Illicitly received fruits covered by §4 must be restored. -/
inductive SuspensionReceiptKindByCanon1333p4 where
  | fruits | remuneration | pension | similarReceipt | otherReceipt
  deriving DecidableEq, Repr

structure SuspensionDispositionByCanon1333 where
  receiptKindAtIssue : SuspensionReceiptKindByCanon1333p4
  suspensionAppliedAndProhibitsReceiptAtIssue : Bool
  receiptAtIssueActuallyReceivedIllicitly : Bool
  receivedInGoodFaith : Bool

def ListedReceiptByCanon1333p4 (c : SuspensionDispositionByCanon1333) : Prop :=
  c.receiptKindAtIssue ≠ .otherReceipt

def DutyToRestoreByCanon1333p4 (c : SuspensionDispositionByCanon1333) : Prop :=
  ListedReceiptByCanon1333p4 c ∧ c.suspensionAppliedAndProhibitsReceiptAtIssue = true ∧
    c.receiptAtIssueActuallyReceivedIllicitly = true

theorem canon1333p4_illicit_receipt_triggers_restoration_duty
    (c : SuspensionDispositionByCanon1333)
    (listed : ListedReceiptByCanon1333p4 c)
    (prohibited : c.suspensionAppliedAndProhibitsReceiptAtIssue = true)
    (illicit : c.receiptAtIssueActuallyReceivedIllicitly = true) :
    DutyToRestoreByCanon1333p4 c := ⟨listed, prohibited, illicit⟩

theorem canon1333p4_bona_fides_does_not_cancel_restoration_duty
    (c : SuspensionDispositionByCanon1333)
    (listed : ListedReceiptByCanon1333p4 c)
    (prohibited : c.suspensionAppliedAndProhibitsReceiptAtIssue = true)
    (illicit : c.receiptAtIssueActuallyReceivedIllicitly = true)
    (_receivedInGoodFaith : c.receivedInGoodFaith = true) :
    DutyToRestoreByCanon1333p4 c := ⟨listed, prohibited, illicit⟩

inductive AutomaticSuspensionInstrumentByCanon1334p2 where
  | law | precept | otherInstrument
  deriving DecidableEq, Repr

structure AutomaticSuspensionRuleByCanon1334p2 where
  instrumentAtIssue : AutomaticSuspensionInstrumentByCanon1334p2
  lataeSententiae : Bool
  noAddedDetermination : Bool
  noAddedLimitation : Bool
  suspensionActuallyConstituted : Bool

def MayConstituteUndeterminedAutomaticSuspensionByCanon1334p2
    (r : AutomaticSuspensionRuleByCanon1334p2) : Prop :=
  r.instrumentAtIssue = .law ∧ r.lataeSententiae = true ∧
    r.noAddedDetermination = true ∧ r.noAddedLimitation = true

def UndeterminedAutomaticSuspensionByCanon1334p2
    (r : AutomaticSuspensionRuleByCanon1334p2) : Prop :=
  MayConstituteUndeterminedAutomaticSuspensionByCanon1334p2 r ∧
    r.suspensionActuallyConstituted = true

theorem canon1334p2_precept_cannot_establish_undetermined_automatic_suspension
    (r : AutomaticSuspensionRuleByCanon1334p2)
    (precept : r.instrumentAtIssue = .precept) :
    ¬ MayConstituteUndeterminedAutomaticSuspensionByCanon1334p2 r := by
  intro may
  exact AutomaticSuspensionInstrumentByCanon1334p2.noConfusion (precept.symm.trans may.1)

theorem canon1334p2_1983_law_may_establish_unrestricted_automatic_suspension
    (r : AutomaticSuspensionRuleByCanon1334p2)
    (law : r.instrumentAtIssue = .law)
    (automatic : r.lataeSententiae = true)
    (undetermined : r.noAddedDetermination = true)
    (unlimited : r.noAddedLimitation = true) :
    MayConstituteUndeterminedAutomaticSuspensionByCanon1334p2 r :=
  ⟨law, automatic, undetermined, unlimited⟩

inductive CensureExceptionActByCanon1335 where
  | celebrateSacrament | celebrateSacramental | placeGovernanceAct
  | receiveSacrament | unrelatedAct
  deriving DecidableEq, Repr

structure CensureEmergencyByCanon1335p2 where
  actAtIssue : CensureExceptionActByCanon1335
  currentCensureProhibitsThisAct : Bool
  faithfulToBeAssistedInDangerOfDeath : Bool
  thisActNecessaryToAssistThatFaithful : Bool
  lataeSententiae : Bool
  declared : Bool
  requesterIsFaithful : Bool
  faithfulRequestedThisAct : Bool
  requestHasJustCause : Bool
  /-- The bare text states the request condition and permissibility of requesting
  separately. Any application without established just cause requires an
  independently qualified legal determination. -/
  qualifiedRequestExceptionDespiteNoEstablishedJustCause : Prop

def CensureExceptionActWithinSourceByCanon1335
    (c : CensureEmergencyByCanon1335p2) : Prop :=
  c.actAtIssue = .celebrateSacrament ∨ c.actAtIssue = .celebrateSacramental ∨
    c.actAtIssue = .placeGovernanceAct

def FaithfulRequestPermittedByCanon1335 (c : CensureEmergencyByCanon1335p2) : Prop :=
  CensureExceptionActWithinSourceByCanon1335 c ∧ c.currentCensureProhibitsThisAct = true ∧
    c.lataeSententiae = true ∧ c.declared = false ∧ c.requesterIsFaithful = true ∧
    c.requestHasJustCause = true

def ReviewedRequestConditionByCanon1335 (c : CensureEmergencyByCanon1335p2) : Prop :=
  c.requesterIsFaithful = true ∧ c.faithfulRequestedThisAct = true ∧
    (c.requestHasJustCause = true ∨ c.qualifiedRequestExceptionDespiteNoEstablishedJustCause)

def ProhibitionSuspendedByCanon1335p2 (c : CensureEmergencyByCanon1335p2) : Prop :=
  CensureExceptionActWithinSourceByCanon1335 c ∧ c.currentCensureProhibitsThisAct = true ∧
    ((c.faithfulToBeAssistedInDangerOfDeath = true ∧ c.thisActNecessaryToAssistThatFaithful = true) ∨
      (c.lataeSententiae = true ∧ c.declared = false ∧ ReviewedRequestConditionByCanon1335 c))

theorem canon1335p2_danger_of_death_suspends_censure_prohibition_when_act_is_necessary
    (c : CensureEmergencyByCanon1335p2)
    (act : CensureExceptionActWithinSourceByCanon1335 c)
    (prohibition : c.currentCensureProhibitsThisAct = true)
    (danger : c.faithfulToBeAssistedInDangerOfDeath = true)
    (necessary : c.thisActNecessaryToAssistThatFaithful = true) :
    ProhibitionSuspendedByCanon1335p2 c :=
  ⟨act, prohibition, Or.inl ⟨danger, necessary⟩⟩

theorem canon1335p2_undeclared_latae_censure_suspends_on_just_request
    (c : CensureEmergencyByCanon1335p2)
    (act : CensureExceptionActWithinSourceByCanon1335 c)
    (prohibition : c.currentCensureProhibitsThisAct = true)
    (latae : c.lataeSententiae = true) (undeclared : c.declared = false)
    (faithful : c.requesterIsFaithful = true)
    (requested : c.faithfulRequestedThisAct = true) (justCause : c.requestHasJustCause = true) :
    ProhibitionSuspendedByCanon1335p2 c :=
  ⟨act, prohibition, Or.inr ⟨latae, undeclared, faithful, requested, Or.inl justCause⟩⟩

theorem canon1335p2_2021_faithful_may_request_for_any_just_cause
    (c : CensureEmergencyByCanon1335p2)
    (act : CensureExceptionActWithinSourceByCanon1335 c)
    (prohibition : c.currentCensureProhibitsThisAct = true)
    (automatic : c.lataeSententiae = true)
    (undeclared : c.declared = false)
    (faithful : c.requesterIsFaithful = true)
    (justCause : c.requestHasJustCause = true) :
    FaithfulRequestPermittedByCanon1335 c :=
  ⟨act, prohibition, automatic, undeclared, faithful, justCause⟩

theorem canon1335p2_2021_unlisted_act_no_this_suspension
    (c : CensureEmergencyByCanon1335p2)
    (unlisted : ¬ CensureExceptionActWithinSourceByCanon1335 c) :
    ¬ ProhibitionSuspendedByCanon1335p2 c :=
  fun suspended => unlisted suspended.1

theorem canon1335_1983_danger_of_death_suspends_prohibition
    (c : CensureEmergencyByCanon1335p2)
    (act : CensureExceptionActWithinSourceByCanon1335 c)
    (prohibition : c.currentCensureProhibitsThisAct = true)
    (danger : c.faithfulToBeAssistedInDangerOfDeath = true)
    (necessary : c.thisActNecessaryToAssistThatFaithful = true) :
    ProhibitionSuspendedByCanon1335p2 c :=
  ⟨act, prohibition, Or.inl ⟨danger, necessary⟩⟩

theorem canon1335_1983_undeclared_automatic_censure_suspends_on_just_request
    (c : CensureEmergencyByCanon1335p2)
    (act : CensureExceptionActWithinSourceByCanon1335 c)
    (prohibition : c.currentCensureProhibitsThisAct = true)
    (automatic : c.lataeSententiae = true)
    (undeclared : c.declared = false)
    (faithful : c.requesterIsFaithful = true)
    (requested : c.faithfulRequestedThisAct = true)
    (justCause : c.requestHasJustCause = true) :
    ProhibitionSuspendedByCanon1335p2 c :=
  ⟨act, prohibition, Or.inr ⟨automatic, undeclared, faithful, requested, Or.inl justCause⟩⟩

theorem canon1335_1983_faithful_may_request_for_any_just_cause
    (c : CensureEmergencyByCanon1335p2)
    (act : CensureExceptionActWithinSourceByCanon1335 c)
    (prohibition : c.currentCensureProhibitsThisAct = true)
    (automatic : c.lataeSententiae = true)
    (undeclared : c.declared = false)
    (faithful : c.requesterIsFaithful = true)
    (justCause : c.requestHasJustCause = true) :
    FaithfulRequestPermittedByCanon1335 c :=
  ⟨act, prohibition, automatic, undeclared, faithful, justCause⟩

theorem canon1335_1983_unlisted_act_no_this_suspension
    (c : CensureEmergencyByCanon1335p2)
    (unlisted : ¬ CensureExceptionActWithinSourceByCanon1335 c) :
    ¬ ProhibitionSuspendedByCanon1335p2 c :=
  fun suspended => unlisted suspended.1

/-- Identities represent the reviewed censure and act at issue. A caller
cannot use the absence of an exception for some other act or censure as
evidence that this restriction survives the review. -/
structure CensureRestrictionIdentityByCanon1335 where
  censureIdentity : Nat
  actIdentity : Nat
  deriving DecidableEq, Repr

structure IdentifiedCensureExceptionByCanon1335 where
  restriction : CensureRestrictionIdentityByCanon1335
  facts : CensureEmergencyByCanon1335p2

def RestrictionSurvivesCanon1335Review
    (restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335) : Prop :=
  exception.restriction = restriction ∧ exception.facts.currentCensureProhibitsThisAct = true ∧
    ¬ ProhibitionSuspendedByCanon1335p2 exception.facts

theorem canon1335_established_exception_blocks_same_restriction_review
    (restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335)
    (suspended : ProhibitionSuspendedByCanon1335p2 exception.facts) :
    ¬ RestrictionSurvivesCanon1335Review restriction exception :=
  fun survives => survives.2.2 suspended

def OriginalGovernanceInvalidityReviewedByCanon1331p2i2And1335
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (actualCaseRestriction restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335) : Prop :=
  OriginalPublicEffectTriggeredByCanon1331p2 c .governanceActInvalid ∧
    exception.facts.actAtIssue = .placeGovernanceAct ∧
    (exception.facts.lataeSententiae = true ↔ c.disposition.mode = .lataeSententiae) ∧
    (exception.facts.declared = true ↔ c.disposition.declared) ∧
    actualCaseRestriction = restriction ∧
    RestrictionSurvivesCanon1335Review restriction exception

def RevisedGovernanceInvalidityReviewedByCanon1331p2i2And1335
    (c : GovernanceActCaseByCanon1331p2i2)
    (actualCaseRestriction restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335) : Prop :=
  GovernanceActInvalidByCanon1331p2i2 c ∧
    exception.facts.actAtIssue = .placeGovernanceAct ∧
    (exception.facts.lataeSententiae = true ↔ c.disposition.mode = .lataeSententiae) ∧
    (exception.facts.declared = true ↔ c.disposition.declared) ∧
    actualCaseRestriction = restriction ∧
    RestrictionSurvivesCanon1335Review restriction exception

theorem canon1331p2i2_1983_suspended_prohibition_blocks_reviewed_invalidity_ground
    (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (actualCaseRestriction restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335)
    (suspended : ProhibitionSuspendedByCanon1335p2 exception.facts) :
    ¬ OriginalGovernanceInvalidityReviewedByCanon1331p2i2And1335 c actualCaseRestriction restriction exception :=
  fun invalid => invalid.2.2.2.2.2.2.2 suspended

theorem canon1331p2i2_2021_suspended_prohibition_blocks_reviewed_invalidity_ground
    (c : GovernanceActCaseByCanon1331p2i2)
    (actualCaseRestriction restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335)
    (suspended : ProhibitionSuspendedByCanon1335p2 exception.facts) :
    ¬ RevisedGovernanceInvalidityReviewedByCanon1331p2i2And1335 c actualCaseRestriction restriction exception :=
  fun invalid => invalid.2.2.2.2.2.2.2 suspended

def OriginalInterdictProhibitionReviewedByCanon1332And1335
    (c : OriginalInterdictCaseByCanon1332)
    (act : OriginalInterdictActByCanon1332)
    (actualCaseRestriction restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335) : Prop :=
  OriginalInterdictProhibitsByCanon1332 c act ∧
    (match act with
    | .sacramentalAct .celebrateSacrament => exception.facts.actAtIssue = .celebrateSacrament
    | .sacramentalAct .celebrateSacramental => exception.facts.actAtIssue = .celebrateSacramental
    | .sacramentalAct .receiveSacrament => exception.facts.actAtIssue = .receiveSacrament
    | .sacramentalAct .receiveSacramental | .unrelatedAct =>
      exception.facts.actAtIssue = .unrelatedAct
    | .ministerialParticipation _ => exception.facts.actAtIssue = .celebrateSacrament ∨
        exception.facts.actAtIssue = .celebrateSacramental ∨
        exception.facts.actAtIssue = .unrelatedAct) ∧
    (exception.facts.declared = true ↔ c.interdictDeclared) ∧
    actualCaseRestriction = restriction ∧
    RestrictionSurvivesCanon1335Review restriction exception

def RevisedInterdictActMatchesCanon1335Classification
    (act : InterdictProhibitedActByCanon1332p1)
    (kind : CensureExceptionActByCanon1335) : Prop :=
  match act with
  | .celebrateEucharisticSacrifice | .celebrateOtherSacrament => kind = .celebrateSacrament
  | .receiveSacraments => kind = .receiveSacrament
  | .administerSacramental => kind = .celebrateSacramental
  | .performGovernanceAct => kind = .placeGovernanceAct
  | .celebrateOtherLiturgicalWorshipCeremony | .activeParticipationInPreviouslyListedCelebration =>
      kind = .celebrateSacrament ∨ kind = .celebrateSacramental ∨ kind = .unrelatedAct
  | _ => kind = .unrelatedAct

def RevisedInterdictDefaultProhibitionReviewedByCanon1332p1And1335
    (c : InterdictCaseByCanon1332)
    (act : InterdictProhibitedActByCanon1332p1)
    (actualCaseRestriction restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335) : Prop :=
  ProhibitedByInterdictByCanon1332p1 c act ∧
    RevisedInterdictActMatchesCanon1335Classification act exception.facts.actAtIssue ∧
    actualCaseRestriction = restriction ∧
    RestrictionSurvivesCanon1335Review restriction exception

theorem canon1332_1983_exception_blocks_reviewed_interdict_prohibition
    (c : OriginalInterdictCaseByCanon1332)
    (act : OriginalInterdictActByCanon1332)
    (actualCaseRestriction restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335)
    (suspended : ProhibitionSuspendedByCanon1335p2 exception.facts) :
    ¬ OriginalInterdictProhibitionReviewedByCanon1332And1335 c act actualCaseRestriction restriction exception :=
  fun prohibited => prohibited.2.2.2.2.2.2 suspended

theorem canon1332p1_2021_exception_blocks_reviewed_interdict_prohibition
    (c : InterdictCaseByCanon1332)
    (act : InterdictProhibitedActByCanon1332p1)
    (actualCaseRestriction restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335)
    (suspended : ProhibitionSuspendedByCanon1335p2 exception.facts) :
    ¬ RevisedInterdictDefaultProhibitionReviewedByCanon1332p1And1335 c act actualCaseRestriction restriction exception :=
  fun prohibited => prohibited.2.2.2.2.2 suspended

def OriginalInterdictRestraintReviewedByCanon1332And1335
    (c : OriginalInterdictCaseByCanon1332)
    (actualCaseRestriction restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335) : Prop :=
  OriginalInterdictRestraintByCanon1332 c ∧
    OriginalInterdictProhibitionReviewedByCanon1332And1335 c
      (.ministerialParticipation c.proposedMinisterialParticipation) actualCaseRestriction restriction exception

def RevisedInterdictRestraintReviewedByCanon1332p3And1335
    (c : InterdictLiturgicalActionByCanon1332p3)
    (actualCaseRestriction restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335) : Prop :=
  InterdictRestraintRequiredByCanon1332p3 c ∧
    restriction.actIdentity = c.proposedActionIdentity ∧
    RevisedInterdictActMatchesCanon1335Classification c.proposedActionKind exception.facts.actAtIssue ∧
    actualCaseRestriction = restriction ∧
    RestrictionSurvivesCanon1335Review restriction exception

theorem canon1332_1983_exception_blocks_reviewed_interdict_restraint
    (c : OriginalInterdictCaseByCanon1332)
    (actualCaseRestriction restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335)
    (suspended : ProhibitionSuspendedByCanon1335p2 exception.facts) :
    ¬ OriginalInterdictRestraintReviewedByCanon1332And1335 c actualCaseRestriction restriction exception :=
  fun restraint =>
    canon1332_1983_exception_blocks_reviewed_interdict_prohibition c
      (.ministerialParticipation c.proposedMinisterialParticipation) actualCaseRestriction restriction exception
      suspended restraint.2

theorem canon1332p3_2021_exception_blocks_reviewed_interdict_restraint
    (c : InterdictLiturgicalActionByCanon1332p3)
    (actualCaseRestriction restriction : CensureRestrictionIdentityByCanon1335)
    (exception : IdentifiedCensureExceptionByCanon1335)
    (suspended : ProhibitionSuspendedByCanon1335p2 exception.facts) :
    ¬ RevisedInterdictRestraintReviewedByCanon1332p3And1335 c actualCaseRestriction restriction exception :=
  fun restraint => restraint.2.2.2.2.2.2 suspended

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
  AdjudicativePunishmentScreenByCanon1321p2 c /\ BookVIIProcedureReady p

theorem no_penal_decision_without_book_vii_gate
    (c : OffenseAssessment) (p : BookVIIProcedureGate)
    (noProcedure : Not (BookVIIProcedureReady p)) :
    Not (PenalDecisionPermitted c p) := by
  intro decision
  exact noProcedure decision.2

/-! Each route must be considered with regard to sufficient attainment of
the three penal ends. A reviewed shortfall on one required end defeats joint
sufficiency of that route; an unreviewed end is not proof of insufficiency.
The ordinary's actual overall finding remains a separate necessary premise. -/
inductive PastoralEndAdequacyByCanon1341 where
  | sufficient | insufficient | notReviewed
  deriving DecidableEq, Repr

structure PastoralRouteReviewByCanon1341 where
  sufficientJusticeRestoration : PastoralEndAdequacyByCanon1341
  sufficientOffenderReform : PastoralEndAdequacyByCanon1341
  sufficientScandalRepair : PastoralEndAdequacyByCanon1341
  /-- Qualified aggregate finding where the route cannot adequately meet the
  required ends together even if individual end assessments are not separated. -/
  reviewedJointInsufficiency : Prop

def PastoralRouteInsufficientByCanon1341 (r : PastoralRouteReviewByCanon1341) : Prop :=
  r.sufficientJusticeRestoration = .insufficient ∨
    r.sufficientOffenderReform = .insufficient ∨
    r.sufficientScandalRepair = .insufficient ∨ r.reviewedJointInsufficiency

inductive PenalProcedurePurposeByCanon1341 where
  | imposePenalty | declarePenalty
  deriving DecidableEq, Repr

structure Canon1341VersionedReview where
  competentOrdinaryForThisCase : Prop
  ordinaryHasReachedInsufficiencyFinding : Prop
  fraternalCorrection : PastoralRouteReviewByCanon1341
  warning : PastoralRouteReviewByCanon1341
  correction : PastoralRouteReviewByCanon1341
  otherPastoralCare : PastoralRouteReviewByCanon1341
  procedureActuallyPromotedForThisCase : Prop
  selectedProcedureRoute : Option PenalProcedureRoute
  purposeOfSelectedProcedure : Option PenalProcedurePurposeByCanon1341

def OriginalProcedurePromotionConditionByCanon1341 (c : Canon1341VersionedReview) : Prop :=
  c.competentOrdinaryForThisCase ∧ c.ordinaryHasReachedInsufficiencyFinding ∧
    PastoralRouteInsufficientByCanon1341 c.fraternalCorrection ∧
    PastoralRouteInsufficientByCanon1341 c.correction ∧
    PastoralRouteInsufficientByCanon1341 c.otherPastoralCare

/-- The original directive to take care to promote the penal procedure,
subject to the source's express only-when threshold. -/
def OriginalProcedurePromotionDirectedByCanon1341 (c : Canon1341VersionedReview) : Prop :=
  OriginalProcedurePromotionConditionByCanon1341 c

def RevisedProcedurePromotionConditionByCanon1341 (c : Canon1341VersionedReview) : Prop :=
  OriginalProcedurePromotionConditionByCanon1341 c ∧
    PastoralRouteInsufficientByCanon1341 c.warning

def RevisedProcedurePromotionDutyByCanon1341 (c : Canon1341VersionedReview) : Prop :=
  RevisedProcedurePromotionConditionByCanon1341 c

def ProcedurePromotionResponseByCanon1341 (c : Canon1341VersionedReview) : Prop :=
  c.procedureActuallyPromotedForThisCase ∧
    c.selectedProcedureRoute.isSome = true ∧ c.purposeOfSelectedProcedure.isSome = true

def RevisedProcedurePromotionDutyUnfulfilledByCanon1341 (c : Canon1341VersionedReview) : Prop :=
  RevisedProcedurePromotionDutyByCanon1341 c ∧ ¬ ProcedurePromotionResponseByCanon1341 c

def OriginalProcedurePromotionConformsByCanon1341 (c : Canon1341VersionedReview) : Prop :=
  ProcedurePromotionResponseByCanon1341 c ∧ OriginalProcedurePromotionConditionByCanon1341 c

def OriginalPromotionOutsideOnlyWhenConditionByCanon1341
    (c : Canon1341VersionedReview) : Prop :=
  ProcedurePromotionResponseByCanon1341 c ∧ ¬ OriginalProcedurePromotionConditionByCanon1341 c

theorem canon1341_1983_response_without_finding_violates_only_when_condition
    (c : Canon1341VersionedReview)
    (response : ProcedurePromotionResponseByCanon1341 c)
    (noFinding : ¬ c.ordinaryHasReachedInsufficiencyFinding) :
    OriginalPromotionOutsideOnlyWhenConditionByCanon1341 c :=
  ⟨response, fun condition => noFinding condition.2.1⟩

theorem canon1341_1983_promotion_requires_reviewed_pastoral_insufficiency
    (c : Canon1341VersionedReview)
    (promotion : OriginalProcedurePromotionDirectedByCanon1341 c) :
    OriginalProcedurePromotionConditionByCanon1341 c := promotion

theorem canon1341_1983_reviewed_insufficiency_triggers_promotion_direction
    (c : Canon1341VersionedReview)
    (condition : OriginalProcedurePromotionConditionByCanon1341 c) :
    OriginalProcedurePromotionDirectedByCanon1341 c := condition

theorem canon1341_1983_no_finding_blocks_this_procedure_route
    (c : Canon1341VersionedReview)
    (noFinding : ¬ c.ordinaryHasReachedInsufficiencyFinding) :
    ¬ OriginalProcedurePromotionConditionByCanon1341 c :=
  fun promotion => noFinding promotion.2.1

theorem canon1341_1983_no_reviewed_route_insufficiency_blocks_this_direction
    (c : Canon1341VersionedReview)
    (noInsufficiency : ¬ PastoralRouteInsufficientByCanon1341 c.fraternalCorrection ∨
      ¬ PastoralRouteInsufficientByCanon1341 c.correction ∨
      ¬ PastoralRouteInsufficientByCanon1341 c.otherPastoralCare) :
    ¬ OriginalProcedurePromotionDirectedByCanon1341 c :=
  fun direction => noInsufficiency.elim (fun h => h direction.2.2.1)
    (fun rest => rest.elim (fun h => h direction.2.2.2.1) (fun h => h direction.2.2.2.2))

theorem canon1341_2021_reviewed_insufficiency_creates_promotion_duty
    (c : Canon1341VersionedReview)
    (condition : RevisedProcedurePromotionConditionByCanon1341 c) :
    RevisedProcedurePromotionDutyByCanon1341 c := condition

theorem canon1341_2021_promotion_duty_without_actual_response_is_unfulfilled
    (c : Canon1341VersionedReview)
    (duty : RevisedProcedurePromotionDutyByCanon1341 c)
    (noResponse : ¬ ProcedurePromotionResponseByCanon1341 c) :
    RevisedProcedurePromotionDutyUnfulfilledByCanon1341 c :=
  ⟨duty, noResponse⟩

theorem canon1341_2021_warning_without_reviewed_insufficiency_blocks_this_duty
    (c : Canon1341VersionedReview)
    (noInsufficiency : ¬ PastoralRouteInsufficientByCanon1341 c.warning) :
    ¬ RevisedProcedurePromotionDutyByCanon1341 c :=
  fun duty => noInsufficiency duty.2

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

/-! Original 1983 c.1399 retains its external-violation gate and requires both
special gravity and an urgent need to prevent or repair scandal. The factual
violation and both evaluative findings remain inputs. -/
structure OriginalGeneralExternalViolationByCanon1399 where
  externalViolationOfDivineOrCanonicalLaw : Bool
  violationAlreadyPenalizedByThisOrAnotherLaw : Bool
  specialGravityRequiresPunishment : Bool
  urgentNeedToPreventOrRepairScandal : Bool

def OriginalPunishableByCanon1399
    (c : OriginalGeneralExternalViolationByCanon1399) : Prop :=
  c.externalViolationOfDivineOrCanonicalLaw = true ∧
    c.violationAlreadyPenalizedByThisOrAnotherLaw = false ∧
    c.specialGravityRequiresPunishment = true ∧
    c.urgentNeedToPreventOrRepairScandal = true

theorem canon1399_1983_special_gravity_and_urgent_scandal_need_are_cumulative
    (c : OriginalGeneralExternalViolationByCanon1399)
    (external : c.externalViolationOfDivineOrCanonicalLaw = true)
    (notOtherwisePenalized : c.violationAlreadyPenalizedByThisOrAnotherLaw = false)
    (gravity : c.specialGravityRequiresPunishment = true)
    (scandal : c.urgentNeedToPreventOrRepairScandal = true) :
    OriginalPunishableByCanon1399 c :=
  ⟨external, notOtherwisePenalized, gravity, scandal⟩

theorem canon1399_1983_missing_either_condition_blocks_residual_punishment
    (c : OriginalGeneralExternalViolationByCanon1399)
    (missingGravity : c.specialGravityRequiresPunishment = false ∨
      c.urgentNeedToPreventOrRepairScandal = false) :
    ¬ OriginalPunishableByCanon1399 c := by
  intro punishable
  rcases missingGravity with noGravity | noScandal
  · exact Bool.noConfusion (noGravity.symm.trans punishable.2.2.1)
  · exact Bool.noConfusion (noScandal.symm.trans punishable.2.2.2)

/-! Original cc.1386–1389 consequence types. These prove the normative
consequence from the modeled offense condition; they do not prove the factual
or canonical inputs used to classify a case. -/
inductive OriginalSealConsequenceByCanon1386
    (facts : ConfessionalSealOffenseByCanon1386) : Prop where
  | directBreach : DirectSealViolationByCanon1386p1 facts →
      OriginalSealConsequenceByCanon1386 facts
  | indirectBreach : IndirectSealViolationByCanon1386p1 facts →
      OriginalSealConsequenceByCanon1386 facts
  | secretBreach : SecretViolationByCanon1386p2 facts →
      OriginalSealConsequenceByCanon1386 facts
  | maliciousRecording : MaliciousRecordingOrPublicationByCanon1386p3 facts →
      OriginalSealConsequenceByCanon1386 facts

theorem canon1386p1_1983_direct_violation_triggers_reserved_excommunication_route
    (facts : ConfessionalSealOffenseByCanon1386)
    (offense : DirectSealViolationByCanon1386p1 facts) :
    OriginalSealConsequenceByCanon1386 facts := .directBreach offense

theorem canon1386p1_1983_indirect_violation_has_gravity_based_penalty_route
    (facts : ConfessionalSealOffenseByCanon1386)
    (offense : IndirectSealViolationByCanon1386p1 facts) :
    OriginalSealConsequenceByCanon1386 facts := .indirectBreach offense

theorem canon1386p2_1983_interpreter_secret_breach_has_just_penalty_route
    (facts : ConfessionalSealOffenseByCanon1386)
    (offense : SecretViolationByCanon1386p2 facts) :
    OriginalSealConsequenceByCanon1386 facts := .secretBreach offense

theorem canon1386p3_1983_malicious_capture_or_publication_has_penalty_route
    (facts : ConfessionalSealOffenseByCanon1386)
    (offense : MaliciousRecordingOrPublicationByCanon1386p3 facts) :
    OriginalSealConsequenceByCanon1386 facts := .maliciousRecording offense

/-! Version-specific original 1983 mappings. These remain separate from the
registered revised-code canons whose numbers changed in the 2021 reform. -/

structure OriginalEcclesiasticalBriberyByCanon1386 where
  giftOrPromiseOffered : Bool
  recipientExercisesEcclesiasticalOffice : Bool
  purposeIsIllicitActOrOmission : Bool
  giftOrPromiseAccepted : Bool

def OriginalBriberyOfferByCanon1386 (c : OriginalEcclesiasticalBriberyByCanon1386) : Prop :=
  c.giftOrPromiseOffered = true /\
    c.recipientExercisesEcclesiasticalOffice = true /\
    c.purposeIsIllicitActOrOmission = true

def OriginalBriberyAcceptanceByCanon1386 (c : OriginalEcclesiasticalBriberyByCanon1386) : Prop :=
  c.giftOrPromiseAccepted = true /\
    c.recipientExercisesEcclesiasticalOffice = true /\
    c.purposeIsIllicitActOrOmission = true

inductive OriginalBriberyConsequenceByCanon1386
    (facts : OriginalEcclesiasticalBriberyByCanon1386) : Prop where
  | giverJustPenalty : OriginalBriberyOfferByCanon1386 facts ->
      OriginalBriberyConsequenceByCanon1386 facts
  | recipientJustPenalty : OriginalBriberyAcceptanceByCanon1386 facts ->
      OriginalBriberyConsequenceByCanon1386 facts

theorem canon1386_1983_illicit_office_gift_or_promise_has_penalty_route
    (facts : OriginalEcclesiasticalBriberyByCanon1386)
    (offense : OriginalBriberyOfferByCanon1386 facts) :
    OriginalBriberyConsequenceByCanon1386 facts := .giverJustPenalty offense

theorem canon1386_1983_acceptance_of_such_gift_or_promise_has_penalty_route
    (facts : OriginalEcclesiasticalBriberyByCanon1386)
    (offense : OriginalBriberyAcceptanceByCanon1386 facts) :
    OriginalBriberyConsequenceByCanon1386 facts := .recipientJustPenalty offense

inductive OriginalSolicitationPenaltyKindByCanon1387 where
  | suspension
  | prohibition
  | privation
  deriving DecidableEq, Repr

structure OriginalConfessionalSolicitationByCanon1387 where
  actorIsPriest : Bool
  duringOrOnOccasionOrPretextOfConfession : Bool
  solicitsPenitentToSinAgainstSixthCommandment : Bool

def OriginalSolicitationOffenseByCanon1387
    (c : OriginalConfessionalSolicitationByCanon1387) : Prop :=
  c.actorIsPriest = true /\
    c.duringOrOnOccasionOrPretextOfConfession = true /\
    c.solicitsPenitentToSinAgainstSixthCommandment = true

structure OriginalSolicitationGravityAssessmentByCanon1387 where
  selectedPenalty : OriginalSolicitationPenaltyKindByCanon1387
  selectionFollowsDelictGravity : Bool

inductive OriginalSolicitationPenaltyConsequenceByCanon1387
    (facts : OriginalConfessionalSolicitationByCanon1387) :
    OriginalSolicitationPenaltyKindByCanon1387 -> Prop where
  | byDelictGravity (kind : OriginalSolicitationPenaltyKindByCanon1387)
      (offense : OriginalSolicitationOffenseByCanon1387 facts)
      (gravitySelection : Bool) (selectionValid : gravitySelection = true) :
      OriginalSolicitationPenaltyConsequenceByCanon1387 facts kind

inductive OriginalSolicitationDismissalConsequenceByCanon1387
    (facts : OriginalConfessionalSolicitationByCanon1387) : Prop where
  | graverCaseRequiresDismissal : OriginalSolicitationOffenseByCanon1387 facts ->
      (graveCase : Bool) -> graveCase = true ->
      OriginalSolicitationDismissalConsequenceByCanon1387 facts

theorem canon1387_1983_solicitation_has_gravity_selected_penalty_route
    (facts : OriginalConfessionalSolicitationByCanon1387)
    (offense : OriginalSolicitationOffenseByCanon1387 facts)
    (assessment : OriginalSolicitationGravityAssessmentByCanon1387)
    (gravitySelection : assessment.selectionFollowsDelictGravity = true) :
    OriginalSolicitationPenaltyConsequenceByCanon1387 facts assessment.selectedPenalty :=
  .byDelictGravity assessment.selectedPenalty offense
    assessment.selectionFollowsDelictGravity gravitySelection

theorem canon1387_1983_graver_solicitation_case_requires_clerical_dismissal
    (facts : OriginalConfessionalSolicitationByCanon1387)
    (offense : OriginalSolicitationOffenseByCanon1387 facts)
    (graveCase : Bool) (grave : graveCase = true) :
    OriginalSolicitationDismissalConsequenceByCanon1387 facts :=
  .graverCaseRequiresDismissal offense graveCase grave

structure OriginalConfessionalSealOffenseByCanon1388 where
  actorIsConfessor : Bool
  directlyViolatesSacramentalSeal : Bool
  indirectlyViolatesSacramentalSeal : Bool
  isInterpreterOrCanon983p2Person : Bool
  violatesConfessionalSecret : Bool

def OriginalDirectSealViolationByCanon1388p1
    (c : OriginalConfessionalSealOffenseByCanon1388) : Prop :=
  c.actorIsConfessor = true /\ c.directlyViolatesSacramentalSeal = true

def OriginalIndirectSealViolationByCanon1388p1
    (c : OriginalConfessionalSealOffenseByCanon1388) : Prop :=
  c.actorIsConfessor = true /\ c.indirectlyViolatesSacramentalSeal = true

def OriginalSecretViolationByCanon1388p2
    (c : OriginalConfessionalSealOffenseByCanon1388) : Prop :=
  c.isInterpreterOrCanon983p2Person = true /\ c.violatesConfessionalSecret = true

inductive OriginalSealPenaltyKindByCanon1388p1 where
  | lataeSententiaeExcommunicationReservedToApostolicSee
  | gravityBasedPenalty
  deriving DecidableEq, Repr

inductive OriginalSealConsequenceByCanon1388p1
    (facts : OriginalConfessionalSealOffenseByCanon1388) :
    OriginalSealPenaltyKindByCanon1388p1 -> Prop where
  | directViolationIncursReservedExcommunication :
      OriginalDirectSealViolationByCanon1388p1 facts ->
      OriginalSealConsequenceByCanon1388p1 facts
        .lataeSententiaeExcommunicationReservedToApostolicSee
  | indirectViolationPunishedByGravity :
      OriginalIndirectSealViolationByCanon1388p1 facts ->
      (gravityAssessment : Bool) -> gravityAssessment = true ->
      OriginalSealConsequenceByCanon1388p1 facts .gravityBasedPenalty

theorem canon1388p1_1983_direct_seal_violation_has_reserved_excommunication_route
    (facts : OriginalConfessionalSealOffenseByCanon1388)
    (offense : OriginalDirectSealViolationByCanon1388p1 facts) :
    OriginalSealConsequenceByCanon1388p1 facts
      .lataeSententiaeExcommunicationReservedToApostolicSee :=
  .directViolationIncursReservedExcommunication offense

theorem canon1388p1_1983_indirect_seal_violation_has_gravity_based_penalty_route
    (facts : OriginalConfessionalSealOffenseByCanon1388)
    (offense : OriginalIndirectSealViolationByCanon1388p1 facts)
    (gravityAssessment : Bool) (gravity : gravityAssessment = true) :
    OriginalSealConsequenceByCanon1388p1 facts .gravityBasedPenalty :=
  .indirectViolationPunishedByGravity offense gravityAssessment gravity

inductive OriginalSecretViolationPenaltyKindByCanon1388p2 where
  | otherJustPenalty
  | excommunication
  deriving DecidableEq, Repr

inductive OriginalSecretViolationConsequenceByCanon1388p2
    (facts : OriginalConfessionalSealOffenseByCanon1388) :
    OriginalSecretViolationPenaltyKindByCanon1388p2 -> Prop where
  | otherJustPenalty : OriginalSecretViolationByCanon1388p2 facts ->
      OriginalSecretViolationConsequenceByCanon1388p2 facts .otherJustPenalty
  | excommunicationNotExcluded : OriginalSecretViolationByCanon1388p2 facts ->
      OriginalSecretViolationConsequenceByCanon1388p2 facts .excommunication

theorem canon1388p2_1983_secret_violation_has_just_penalty_route
    (facts : OriginalConfessionalSealOffenseByCanon1388)
    (offense : OriginalSecretViolationByCanon1388p2 facts) :
    OriginalSecretViolationConsequenceByCanon1388p2 facts .otherJustPenalty := .otherJustPenalty offense

theorem canon1388p2_1983_secret_violation_allows_excommunication_or_other_just_penalty
    (facts : OriginalConfessionalSealOffenseByCanon1388)
    (offense : OriginalSecretViolationByCanon1388p2 facts) :
    OriginalSecretViolationConsequenceByCanon1388p2 facts .excommunication :=
  .excommunicationNotExcluded offense

structure OriginalClericalCommerceByCanon1392 where
  actorIsClericOrReligious : Bool
  engagesInTradeOrCommerce : Bool
  contraryToCanonicalPrescriptions : Bool

def OriginalCommerceOffenseByCanon1392 (c : OriginalClericalCommerceByCanon1392) : Prop :=
  c.actorIsClericOrReligious = true /\ c.engagesInTradeOrCommerce = true /\
    c.contraryToCanonicalPrescriptions = true

inductive OriginalCommerceConsequenceByCanon1392
    (facts : OriginalClericalCommerceByCanon1392) : Prop where
  | penaltyAccordingToDelictGravity : OriginalCommerceOffenseByCanon1392 facts ->
      (gravityAssessment : Bool) -> gravityAssessment = true ->
      OriginalCommerceConsequenceByCanon1392 facts

theorem canon1392_1983_prohibited_clerical_commerce_has_gravity_based_penalty_route
    (facts : OriginalClericalCommerceByCanon1392)
    (offense : OriginalCommerceOffenseByCanon1392 facts)
    (gravityAssessment : Bool) (gravity : gravityAssessment = true) :
    OriginalCommerceConsequenceByCanon1392 facts :=
  .penaltyAccordingToDelictGravity offense gravityAssessment gravity

inductive OriginalConsecrationConsequenceByCanon1387
    (facts : EpiscopalConsecrationOffenseByCanon1387) : Prop where
  | bothParticipants : ReservedPenaltyTriggerByCanon1387 facts →
      OriginalConsecrationConsequenceByCanon1387 facts

theorem canon1387_1983_unmandated_consecration_triggers_penalty_for_both
    (facts : EpiscopalConsecrationOffenseByCanon1387)
    (offense : ReservedPenaltyTriggerByCanon1387 facts) :
    OriginalConsecrationConsequenceByCanon1387 facts := .bothParticipants offense

inductive OriginalOrdinationConsequenceByCanon1388p1
    (facts : OrdinationJurisdictionOffenseByCanon1388) : Prop where
  | bishopProhibitionAndRecipientSuspension :
      BishopOrdinationViolationByCanon1388p1 facts →
      OriginalOrdinationConsequenceByCanon1388p1 facts

inductive OriginalCandidateConsequenceByCanon1388p2
    (facts : OrdinationJurisdictionOffenseByCanon1388) : Prop where
  | concealmentSuspension : CandidateConcealmentViolationByCanon1388p2 facts →
      OriginalCandidateConsequenceByCanon1388p2 facts

theorem canon1388p1_1983_unlicensed_ordaining_triggers_both_stated_consequences
    (facts : OrdinationJurisdictionOffenseByCanon1388)
    (offense : BishopOrdinationViolationByCanon1388p1 facts) :
    OriginalOrdinationConsequenceByCanon1388p1 facts := .bishopProhibitionAndRecipientSuspension offense

theorem canon1388p2_1983_voluntary_concealment_triggers_received_order_suspension
    (facts : OrdinationJurisdictionOffenseByCanon1388)
    (offense : CandidateConcealmentViolationByCanon1388p2 facts) :
    OriginalCandidateConsequenceByCanon1388p2 facts := .concealmentSuspension offense

structure OriginalPowerAbuseByCanon1389p1 where
  ecclesiasticalPowerOrOfficeAbused : Bool
  abuseAlreadyPenalizedByLawOrPrecept : Bool
  gravityAssessmentSupportsPenalty : Bool
  officeDeprivationSelected : Bool

def OriginalAdditionalPenaltyAvailableByCanon1389p1
    (c : OriginalPowerAbuseByCanon1389p1) : Prop :=
  c.ecclesiasticalPowerOrOfficeAbused = true /\
    c.abuseAlreadyPenalizedByLawOrPrecept = false /\
    c.gravityAssessmentSupportsPenalty = true

def OriginalOfficeDeprivationAvailableByCanon1389p1
    (c : OriginalPowerAbuseByCanon1389p1) : Prop :=
  OriginalAdditionalPenaltyAvailableByCanon1389p1 c /\ c.officeDeprivationSelected = true

theorem canon1389p1_1983_unprovided_power_abuse_allows_gravity_based_penalty
    (c : OriginalPowerAbuseByCanon1389p1)
    (abuse : c.ecclesiasticalPowerOrOfficeAbused = true)
    (notAlreadyPenalized : c.abuseAlreadyPenalizedByLawOrPrecept = false)
    (gravity : c.gravityAssessmentSupportsPenalty = true) :
    OriginalAdditionalPenaltyAvailableByCanon1389p1 c :=
  ⟨abuse, notAlreadyPenalized, gravity⟩

theorem canon1389p1_1983_office_deprivation_is_within_available_penalties
    (c : OriginalPowerAbuseByCanon1389p1)
    (available : OriginalAdditionalPenaltyAvailableByCanon1389p1 c)
    (selected : c.officeDeprivationSelected = true) :
    OriginalOfficeDeprivationAvailableByCanon1389p1 c := ⟨available, selected⟩

structure OriginalCulpableNegligenceByCanon1389p2 where
  culpablyNegligent : Bool
  ecclesiasticalActOrOmission : Bool
  illegitimate : Bool
  causesAnotherDamage : Bool

def OriginalJustPenaltyRequiredByCanon1389p2
    (c : OriginalCulpableNegligenceByCanon1389p2) : Prop :=
  c.culpablyNegligent = true /\ c.ecclesiasticalActOrOmission = true /\
    c.illegitimate = true /\ c.causesAnotherDamage = true

theorem canon1389p2_1983_negligent_illicit_harmful_act_requires_just_penalty
    (c : OriginalCulpableNegligenceByCanon1389p2)
    (negligent : c.culpablyNegligent = true)
    (ecclesialAct : c.ecclesiasticalActOrOmission = true)
    (illicit : c.illegitimate = true)
    (harm : c.causesAnotherDamage = true) :
    OriginalJustPenaltyRequiredByCanon1389p2 c :=
  ⟨negligent, ecclesialAct, illicit, harm⟩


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

/-! The revised c.1311 §2 imposes requirements on a person who leads the
Church. These constructors produce requirements, not findings that the leader
has carried them out. The response fields below are evidence/classification
inputs; in particular, `accordingToLaw` is not inferred from necessity. -/

inductive Canon1311p2PastoralMeans where
  | charity | exampleOfLife | counsel | exhortation
  deriving DecidableEq

inductive Canon1311p2Requirement where
  | safeguardCommunity | promoteCommunity
  | safeguardFaithful (faithful : SubjectId)
  | promoteFaithful (faithful : SubjectId)
  | useMeans (means : Canon1311p2PastoralMeans)
  | applyNecessaryPenalty (incident : Nat)

structure Canon1311p2Charge where
  leadsChurch : Prop
  faithfulInCare : SubjectId → Prop
  penalIncidentWithinCharge : Nat → Prop
  penaltyNecessaryForIncident : Nat → Prop

inductive RequiredByCanon1311p2 (c : Canon1311p2Charge) :
    Canon1311p2Requirement → Prop where
  | safeguardCommunity : c.leadsChurch → RequiredByCanon1311p2 c .safeguardCommunity
  | promoteCommunity : c.leadsChurch → RequiredByCanon1311p2 c .promoteCommunity
  | safeguardFaithful (faithful : SubjectId) :
      c.leadsChurch → c.faithfulInCare faithful →
        RequiredByCanon1311p2 c (.safeguardFaithful faithful)
  | promoteFaithful (faithful : SubjectId) :
      c.leadsChurch → c.faithfulInCare faithful →
        RequiredByCanon1311p2 c (.promoteFaithful faithful)
  | useMeans (means : Canon1311p2PastoralMeans) :
      c.leadsChurch → RequiredByCanon1311p2 c (.useMeans means)
  | applyNecessaryPenalty (incident : Nat) :
      c.leadsChurch → c.penalIncidentWithinCharge incident → c.penaltyNecessaryForIncident incident →
        RequiredByCanon1311p2 c (.applyNecessaryPenalty incident)

structure Canon1311p2PenaltyResponse where
  penaltyImposed : Prop
  penaltyDeclared : Prop
  accordingToLaw : Prop
  canonicalEquity : Prop
  restitutionOfJusticeInView : Prop
  reformOfOffenderInView : Prop
  repairOfScandalInView : Prop

/-- The pastoral-means obligation is a charge-level obligation; it does not
demand that every one of the means be exercised in every distinct case.
Penal incidents in the charge are separately indexed. -/
structure Canon1311p2Response where
  safeguardedCommunity : Prop
  promotedCommunity : Prop
  safeguardedFaithful : SubjectId → Prop
  promotedFaithful : SubjectId → Prop
  usedMeansInGovernanceOfCharge : Canon1311p2PastoralMeans → Prop
  penaltyResponseForIncident : Nat → Canon1311p2PenaltyResponse

def Canon1311p2PenaltyObserved (r : Canon1311p2PenaltyResponse) : Prop :=
  (r.penaltyImposed ∨ r.penaltyDeclared) ∧ r.accordingToLaw ∧
    r.canonicalEquity ∧ r.restitutionOfJusticeInView ∧
    r.reformOfOffenderInView ∧ r.repairOfScandalInView

def Canon1311p2RequirementFulfilled (r : Canon1311p2Response) :
    Canon1311p2Requirement → Prop
  | .safeguardCommunity => r.safeguardedCommunity
  | .promoteCommunity => r.promotedCommunity
  | .safeguardFaithful faithful => r.safeguardedFaithful faithful
  | .promoteFaithful faithful => r.promotedFaithful faithful
  | .useMeans means => r.usedMeansInGovernanceOfCharge means
  | .applyNecessaryPenalty incident =>
      Canon1311p2PenaltyObserved (r.penaltyResponseForIncident incident)

def ConformsToCanon1311p2 (c : Canon1311p2Charge)
    (r : Canon1311p2Response) : Prop :=
  (∀ requirement, RequiredByCanon1311p2 c requirement →
    Canon1311p2RequirementFulfilled r requirement) ∧
  (c.leadsChurch → ∀ incident, c.penalIncidentWithinCharge incident →
    (let response := r.penaltyResponseForIncident incident
     (response.penaltyImposed ∨ response.penaltyDeclared) →
       response.accordingToLaw ∧ response.canonicalEquity ∧
         response.restitutionOfJusticeInView ∧ response.reformOfOffenderInView ∧
         response.repairOfScandalInView))

theorem canon1311p2_leader_has_community_individual_and_pastoral_duties
    (c : Canon1311p2Charge) (leader : c.leadsChurch) :
    RequiredByCanon1311p2 c .safeguardCommunity ∧
    RequiredByCanon1311p2 c .promoteCommunity ∧
    (∀ faithful, c.faithfulInCare faithful →
      RequiredByCanon1311p2 c (.safeguardFaithful faithful) ∧
      RequiredByCanon1311p2 c (.promoteFaithful faithful)) ∧
    (∀ means, RequiredByCanon1311p2 c (.useMeans means)) := by
  refine ⟨.safeguardCommunity leader, .promoteCommunity leader, ?_, ?_⟩
  · intro faithful member
    exact ⟨.safeguardFaithful faithful leader member,
      .promoteFaithful faithful leader member⟩
  · intro means
    exact .useMeans means leader

theorem canon1311p2_necessity_adds_penalty_requirement
    (c : Canon1311p2Charge) (incident : Nat) (leader : c.leadsChurch)
    (within : c.penalIncidentWithinCharge incident)
    (necessary : c.penaltyNecessaryForIncident incident) :
    RequiredByCanon1311p2 c (.applyNecessaryPenalty incident) :=
  .applyNecessaryPenalty incident leader within necessary

theorem canon1311p2_no_necessity_gives_no_penalty_requirement
    (c : Canon1311p2Charge) (incident : Nat)
    (notNecessary : ¬ c.penaltyNecessaryForIncident incident) :
    ¬ RequiredByCanon1311p2 c (.applyNecessaryPenalty incident) := by
  intro requirement
  cases requirement with
  | applyNecessaryPenalty => rename_i _ _ necessary; exact notNecessary necessary

theorem canon1311p2_necessary_penalty_response_requires_law_equity_and_ends
    (c : Canon1311p2Charge) (r : Canon1311p2Response) (incident : Nat)
    (leader : c.leadsChurch) (within : c.penalIncidentWithinCharge incident)
    (necessary : c.penaltyNecessaryForIncident incident)
    (conforms : ConformsToCanon1311p2 c r) :
    Canon1311p2PenaltyObserved (r.penaltyResponseForIncident incident) :=
  conforms.1 (.applyNecessaryPenalty incident) (.applyNecessaryPenalty incident leader within necessary)

theorem canon1311p2_unlawful_penalty_response_cannot_conform
    (c : Canon1311p2Charge) (r : Canon1311p2Response) (incident : Nat)
    (leader : c.leadsChurch) (within : c.penalIncidentWithinCharge incident)
    (applied : (r.penaltyResponseForIncident incident).penaltyImposed ∨
      (r.penaltyResponseForIncident incident).penaltyDeclared)
    (notAccordingToLaw : ¬ (r.penaltyResponseForIncident incident).accordingToLaw) :
    ¬ ConformsToCanon1311p2 c r :=
  fun conforms => notAccordingToLaw (conforms.2 leader incident within applied).1

theorem canon1311p2_outside_charge_incident_no_this_penalty_requirement
    (c : Canon1311p2Charge) (incident : Nat)
    (outside : ¬ c.penalIncidentWithinCharge incident) :
    ¬ RequiredByCanon1311p2 c (.applyNecessaryPenalty incident) := by
  intro requirement
  cases requirement with
  | applyNecessaryPenalty => rename_i _ within _; exact outside within

theorem canon1311p2_nonleader_has_no_local_requirements
    (c : Canon1311p2Charge) (r : Canon1311p2Response)
    (notLeader : ¬ c.leadsChurch) :
    ConformsToCanon1311p2 c r := by
  constructor
  · intro requirement required
    cases required with
    | safeguardCommunity leader | promoteCommunity leader => exact False.elim (notLeader leader)
    | safeguardFaithful _ leader _ | promoteFaithful _ leader _ =>
      exact False.elim (notLeader leader)
    | useMeans _ leader => exact False.elim (notLeader leader)
    | applyNecessaryPenalty _ leader _ _ => exact False.elim (notLeader leader)
  · intro leader
    exact False.elim (notLeader leader)

inductive SuspensionEffectByCanon1333p1 where
  | orderPowerActs
  | governancePowerActs
  | exerciseOfficeAttachedRight
  | exerciseOfficeAttachedFunctionOrDuty
  deriving DecidableEq, Repr

inductive SuspensionActScopeByCanon1333p1 where
  | allActs
  | particularActs (specified : Nat → Prop)
  | outsideSpecifiedScope
  | notReviewed

/-- Numerical identifiers distinguish individual acts only; they do not
encode their legal classification or gravity. -/
def SuspensionActIncludedByCanon1333p1 (scope : SuspensionActScopeByCanon1333p1)
    (actIdentity : Nat) : Prop :=
  match scope with
  | .allActs => True
  | .particularActs specified => specified actIdentity
  | .outsideSpecifiedScope | .notReviewed => False

structure SuspensionScopeByCanon1333p1 where
  orderPowerActsScope : SuspensionActScopeByCanon1333p1
  governancePowerActsScope : SuspensionActScopeByCanon1333p1
  officeAttachedRightsScope : SuspensionActScopeByCanon1333p1
  officeAttachedFunctionsOrDutiesScope : SuspensionActScopeByCanon1333p1

def SuspensionEffectSpecifiedByCanon1333p1
    (c : SuspensionScopeByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat) : Prop :=
  match effect with
  | .orderPowerActs => SuspensionActIncludedByCanon1333p1 c.orderPowerActsScope actIdentity
  | .governancePowerActs => SuspensionActIncludedByCanon1333p1 c.governancePowerActsScope actIdentity
  | .exerciseOfficeAttachedRight => SuspensionActIncludedByCanon1333p1 c.officeAttachedRightsScope actIdentity
  | .exerciseOfficeAttachedFunctionOrDuty => SuspensionActIncludedByCanon1333p1 c.officeAttachedFunctionsOrDutiesScope actIdentity

def UndeterminedAutomaticSuspensionFullScopeByCanon1334p2 : SuspensionScopeByCanon1333p1 :=
  ⟨.allActs, .allActs, .allActs, .allActs⟩

def OriginalUndeterminedSuspensionEffectByCanon1334p2
    (r : AutomaticSuspensionRuleByCanon1334p2)
    (effect : SuspensionEffectByCanon1333p1) : Prop :=
  UndeterminedAutomaticSuspensionByCanon1334p2 r ∧
    ∀ actIdentity, SuspensionEffectSpecifiedByCanon1333p1
      UndeterminedAutomaticSuspensionFullScopeByCanon1334p2 effect actIdentity

theorem canon1334p2_1983_unrestricted_automatic_suspension_has_each_c1333p1_effect
    (r : AutomaticSuspensionRuleByCanon1334p2)
    (automatic : UndeterminedAutomaticSuspensionByCanon1334p2 r)
    (effect : SuspensionEffectByCanon1333p1) :
    OriginalUndeterminedSuspensionEffectByCanon1334p2 r effect := by
  refine ⟨automatic, ?_⟩
  intro actIdentity
  cases effect <;> trivial

theorem canon1334p2_1983_proposal_alone_has_no_constituted_penalty_effects
    (r : AutomaticSuspensionRuleByCanon1334p2)
    (effect : SuspensionEffectByCanon1333p1)
    (notConstituted : r.suspensionActuallyConstituted ≠ true) :
    ¬ OriginalUndeterminedSuspensionEffectByCanon1334p2 r effect :=
  fun applies => notConstituted applies.1.2

def RevisedUndeterminedSuspensionEffectByCanon1334p2
    (r : AutomaticSuspensionRuleByCanon1334p2)
    (effect : SuspensionEffectByCanon1333p1) : Prop :=
  UndeterminedAutomaticSuspensionByCanon1334p2 r ∧
    ∀ actIdentity, SuspensionEffectSpecifiedByCanon1333p1
      UndeterminedAutomaticSuspensionFullScopeByCanon1334p2 effect actIdentity

theorem canon1334p2_2021_law_may_establish_unrestricted_automatic_suspension
    (r : AutomaticSuspensionRuleByCanon1334p2)
    (law : r.instrumentAtIssue = .law)
    (automatic : r.lataeSententiae = true)
    (undetermined : r.noAddedDetermination = true)
    (unlimited : r.noAddedLimitation = true) :
    MayConstituteUndeterminedAutomaticSuspensionByCanon1334p2 r :=
  ⟨law, automatic, undetermined, unlimited⟩

theorem canon1334p2_2021_unrestricted_automatic_suspension_has_each_c1333p1_effect
    (r : AutomaticSuspensionRuleByCanon1334p2)
    (automatic : UndeterminedAutomaticSuspensionByCanon1334p2 r)
    (effect : SuspensionEffectByCanon1333p1) :
    RevisedUndeterminedSuspensionEffectByCanon1334p2 r effect := by
  refine ⟨automatic, ?_⟩
  intro actIdentity
  cases effect <;> trivial

structure SuspensionCaseByCanon1333p1 where
  currentlyBoundBySuspension : Prop
  scope : SuspensionScopeByCanon1333p1

def SuspensionProhibitsByCanon1333p1
    (c : SuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat) : Prop :=
  c.currentlyBoundBySuspension ∧ SuspensionEffectSpecifiedByCanon1333p1 c.scope effect actIdentity

theorem canon1333p1_2021_currently_suspended_person_prohibited_for_specified_scope
    (c : SuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat)
    (bound : c.currentlyBoundBySuspension)
    (specified : SuspensionEffectSpecifiedByCanon1333p1 c.scope effect actIdentity) :
    SuspensionProhibitsByCanon1333p1 c effect actIdentity :=
  ⟨bound, specified⟩

theorem canon1333p1_2021_no_current_suspension_no_local_prohibition
    (c : SuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat)
    (notBound : ¬ c.currentlyBoundBySuspension) :
    ¬ SuspensionProhibitsByCanon1333p1 c effect actIdentity := by
  intro prohibited
  exact notBound prohibited.1

theorem canon1333p1_suspension_prohibits_specified_order_acts
    (c : SuspensionCaseByCanon1333p1) (actIdentity : Nat)
    (bound : c.currentlyBoundBySuspension)
    (specified : SuspensionActIncludedByCanon1333p1 c.scope.orderPowerActsScope actIdentity) :
    SuspensionProhibitsByCanon1333p1 c .orderPowerActs actIdentity :=
  ⟨bound, specified⟩

theorem canon1333p1i1_2021_unselected_order_act_no_prohibition_under_this_scope
    (c : SuspensionCaseByCanon1333p1) (actIdentity : Nat)
    (unselected : ¬ SuspensionActIncludedByCanon1333p1 c.scope.orderPowerActsScope actIdentity) :
    ¬ SuspensionProhibitsByCanon1333p1 c .orderPowerActs actIdentity := by
  intro prohibited
  exact unselected prohibited.2

theorem canon1333p1_suspension_prohibits_specified_governance_acts
    (c : SuspensionCaseByCanon1333p1) (actIdentity : Nat)
    (bound : c.currentlyBoundBySuspension)
    (specified : SuspensionActIncludedByCanon1333p1 c.scope.governancePowerActsScope actIdentity) :
    SuspensionProhibitsByCanon1333p1 c .governancePowerActs actIdentity :=
  ⟨bound, specified⟩

theorem canon1333p1i2_2021_unselected_governance_act_no_prohibition_under_this_scope
    (c : SuspensionCaseByCanon1333p1) (actIdentity : Nat)
    (unselected : ¬ SuspensionActIncludedByCanon1333p1 c.scope.governancePowerActsScope actIdentity) :
    ¬ SuspensionProhibitsByCanon1333p1 c .governancePowerActs actIdentity := by
  intro prohibited
  exact unselected prohibited.2

def OfficeAttachedRightOrFunctionExerciseByCanon1333p1i3
    (effect : SuspensionEffectByCanon1333p1) : Prop :=
  effect = .exerciseOfficeAttachedRight ∨ effect = .exerciseOfficeAttachedFunctionOrDuty

theorem canon1333p1_suspension_prohibits_specified_office_rights_or_duties
    (c : SuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat)
    (bound : c.currentlyBoundBySuspension)
    (_officeExercise : OfficeAttachedRightOrFunctionExerciseByCanon1333p1i3 effect)
    (specified : SuspensionEffectSpecifiedByCanon1333p1 c.scope effect actIdentity) :
    SuspensionProhibitsByCanon1333p1 c effect actIdentity :=
  ⟨bound, specified⟩

theorem canon1333p1i3_2021_unselected_office_attached_exercise_no_scope_prohibition
    (c : SuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1)
    (actIdentity : Nat)
    (_officeExercise : OfficeAttachedRightOrFunctionExerciseByCanon1333p1i3 effect)
    (unselected : ¬ SuspensionEffectSpecifiedByCanon1333p1 c.scope effect actIdentity) :
    ¬ SuspensionProhibitsByCanon1333p1 c effect actIdentity := by
  intro prohibited
  exact unselected prohibited.2

/-! Original c.1333 restricts suspension to clerics and lists three kinds of
acts or office effects. The later invalidity condition, three exclusions,
and restitution rule are represented independently. -/
structure OriginalSuspensionCaseByCanon1333p1 where
  targetIsCleric : Bool
  currentlyBoundBySuspension : Prop
  scope : SuspensionScopeByCanon1333p1

def OriginalSuspensionTargetCoveredByCanon1333p1 (c : OriginalSuspensionCaseByCanon1333p1) : Prop :=
  c.targetIsCleric = true

def OriginalSuspensionProhibitsByCanon1333p1
    (c : OriginalSuspensionCaseByCanon1333p1)
    (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat) : Prop :=
  OriginalSuspensionTargetCoveredByCanon1333p1 c ∧ c.currentlyBoundBySuspension ∧
    SuspensionEffectSpecifiedByCanon1333p1 c.scope effect actIdentity

theorem canon1333p1_1983_suspension_only_affects_clerics
    (c : OriginalSuspensionCaseByCanon1333p1)
    (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat)
    (prohibited : OriginalSuspensionProhibitsByCanon1333p1 c effect actIdentity) :
    c.targetIsCleric = true := prohibited.1

theorem canon1333p1_1983_currently_suspended_cleric_prohibited_for_specified_scope
    (c : OriginalSuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat)
    (cleric : c.targetIsCleric = true)
    (bound : c.currentlyBoundBySuspension)
    (specified : SuspensionEffectSpecifiedByCanon1333p1 c.scope effect actIdentity) :
    OriginalSuspensionProhibitsByCanon1333p1 c effect actIdentity :=
  ⟨cleric, bound, specified⟩

theorem canon1333p1_1983_no_current_suspension_no_local_prohibition
    (c : OriginalSuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat)
    (notBound : ¬ c.currentlyBoundBySuspension) :
    ¬ OriginalSuspensionProhibitsByCanon1333p1 c effect actIdentity := by
  intro prohibited
  exact notBound prohibited.2.1

theorem canon1333p1i1_1983_specified_order_acts_prohibited
    (c : OriginalSuspensionCaseByCanon1333p1) (actIdentity : Nat)
    (cleric : c.targetIsCleric = true)
    (bound : c.currentlyBoundBySuspension)
    (specified : SuspensionActIncludedByCanon1333p1 c.scope.orderPowerActsScope actIdentity) :
    OriginalSuspensionProhibitsByCanon1333p1 c .orderPowerActs actIdentity :=
  ⟨cleric, bound, specified⟩

theorem canon1333p1i1_1983_unselected_order_act_no_prohibition_under_this_scope
    (c : OriginalSuspensionCaseByCanon1333p1) (actIdentity : Nat)
    (unselected : ¬ SuspensionActIncludedByCanon1333p1 c.scope.orderPowerActsScope actIdentity) :
    ¬ OriginalSuspensionProhibitsByCanon1333p1 c .orderPowerActs actIdentity := by
  intro prohibited
  exact unselected prohibited.2.2

theorem canon1333p1i2_1983_specified_governance_acts_prohibited
    (c : OriginalSuspensionCaseByCanon1333p1) (actIdentity : Nat)
    (cleric : c.targetIsCleric = true)
    (bound : c.currentlyBoundBySuspension)
    (specified : SuspensionActIncludedByCanon1333p1 c.scope.governancePowerActsScope actIdentity) :
    OriginalSuspensionProhibitsByCanon1333p1 c .governancePowerActs actIdentity :=
  ⟨cleric, bound, specified⟩

theorem canon1333p1i2_1983_unselected_governance_act_no_prohibition_under_this_scope
    (c : OriginalSuspensionCaseByCanon1333p1) (actIdentity : Nat)
    (unselected : ¬ SuspensionActIncludedByCanon1333p1 c.scope.governancePowerActsScope actIdentity) :
    ¬ OriginalSuspensionProhibitsByCanon1333p1 c .governancePowerActs actIdentity := by
  intro prohibited
  exact unselected prohibited.2.2

theorem canon1333p1i3_1983_specified_office_right_or_duty_prohibited
    (c : OriginalSuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1)
    (actIdentity : Nat)
    (cleric : c.targetIsCleric = true)
    (bound : c.currentlyBoundBySuspension)
    (_officeExercise : OfficeAttachedRightOrFunctionExerciseByCanon1333p1i3 effect)
    (specified : SuspensionEffectSpecifiedByCanon1333p1 c.scope effect actIdentity) :
    OriginalSuspensionProhibitsByCanon1333p1 c effect actIdentity :=
  ⟨cleric, bound, specified⟩

theorem canon1333p1i3_1983_unselected_office_attached_exercise_no_scope_prohibition
    (c : OriginalSuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1)
    (actIdentity : Nat)
    (_officeExercise : OfficeAttachedRightOrFunctionExerciseByCanon1333p1i3 effect)
    (unselected : ¬ SuspensionEffectSpecifiedByCanon1333p1 c.scope effect actIdentity) :
    ¬ OriginalSuspensionProhibitsByCanon1333p1 c effect actIdentity := by
  intro prohibited
  exact unselected prohibited.2.2

inductive SuspensionValidityRuleSourceByCanon1333p2 where
  | law
  | precept
  | otherOrUnreviewed
  deriving DecidableEq

def SuspensionValidityRestrictionMayBeSpecifiedByCanon1333p2
    (source : SuspensionValidityRuleSourceByCanon1333p2) : Prop :=
  source = .law ∨ source = .precept

inductive SuspensionDecisionKindByCanon1333p2 where
  | condemnatorySentence
  | declaratorySentence
  | condemnatoryDecree
  | declaratoryDecree
  | otherOrUnreviewed
  deriving DecidableEq

inductive SuspensionDecisionEffectEventByCanon1333p2 where
  | sentencePublished (decisionIdentity position : Nat)
  | entrustedDecreeExecutedByAuthorizedExecutor (decisionIdentity position : Nat)
  | directDecreeMadeKnownToAddresseeByIssuerAuthority (decisionIdentity position : Nat)
  | unreviewed
  deriving DecidableEq, Repr

structure SuspensionGovernanceValidityCaseByCanon1333p2 where
  currentlyBoundBySuspension : Prop
  ruleSource : SuspensionValidityRuleSourceByCanon1333p2
  applicableSpecialRuleRestrictsThisGovernanceAct : Prop
  governanceActAtIssue : Prop
  decisionKind : SuspensionDecisionKindByCanon1333p2
  decisionActuallyIssued : Prop
  decisionIdentity : Nat
  decisionPosition : Nat
  governanceActPosition : Nat
  decreeExecutionEntrusted : Option Bool
  decisionEffectEvent : SuspensionDecisionEffectEventByCanon1333p2

/-- C.1614 distinguishes the publication from an issued sentence. C.54 §1
distinguishes the effect of an entrusted decree through actual execution
from direct authorized notification. These are identified event facts supplied
by the caller; survival of other legal limits such as appeal remains separate. -/
def SuspensionDecisionEffectEstablishedByCanon1333p2
    (c : SuspensionGovernanceValidityCaseByCanon1333p2) : Prop :=
  match c.decisionEffectEvent with
  | .sentencePublished identity position =>
      (c.decisionKind = .condemnatorySentence ∨ c.decisionKind = .declaratorySentence) ∧
        identity = c.decisionIdentity ∧ c.decisionPosition ≤ position ∧
        position ≤ c.governanceActPosition
  | .entrustedDecreeExecutedByAuthorizedExecutor identity position =>
      (c.decisionKind = .condemnatoryDecree ∨ c.decisionKind = .declaratoryDecree) ∧
        c.decreeExecutionEntrusted = some true ∧
        identity = c.decisionIdentity ∧ c.decisionPosition ≤ position ∧
        position ≤ c.governanceActPosition
  | .directDecreeMadeKnownToAddresseeByIssuerAuthority identity position =>
      (c.decisionKind = .condemnatoryDecree ∨ c.decisionKind = .declaratoryDecree) ∧
        c.decreeExecutionEntrusted = some false ∧
        identity = c.decisionIdentity ∧ c.decisionPosition ≤ position ∧
        position ≤ c.governanceActPosition
  | .unreviewed => False

def SuspensionValidityRestrictionCaseByCanon1333p2
    (c : SuspensionGovernanceValidityCaseByCanon1333p2) : Prop :=
  c.currentlyBoundBySuspension ∧
    SuspensionValidityRestrictionMayBeSpecifiedByCanon1333p2 c.ruleSource ∧
    c.applicableSpecialRuleRestrictsThisGovernanceAct ∧ c.governanceActAtIssue ∧
    c.decisionActuallyIssued ∧ c.decisionPosition < c.governanceActPosition ∧
    SuspensionDecisionEffectEstablishedByCanon1333p2 c

structure OriginalSuspensionGovernanceValidityCaseByCanon1333p2 where
  facts : SuspensionGovernanceValidityCaseByCanon1333p2
  targetIsCleric : Prop
  decisionImposesOrDeclaresThisSuspension : Prop

def OriginalCannotValidlyPlaceGovernanceActByCanon1333p2
    (c : OriginalSuspensionGovernanceValidityCaseByCanon1333p2) : Prop :=
  c.targetIsCleric ∧ SuspensionValidityRestrictionCaseByCanon1333p2 c.facts ∧
    (c.facts.decisionKind = .condemnatorySentence ∨ c.facts.decisionKind = .declaratorySentence) ∧
    c.decisionImposesOrDeclaresThisSuspension

theorem canon1333p2_1983_governance_invalidity_needs_special_rule_and_sentence
    (c : OriginalSuspensionGovernanceValidityCaseByCanon1333p2)
    (cleric : c.targetIsCleric)
    (sourceCase : SuspensionValidityRestrictionCaseByCanon1333p2 c.facts)
    (sentence : c.facts.decisionKind = .condemnatorySentence ∨ c.facts.decisionKind = .declaratorySentence)
    (thisPenalty : c.decisionImposesOrDeclaresThisSuspension) :
    OriginalCannotValidlyPlaceGovernanceActByCanon1333p2 c :=
  ⟨cleric, sourceCase, sentence, thisPenalty⟩

theorem canon1333p2_1983_decree_alone_outside_sentence_condition
    (c : OriginalSuspensionGovernanceValidityCaseByCanon1333p2)
    (decree : c.facts.decisionKind = .condemnatoryDecree ∨ c.facts.decisionKind = .declaratoryDecree) :
    ¬ OriginalCannotValidlyPlaceGovernanceActByCanon1333p2 c := by
  rcases decree with condemned | declared
  · simp [OriginalCannotValidlyPlaceGovernanceActByCanon1333p2, condemned]
  · simp [OriginalCannotValidlyPlaceGovernanceActByCanon1333p2, declared]

theorem canon1333p2_1983_before_or_at_sentence_no_incapacity_under_this_rule
    (c : OriginalSuspensionGovernanceValidityCaseByCanon1333p2)
    (notAfter : c.facts.governanceActPosition ≤ c.facts.decisionPosition) :
    ¬ OriginalCannotValidlyPlaceGovernanceActByCanon1333p2 c := by
  intro restricted
  exact Nat.not_lt_of_ge notAfter restricted.2.1.2.2.2.2.2.1

structure RevisedSuspensionGovernanceValidityCaseByCanon1333p2 where
  facts : SuspensionGovernanceValidityCaseByCanon1333p2
  decisionImposesOrDeclaresThisSuspension : Prop

def RevisedDecisionKindListedByCanon1333p2 (kind : SuspensionDecisionKindByCanon1333p2) : Prop :=
  kind = .condemnatorySentence ∨ kind = .declaratorySentence ∨
    kind = .condemnatoryDecree ∨ kind = .declaratoryDecree

def RevisedCannotValidlyPlaceGovernanceActByCanon1333p2
    (c : RevisedSuspensionGovernanceValidityCaseByCanon1333p2) : Prop :=
  SuspensionValidityRestrictionCaseByCanon1333p2 c.facts ∧
    RevisedDecisionKindListedByCanon1333p2 c.facts.decisionKind ∧
    c.decisionImposesOrDeclaresThisSuspension

theorem canon1333p2_2021_special_rule_after_penalty_sentence_or_decree
    (c : RevisedSuspensionGovernanceValidityCaseByCanon1333p2)
    (sourceCase : SuspensionValidityRestrictionCaseByCanon1333p2 c.facts)
    (listed : RevisedDecisionKindListedByCanon1333p2 c.facts.decisionKind)
    (thisPenalty : c.decisionImposesOrDeclaresThisSuspension) :
    RevisedCannotValidlyPlaceGovernanceActByCanon1333p2 c :=
  ⟨sourceCase, listed, thisPenalty⟩

theorem canon1333p2_2021_no_special_rule_no_incapacity_under_this_rule
    (c : RevisedSuspensionGovernanceValidityCaseByCanon1333p2)
    (noRule : ¬ c.facts.applicableSpecialRuleRestrictsThisGovernanceAct) :
    ¬ RevisedCannotValidlyPlaceGovernanceActByCanon1333p2 c := by
  intro incapacity
  exact noRule incapacity.1.2.2.1

theorem canon1333p2_2021_before_or_at_decision_no_incapacity_under_this_rule
    (c : RevisedSuspensionGovernanceValidityCaseByCanon1333p2)
    (notAfter : c.facts.governanceActPosition ≤ c.facts.decisionPosition) :
    ¬ RevisedCannotValidlyPlaceGovernanceActByCanon1333p2 c := by
  intro incapacity
  exact Nat.not_lt_of_ge notAfter incapacity.1.2.2.2.2.2.1

theorem canon1333p2_2021_unrelated_decision_no_incapacity_under_this_rule
    (c : RevisedSuspensionGovernanceValidityCaseByCanon1333p2)
    (unrelated : ¬ c.decisionImposesOrDeclaresThisSuspension) :
    ¬ RevisedCannotValidlyPlaceGovernanceActByCanon1333p2 c := by
  intro incapacity
  exact unrelated incapacity.2.2

theorem canon1333p2_1983_no_effect_event_no_incapacity_under_this_rule
    (c : OriginalSuspensionGovernanceValidityCaseByCanon1333p2)
    (noEffect : ¬ SuspensionDecisionEffectEstablishedByCanon1333p2 c.facts) :
    ¬ OriginalCannotValidlyPlaceGovernanceActByCanon1333p2 c :=
  fun incapacity => noEffect incapacity.2.1.2.2.2.2.2.2

theorem canon1333p2_2021_no_effect_event_no_incapacity_under_this_rule
    (c : RevisedSuspensionGovernanceValidityCaseByCanon1333p2)
    (noEffect : ¬ SuspensionDecisionEffectEstablishedByCanon1333p2 c.facts) :
    ¬ RevisedCannotValidlyPlaceGovernanceActByCanon1333p2 c :=
  fun incapacity => noEffect incapacity.1.2.2.2.2.2.2

inductive SuspensionExclusionKindByCanon1333p3 where
  | officeOrGovernanceOutsideConstitutingSuperiorAuthority
  | officeAttachedResidenceRight
  | administrationOfOfficeGoodsUnderAutomaticPenalty
  deriving DecidableEq, Repr

abbrev OriginalSuspensionExclusionByCanon1333p3 := SuspensionExclusionKindByCanon1333p3

def OriginalSuspensionExclusionAppliesByCanon1333p3
    (c : SuspensionExclusionByCanon1333p3)
    (effect : OriginalSuspensionExclusionByCanon1333p3) : Prop :=
  match effect with
  | .officeOrGovernanceOutsideConstitutingSuperiorAuthority =>
      OfficeOrGovernanceOutsideConstitutingSuperiorByCanon1333p3i1 c
  | .officeAttachedResidenceRight => OfficeBasedResidenceRightExcludedByCanon1333p3i2 c
  | .administrationOfOfficeGoodsUnderAutomaticPenalty =>
      ExcludedFromSuspensionByCanon1333p3i3 c

theorem canon1333p3_1983_all_three_exclusions_are_typed
    (effect : OriginalSuspensionExclusionByCanon1333p3) :
    effect = .officeOrGovernanceOutsideConstitutingSuperiorAuthority ∨
      effect = .officeAttachedResidenceRight ∨
      effect = .administrationOfOfficeGoodsUnderAutomaticPenalty := by
  cases effect <;> simp

structure OriginalSuspensionRestrictionReviewByCanon1333p3 where
  suspensionCase : OriginalSuspensionCaseByCanon1333p1
  effectAtIssue : SuspensionEffectByCanon1333p1
  actIdentity : Nat
  exclusionFactsForSameRestriction : SuspensionExclusionByCanon1333p3

def AnyOriginalSuspensionExclusionByCanon1333p3
    (c : SuspensionExclusionByCanon1333p3) : Prop :=
  ∃ effect, OriginalSuspensionExclusionAppliesByCanon1333p3 c effect

/-- The paragraph-1 scope ground survives these paragraph-3 exclusions
only when no applicable listed exclusion is established for that restriction.
Other legal restrictions are not adjudicated here. -/
def OriginalSuspensionScopeSurvivesExclusionsByCanon1333p3
    (c : OriginalSuspensionRestrictionReviewByCanon1333p3) : Prop :=
  OriginalSuspensionProhibitsByCanon1333p1 c.suspensionCase c.effectAtIssue c.actIdentity ∧
    ¬ AnyOriginalSuspensionExclusionByCanon1333p3 c.exclusionFactsForSameRestriction

theorem canon1333p3_1983_any_established_exclusion_blocks_the_reviewed_scope_ground
    (c : OriginalSuspensionRestrictionReviewByCanon1333p3)
    (effect : OriginalSuspensionExclusionByCanon1333p3)
    (excluded : OriginalSuspensionExclusionAppliesByCanon1333p3 c.exclusionFactsForSameRestriction effect) :
    ¬ OriginalSuspensionScopeSurvivesExclusionsByCanon1333p3 c := by
  intro survives
  exact survives.2 ⟨effect, excluded⟩

theorem canon1333p3i1_1983_office_or_governance_outside_constituting_superior_unaffected
    (c : SuspensionExclusionByCanon1333p3)
    (object : c.restrictionObjectAtIssue = .office ∨ c.restrictionObjectAtIssue = .governancePower)
    (outside : c.outsideAuthorityOfSuperiorConstitutingThisPenalty = true) :
    OriginalSuspensionExclusionAppliesByCanon1333p3 c
      .officeOrGovernanceOutsideConstitutingSuperiorAuthority :=
  ⟨object, outside⟩

theorem canon1333p3i1_1983_unrelated_object_no_this_exclusion
    (c : SuspensionExclusionByCanon1333p3)
    (unrelated : c.restrictionObjectAtIssue = .otherObject) :
    ¬ OriginalSuspensionExclusionAppliesByCanon1333p3 c
      .officeOrGovernanceOutsideConstitutingSuperiorAuthority := by
  simp [OriginalSuspensionExclusionAppliesByCanon1333p3,
    OfficeOrGovernanceOutsideConstitutingSuperiorByCanon1333p3i1, unrelated]

theorem canon1333p3i2_1983_office_attached_residence_is_unaffected
    (c : SuspensionExclusionByCanon1333p3)
    (held : c.offenderHoldsResidenceRightAtIssue = true)
    (officeBased : c.residenceRightAtIssueHeldByReasonOfOffice = true) :
    OriginalSuspensionExclusionAppliesByCanon1333p3 c .officeAttachedResidenceRight :=
  ⟨held, officeBased⟩

theorem canon1333p3i2_1983_no_held_residence_right_no_this_exclusion
    (c : SuspensionExclusionByCanon1333p3)
    (missing : c.offenderHoldsResidenceRightAtIssue = false ∨
      c.residenceRightAtIssueHeldByReasonOfOffice = false) :
    ¬ OriginalSuspensionExclusionAppliesByCanon1333p3 c .officeAttachedResidenceRight := by
  rcases missing with notHeld | notOfficeBased
  · simp [OriginalSuspensionExclusionAppliesByCanon1333p3, OfficeBasedResidenceRightExcludedByCanon1333p3i2, notHeld]
  · simp [OriginalSuspensionExclusionAppliesByCanon1333p3, OfficeBasedResidenceRightExcludedByCanon1333p3i2, notOfficeBased]

theorem canon1333p3i3_1983_automatic_penalty_excludes_office_goods_administration
    (c : SuspensionExclusionByCanon1333p3)
    (automatic : c.lataeSententiaeSuspension = true)
    (right : c.offenderHoldsAdministrationRightAtIssue = true)
    (goods : c.goodsAtIssuePertainingToOffendersOwnOffice = true) :
    OriginalSuspensionExclusionAppliesByCanon1333p3 c
      .administrationOfOfficeGoodsUnderAutomaticPenalty :=
  ⟨automatic, right, goods⟩

theorem canon1333p3i3_1983_missing_right_or_office_goods_no_this_exclusion
    (c : SuspensionExclusionByCanon1333p3)
    (missing : c.offenderHoldsAdministrationRightAtIssue ≠ true ∨
      c.goodsAtIssuePertainingToOffendersOwnOffice ≠ true) :
    ¬ OriginalSuspensionExclusionAppliesByCanon1333p3 c
      .administrationOfOfficeGoodsUnderAutomaticPenalty := by
  intro excluded
  exact missing.elim (fun h => h excluded.2.1) (fun h => h excluded.2.2)

def RevisedSuspensionExclusionAppliesByCanon1333p3
    (c : SuspensionExclusionByCanon1333p3)
    (effect : SuspensionExclusionKindByCanon1333p3) : Prop :=
  match effect with
  | .officeOrGovernanceOutsideConstitutingSuperiorAuthority =>
      OfficeOrGovernanceOutsideConstitutingSuperiorByCanon1333p3i1 c
  | .officeAttachedResidenceRight => OfficeBasedResidenceRightExcludedByCanon1333p3i2 c
  | .administrationOfOfficeGoodsUnderAutomaticPenalty =>
      ExcludedFromSuspensionByCanon1333p3i3 c

theorem canon1333p3i3_2021_automatic_penalty_excludes_office_goods_administration_right
    (c : SuspensionExclusionByCanon1333p3)
    (automatic : c.lataeSententiaeSuspension = true)
    (right : c.offenderHoldsAdministrationRightAtIssue = true)
    (goods : c.goodsAtIssuePertainingToOffendersOwnOffice = true) :
    RevisedSuspensionExclusionAppliesByCanon1333p3 c
      .administrationOfOfficeGoodsUnderAutomaticPenalty :=
  ⟨automatic, right, goods⟩

theorem canon1333p3i3_2021_missing_automatic_mode_right_or_office_goods_no_this_exclusion
    (c : SuspensionExclusionByCanon1333p3)
    (missing : c.lataeSententiaeSuspension ≠ true ∨
      c.offenderHoldsAdministrationRightAtIssue ≠ true ∨
      c.goodsAtIssuePertainingToOffendersOwnOffice ≠ true) :
    ¬ RevisedSuspensionExclusionAppliesByCanon1333p3 c
      .administrationOfOfficeGoodsUnderAutomaticPenalty := by
  intro excluded
  exact missing.elim (fun h => h excluded.1) (fun missing' =>
    missing'.elim (fun h => h excluded.2.1) (fun h => h excluded.2.2))

theorem canon1333p3i1_2021_office_or_governance_outside_constituting_superior_unaffected
    (c : SuspensionExclusionByCanon1333p3)
    (object : c.restrictionObjectAtIssue = .office ∨ c.restrictionObjectAtIssue = .governancePower)
    (outside : c.outsideAuthorityOfSuperiorConstitutingThisPenalty = true) :
    RevisedSuspensionExclusionAppliesByCanon1333p3 c
      .officeOrGovernanceOutsideConstitutingSuperiorAuthority :=
  ⟨object, outside⟩

theorem canon1333p3i1_2021_unrelated_object_no_this_exclusion
    (c : SuspensionExclusionByCanon1333p3)
    (unrelated : c.restrictionObjectAtIssue = .otherObject) :
    ¬ RevisedSuspensionExclusionAppliesByCanon1333p3 c
      .officeOrGovernanceOutsideConstitutingSuperiorAuthority := by
  simp [RevisedSuspensionExclusionAppliesByCanon1333p3,
    OfficeOrGovernanceOutsideConstitutingSuperiorByCanon1333p3i1, unrelated]

theorem canon1333p3i2_2021_office_based_held_residence_right_unaffected
    (c : SuspensionExclusionByCanon1333p3)
    (held : c.offenderHoldsResidenceRightAtIssue = true)
    (officeBased : c.residenceRightAtIssueHeldByReasonOfOffice = true) :
    RevisedSuspensionExclusionAppliesByCanon1333p3 c .officeAttachedResidenceRight :=
  ⟨held, officeBased⟩

theorem canon1333p3i2_2021_missing_held_residence_right_or_office_basis_no_this_exclusion
    (c : SuspensionExclusionByCanon1333p3)
    (missing : c.offenderHoldsResidenceRightAtIssue = false ∨
      c.residenceRightAtIssueHeldByReasonOfOffice = false) :
    ¬ RevisedSuspensionExclusionAppliesByCanon1333p3 c .officeAttachedResidenceRight := by
  rcases missing with notHeld | notOfficeBased
  · simp [RevisedSuspensionExclusionAppliesByCanon1333p3, OfficeBasedResidenceRightExcludedByCanon1333p3i2, notHeld]
  · simp [RevisedSuspensionExclusionAppliesByCanon1333p3, OfficeBasedResidenceRightExcludedByCanon1333p3i2, notOfficeBased]

structure RevisedSuspensionRestrictionReviewByCanon1333p3 where
  suspensionCase : SuspensionCaseByCanon1333p1
  effectAtIssue : SuspensionEffectByCanon1333p1
  actIdentity : Nat
  exclusionFactsForSameRestriction : SuspensionExclusionByCanon1333p3

def AnyRevisedSuspensionExclusionByCanon1333p3 (c : SuspensionExclusionByCanon1333p3) : Prop :=
  ∃ effect, RevisedSuspensionExclusionAppliesByCanon1333p3 c effect

def RevisedSuspensionScopeSurvivesExclusionsByCanon1333p3
    (c : RevisedSuspensionRestrictionReviewByCanon1333p3) : Prop :=
  SuspensionProhibitsByCanon1333p1 c.suspensionCase c.effectAtIssue c.actIdentity ∧
    ¬ AnyRevisedSuspensionExclusionByCanon1333p3 c.exclusionFactsForSameRestriction

theorem canon1333p3_2021_any_established_exclusion_blocks_the_reviewed_scope_ground
    (c : RevisedSuspensionRestrictionReviewByCanon1333p3)
    (effect : SuspensionExclusionKindByCanon1333p3)
    (excluded : RevisedSuspensionExclusionAppliesByCanon1333p3 c.exclusionFactsForSameRestriction effect) :
    ¬ RevisedSuspensionScopeSurvivesExclusionsByCanon1333p3 c := by
  intro survives
  exact survives.2 ⟨effect, excluded⟩

theorem canon1333p4_1983_illicit_receipt_requires_restoration_even_in_good_faith
    (c : SuspensionDispositionByCanon1333)
    (listed : ListedReceiptByCanon1333p4 c)
    (prohibited : c.suspensionAppliedAndProhibitsReceiptAtIssue = true)
    (illicit : c.receiptAtIssueActuallyReceivedIllicitly = true)
    (_goodFaith : c.receivedInGoodFaith = true) :
    DutyToRestoreByCanon1333p4 c := ⟨listed, prohibited, illicit⟩

theorem canon1333p4_1983_no_suspension_prohibition_of_receipt_no_this_duty
    (c : SuspensionDispositionByCanon1333)
    (absent : c.suspensionAppliedAndProhibitsReceiptAtIssue ≠ true) :
    ¬ DutyToRestoreByCanon1333p4 c := fun duty => absent duty.2.1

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
    (byDecision : c.determinedByPenaltySentence ∨ c.determinedByPenaltyDecree)
    (limits : c.withinCanon1333Limits) : SuspensionScopeDeterminedByCanon1334p1 c :=
  And.intro limits (Or.inr (Or.inr byDecision))

theorem canon1334p1_2021_scope_may_be_fixed_by_law_or_precept
    (c : SuspensionScopeDeterminationByCanon1334p1)
    (source : c.determinedByLaw ∨ c.determinedByPrecept)
    (limits : c.withinCanon1333Limits) : SuspensionScopeDeterminedByCanon1334p1 c := by
  exact ⟨limits, source.elim Or.inl (fun precept => Or.inr (Or.inl precept))⟩

theorem canon1334p1_1983_law_precept_sentence_or_decree_sets_limited_scope
    (c : SuspensionScopeDeterminationByCanon1334p1)
    (limits : c.withinCanon1333Limits)
    (source : c.determinedByLaw ∨ c.determinedByPrecept ∨
      c.determinedByPenaltySentence ∨ c.determinedByPenaltyDecree) :
    SuspensionScopeDeterminedByCanon1334p1 c :=
  ⟨limits, source⟩

inductive CensureDecisionByCanon1335p1 where
  | imposition | declaration
  deriving DecidableEq, Repr

inductive CensureDecisionRouteByCanon1335p1 where
  | judicialProcess | extrajudicialDecree | otherRoute
  deriving DecidableEq, Repr

structure CensureAndExpiatoryPenaltyByCanon1335p1 where
  authorityCompetentForThisDecision : Prop
  actualDecision : CensureDecisionByCanon1335p1
  actualDecisionRoute : CensureDecisionRouteByCanon1335p1
  authorityMadeThisCensureDecision : Prop
  proposedAdditionalPenaltyIsExpiatory : Prop
  authorityJudgesThisPenaltyNecessaryForJustice : Prop
  authorityJudgesThisPenaltyNecessaryForScandalRepair : Prop
  expiatoryPenaltyAlsoImposed : Prop

def ExpiatoryAdditionPermittedByCanon1335p1
    (c : CensureAndExpiatoryPenaltyByCanon1335p1) : Prop :=
  c.authorityCompetentForThisDecision ∧ c.authorityMadeThisCensureDecision ∧
    (c.actualDecisionRoute = .judicialProcess ∨ c.actualDecisionRoute = .extrajudicialDecree) ∧
    c.proposedAdditionalPenaltyIsExpiatory ∧
    (c.authorityJudgesThisPenaltyNecessaryForJustice ∨
      c.authorityJudgesThisPenaltyNecessaryForScandalRepair)

abbrev MayAddExpiatoryPenaltyByCanon1335p1 := ExpiatoryAdditionPermittedByCanon1335p1

theorem canon1335p1_2021_competent_judgment_permits_expiatory_addition
    (c : CensureAndExpiatoryPenaltyByCanon1335p1)
    (authority : c.authorityCompetentForThisDecision)
    (decision : c.authorityMadeThisCensureDecision)
    (route : c.actualDecisionRoute = .judicialProcess ∨ c.actualDecisionRoute = .extrajudicialDecree)
    (expiatory : c.proposedAdditionalPenaltyIsExpiatory)
    (necessary : c.authorityJudgesThisPenaltyNecessaryForJustice ∨
      c.authorityJudgesThisPenaltyNecessaryForScandalRepair) :
    ExpiatoryAdditionPermittedByCanon1335p1 c :=
  ⟨authority, decision, route, expiatory, necessary⟩

theorem canon1335p1_2021_no_necessity_judgment_blocks_this_permission
    (c : CensureAndExpiatoryPenaltyByCanon1335p1)
    (notNecessary : ¬ (c.authorityJudgesThisPenaltyNecessaryForJustice ∨
      c.authorityJudgesThisPenaltyNecessaryForScandalRepair)) :
    ¬ ExpiatoryAdditionPermittedByCanon1335p1 c :=
  fun permitted => notNecessary permitted.2.2.2.2

theorem canon1335p1_2021_other_route_no_this_permission
    (c : CensureAndExpiatoryPenaltyByCanon1335p1)
    (other : c.actualDecisionRoute = .otherRoute) :
    ¬ ExpiatoryAdditionPermittedByCanon1335p1 c := by
  intro permitted
  rcases permitted.2.2.1 with judicial | decree
  · exact CensureDecisionRouteByCanon1335p1.noConfusion (other.symm.trans judicial)
  · exact CensureDecisionRouteByCanon1335p1.noConfusion (other.symm.trans decree)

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

structure Canon1315p1RevisedDivineLawCase where
  hasPenalLegislativePower : Prop
  identifiedDivineLaw : Prop
  proposedPenaltyCongruent : Prop

inductive MayAttachPenaltyToDivineLawByCanon1315p1
    (c : Canon1315p1RevisedDivineLawCase) : Prop where
  | withFittingPenalty :
      c.hasPenalLegislativePower → c.identifiedDivineLaw →
      c.proposedPenaltyCongruent →
        MayAttachPenaltyToDivineLawByCanon1315p1 c

theorem canon1315p1_revised_penal_legislator_may_reinforce_divine_law
    (c : Canon1315p1RevisedDivineLawCase)
    (power : c.hasPenalLegislativePower)
    (divine : c.identifiedDivineLaw)
    (fitting : c.proposedPenaltyCongruent) :
    MayAttachPenaltyToDivineLawByCanon1315p1 c :=
  .withFittingPenalty power divine fitting

theorem canon1315p1_revised_no_power_blocks_this_penal_legislation
    (c : Canon1315p1RevisedDivineLawCase)
    (noPower : ¬ c.hasPenalLegislativePower) :
    ¬ MayAttachPenaltyToDivineLawByCanon1315p1 c := by
  intro allowed
  cases allowed with
  | withFittingPenalty power _ _ => exact noPower power

theorem canon1315p1_revised_unsuitable_penalty_is_not_authorized_here
    (c : Canon1315p1RevisedDivineLawCase)
    (notFitting : ¬ c.proposedPenaltyCongruent) :
    ¬ MayAttachPenaltyToDivineLawByCanon1315p1 c := by
  intro allowed
  cases allowed with
  | withFittingPenalty _ _ fitting => exact notFitting fitting

/-! Original c.1315 §1 names divine law and ecclesiastical laws of a
superior authority as targets of reinforcement by a legislator's own laws.
The general power to enact penal law is separate. The printed AAS page contains
a superscript editorial marker after "ecclesiasticam"; it has no modeled effect. -/
inductive OriginalCanon1315NormKind where
  | ownLaw | divineLaw | superiorEcclesiasticalLaw
  deriving DecidableEq

structure OriginalCanon1315p1Case where
  hasLegislativePower : Bool
  proposedNorm : OriginalCanon1315NormKind
  proposedOwnLawRoute : Bool
  penaltyCongruent : Bool
  withinTerritorialOrPersonalCompetence : Bool

def MayEnactOriginalPenalLawByCanon1315p1
    (c : OriginalCanon1315p1Case) : Prop :=
  c.hasLegislativePower = true ∧
    c.withinTerritorialOrPersonalCompetence = true

def MayReinforceOriginalNormByCanon1315p1
    (c : OriginalCanon1315p1Case) : Prop :=
  MayEnactOriginalPenalLawByCanon1315p1 c ∧
    c.proposedOwnLawRoute = true ∧ c.penaltyCongruent = true ∧
    (c.proposedNorm = .divineLaw ∨ c.proposedNorm = .superiorEcclesiasticalLaw)

theorem canon1315p1_1983_legislator_may_enact_within_competence
    (c : OriginalCanon1315p1Case)
    (power : c.hasLegislativePower = true)
    (competence : c.withinTerritorialOrPersonalCompetence = true) :
    MayEnactOriginalPenalLawByCanon1315p1 c := ⟨power, competence⟩

theorem canon1315p1_1983_each_named_norm_can_receive_congruent_penalty
    (c : OriginalCanon1315p1Case)
    (named : c.proposedNorm = .divineLaw ∨ c.proposedNorm = .superiorEcclesiasticalLaw)
    (power : c.hasLegislativePower = true)
    (competence : c.withinTerritorialOrPersonalCompetence = true)
    (ownLawRoute : c.proposedOwnLawRoute = true)
    (congruent : c.penaltyCongruent = true) :
    MayReinforceOriginalNormByCanon1315p1 c :=
  ⟨⟨power, competence⟩, ownLawRoute, congruent, named⟩

-- This is about the named second-clause targets, not a prohibition of
-- legislating one's own penal laws under the separate general power.
theorem canon1315p1_1983_own_law_is_not_a_named_reinforcement_target
    (c : OriginalCanon1315p1Case)
    (ownNorm : c.proposedNorm = .ownLaw) :
    ¬ MayReinforceOriginalNormByCanon1315p1 c := by
  intro allowed
  rcases allowed.2.2.2 with divine | superior
  · exact OriginalCanon1315NormKind.noConfusion (ownNorm.symm.trans divine)
  · exact OriginalCanon1315NormKind.noConfusion (ownNorm.symm.trans superior)

theorem canon1315p1_1983_no_competence_blocks_this_penal_power
    (c : OriginalCanon1315p1Case)
    (outside : c.withinTerritorialOrPersonalCompetence = false) :
    ¬ MayReinforceOriginalNormByCanon1315p1 c := by
  intro permitted
  exact Bool.noConfusion (outside.symm.trans permitted.1.2)

/-! Original c.1315 §3 has two routes. Addition of another penalty requires
gravest necessity. Replacement of an indeterminate or optional universal
penalty by a determinate or obligatory particular penalty is kept distinct. -/
structure OriginalCanon1315p3Case where
  particularLaw : Bool
  withinTerritorialOrPersonalCompetence : Bool
  universalLawPenalizesSameOffense : Bool
  additionalPenaltyProposed : Bool
  gravestNecessity : Bool
  universalPenaltyIndeterminate : Bool
  universalPenaltyOptional : Bool
  replacementPenaltyDeterminate : Bool
  replacementPenaltyObligatory : Bool
  qualifiedCrossAxisReplacement : Bool

def MayAddPenaltyByOriginalCanon1315p3
    (c : OriginalCanon1315p3Case) : Prop :=
  c.particularLaw = true ∧
    c.withinTerritorialOrPersonalCompetence = true ∧
    c.universalLawPenalizesSameOffense = true ∧
    c.additionalPenaltyProposed = true ∧
    c.gravestNecessity = true

def MayReplacePenaltyByOriginalCanon1315p3
    (c : OriginalCanon1315p3Case) : Prop :=
  c.particularLaw = true ∧
    c.withinTerritorialOrPersonalCompetence = true ∧
    c.universalLawPenalizesSameOffense = true ∧
    (c.universalPenaltyIndeterminate = true ∨
      c.universalPenaltyOptional = true) ∧
    (c.replacementPenaltyDeterminate = true ∨
      c.replacementPenaltyObligatory = true) ∧
    ((c.universalPenaltyIndeterminate = true ∧ c.replacementPenaltyDeterminate = true) ∨
      (c.universalPenaltyOptional = true ∧ c.replacementPenaltyObligatory = true) ∨
      c.qualifiedCrossAxisReplacement = true)

theorem canon1315p3_1983_gravest_necessity_allows_additional_penalty
    (c : OriginalCanon1315p3Case)
    (particular : c.particularLaw = true)
    (competent : c.withinTerritorialOrPersonalCompetence = true)
    (universal : c.universalLawPenalizesSameOffense = true)
    (additional : c.additionalPenaltyProposed = true)
    (necessity : c.gravestNecessity = true) :
    MayAddPenaltyByOriginalCanon1315p3 c :=
  ⟨particular, competent, universal, additional, necessity⟩

theorem canon1315p3_1983_no_gravest_necessity_blocks_addition
    (c : OriginalCanon1315p3Case)
    (notNecessary : c.gravestNecessity = false) :
    ¬ MayAddPenaltyByOriginalCanon1315p3 c := by
  intro allowed
  exact Bool.noConfusion (notNecessary.symm.trans allowed.2.2.2.2)

theorem canon1315p3_1983_indeterminate_or_optional_universal_penalty_may_be_replaced
    (c : OriginalCanon1315p3Case)
    (particular : c.particularLaw = true)
    (competent : c.withinTerritorialOrPersonalCompetence = true)
    (universal : c.universalLawPenalizesSameOffense = true)
    (source : c.universalPenaltyIndeterminate = true ∨
      c.universalPenaltyOptional = true)
    (replacement : c.replacementPenaltyDeterminate = true ∨
      c.replacementPenaltyObligatory = true)
    (axis : (c.universalPenaltyIndeterminate = true ∧ c.replacementPenaltyDeterminate = true) ∨
      (c.universalPenaltyOptional = true ∧ c.replacementPenaltyObligatory = true) ∨
      c.qualifiedCrossAxisReplacement = true) :
    MayReplacePenaltyByOriginalCanon1315p3 c :=
  ⟨particular, competent, universal, source, replacement, axis⟩

theorem canon1315p3_1983_fixed_mandatory_universal_penalty_not_replaced_here
    (c : OriginalCanon1315p3Case)
    (fixed : c.universalPenaltyIndeterminate = false)
    (mandatory : c.universalPenaltyOptional = false) :
    ¬ MayReplacePenaltyByOriginalCanon1315p3 c := by
  intro allowed
  rcases allowed.2.2.2.1 with indeterminate | optional
  · exact Bool.noConfusion (fixed.symm.trans indeterminate)
  · exact Bool.noConfusion (mandatory.symm.trans optional)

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

/-! Original c.1315 §2 and revised c.1315 §3 have distinct source witnesses.
Both give the law a choice of specifying a penalty or leaving its determination
to prudent judicial assessment. This model distinguishes that legal choice
from a penalty already determined in a particular matter. It does not select
which version applies or establish that a law or judge acted. -/

inductive Canon1315TextVersion where
  | original1983 | revised2021
  deriving DecidableEq

inductive Canon1315DeterminationMode where
  | fixedByLaw | leftToPrudentJudge
  deriving DecidableEq

inductive ModePermittedByCanon1315 :
    Canon1315TextVersion → Canon1315DeterminationMode → Prop where
  | originalFixed : ModePermittedByCanon1315 .original1983 .fixedByLaw
  | originalJudicial : ModePermittedByCanon1315 .original1983 .leftToPrudentJudge
  | revisedFixed : ModePermittedByCanon1315 .revised2021 .fixedByLaw
  | revisedJudicial : ModePermittedByCanon1315 .revised2021 .leftToPrudentJudge

structure Canon1315DeterminationCase where
  textVersion : Canon1315TextVersion
  selectedMode : Canon1315DeterminationMode
  lawSpecifiesPenalty : Prop
  lawLeavesToPrudentJudge : Prop
  judgeCompetentForMatter : Prop
  judgeHasDeterminedPenalty : Prop
  judicialAssessmentPrudent : Prop

def LawSelectedModeByCanon1315 (c : Canon1315DeterminationCase) : Prop :=
  ModePermittedByCanon1315 c.textVersion c.selectedMode ∧
    match c.selectedMode with
    | .fixedByLaw => c.lawSpecifiesPenalty
    | .leftToPrudentJudge => c.lawLeavesToPrudentJudge

def PenaltyDeterminedByCanon1315 (c : Canon1315DeterminationCase) : Prop :=
  match c.selectedMode with
  | .fixedByLaw => c.lawSpecifiesPenalty
  | .leftToPrudentJudge =>
      c.lawLeavesToPrudentJudge ∧ c.judgeCompetentForMatter ∧
        c.judgeHasDeterminedPenalty ∧
        c.judicialAssessmentPrudent

theorem canon1315p2_1983_law_has_both_specification_choices :
    ModePermittedByCanon1315 .original1983 .fixedByLaw ∧
    ModePermittedByCanon1315 .original1983 .leftToPrudentJudge :=
  ⟨.originalFixed, .originalJudicial⟩

theorem canon1315p3_2021_law_has_both_specification_choices :
    ModePermittedByCanon1315 .revised2021 .fixedByLaw ∧
    ModePermittedByCanon1315 .revised2021 .leftToPrudentJudge :=
  ⟨.revisedFixed, .revisedJudicial⟩

theorem canon1315_both_modes_are_available_for_either_text_version
    (version : Canon1315TextVersion) :
    ModePermittedByCanon1315 version .fixedByLaw ∧
    ModePermittedByCanon1315 version .leftToPrudentJudge := by
  cases version with
  | original1983 => exact canon1315p2_1983_law_has_both_specification_choices
  | revised2021 => exact canon1315p3_2021_law_has_both_specification_choices

theorem canon1315_fixed_law_penalty_is_already_determined
    (c : Canon1315DeterminationCase)
    (fixed : c.selectedMode = .fixedByLaw)
    (specified : c.lawSpecifiesPenalty) :
    LawSelectedModeByCanon1315 c ∧ PenaltyDeterminedByCanon1315 c := by
  have permitted := (canon1315_both_modes_are_available_for_either_text_version
    c.textVersion).1
  constructor
  · simpa [LawSelectedModeByCanon1315, fixed] using And.intro permitted specified
  · simpa [PenaltyDeterminedByCanon1315, fixed] using specified

theorem canon1315_delegation_without_judicial_act_leaves_penalty_undetermined
    (c : Canon1315DeterminationCase)
    (delegated : c.selectedMode = .leftToPrudentJudge)
    (left : c.lawLeavesToPrudentJudge)
    (notDetermined : ¬ c.judgeHasDeterminedPenalty) :
    LawSelectedModeByCanon1315 c ∧ ¬ PenaltyDeterminedByCanon1315 c := by
  have permitted := (canon1315_both_modes_are_available_for_either_text_version
    c.textVersion).2
  constructor
  · simpa [LawSelectedModeByCanon1315, delegated] using And.intro permitted left
  · intro result
    have fields : c.lawLeavesToPrudentJudge ∧ c.judgeCompetentForMatter ∧
        c.judgeHasDeterminedPenalty ∧ c.judicialAssessmentPrudent := by
      simpa [PenaltyDeterminedByCanon1315, delegated] using result
    exact notDetermined fields.2.2.1

theorem canon1315_judicial_route_requires_prudent_assessment
    (c : Canon1315DeterminationCase)
    (delegated : c.selectedMode = .leftToPrudentJudge)
    (left : c.lawLeavesToPrudentJudge)
    (determined : c.judgeHasDeterminedPenalty)
    (notPrudent : ¬ c.judicialAssessmentPrudent) :
    LawSelectedModeByCanon1315 c ∧ c.judgeHasDeterminedPenalty ∧
      ¬ PenaltyDeterminedByCanon1315 c := by
  have permitted := (canon1315_both_modes_are_available_for_either_text_version
    c.textVersion).2
  refine ⟨?_, determined, ?_⟩
  · simpa [LawSelectedModeByCanon1315, delegated] using And.intro permitted left
  · intro result
    have fields : c.lawLeavesToPrudentJudge ∧ c.judgeCompetentForMatter ∧
        c.judgeHasDeterminedPenalty ∧ c.judicialAssessmentPrudent := by
      simpa [PenaltyDeterminedByCanon1315, delegated] using result
    exact notPrudent fields.2.2.2

theorem canon1315_incompetent_judge_cannot_complete_delegated_determination
    (c : Canon1315DeterminationCase)
    (delegated : c.selectedMode = .leftToPrudentJudge)
    (left : c.lawLeavesToPrudentJudge)
    (notCompetent : ¬ c.judgeCompetentForMatter) :
    LawSelectedModeByCanon1315 c ∧ ¬ PenaltyDeterminedByCanon1315 c := by
  have permitted := (canon1315_both_modes_are_available_for_either_text_version
    c.textVersion).2
  constructor
  · simpa [LawSelectedModeByCanon1315, delegated] using And.intro permitted left
  · intro result
    have fields : c.lawLeavesToPrudentJudge ∧ c.judgeCompetentForMatter ∧
        c.judgeHasDeterminedPenalty ∧ c.judicialAssessmentPrudent := by
      simpa [PenaltyDeterminedByCanon1315, delegated] using result
    exact notCompetent fields.2.1

theorem canon1315_prudent_judicial_act_completes_delegated_determination
    (c : Canon1315DeterminationCase)
    (delegated : c.selectedMode = .leftToPrudentJudge)
    (left : c.lawLeavesToPrudentJudge)
    (competent : c.judgeCompetentForMatter)
    (determined : c.judgeHasDeterminedPenalty)
    (prudent : c.judicialAssessmentPrudent) :
    LawSelectedModeByCanon1315 c ∧ PenaltyDeterminedByCanon1315 c := by
  have permitted := (canon1315_both_modes_are_available_for_either_text_version
    c.textVersion).2
  constructor
  · simpa [LawSelectedModeByCanon1315, delegated] using And.intro permitted left
  · simpa [PenaltyDeterminedByCanon1315, delegated] using
      And.intro left (And.intro competent (And.intro determined prudent))

/-! The 1983 wording expressly says "si quae ferendae sint"; the revised
version omits it. Care to attain uniformity is required for each feasible
matter, even when other aspects cannot be aligned. Matter identifiers index
the subjects of proposed or existing penal legislation only. -/
inductive Canon1316TextVersion where
  | original1983 | revised2021
  deriving DecidableEq

structure Canon1316UniformityCase where
  textVersion : Canon1316TextVersion
  diocesanBishop : Prop
  sameCityOrRegion : Prop
  uniformEnactmentPossibleForMatter : Nat → Prop
  penalLawToBeEnactedForMatter : Nat → Prop

inductive UniformityCareRequiredByCanon1316
    (c : Canon1316UniformityCase) (matter : Nat) : Prop where
  | original : c.textVersion = .original1983 →
      c.diocesanBishop → c.sameCityOrRegion →
      c.uniformEnactmentPossibleForMatter matter → c.penalLawToBeEnactedForMatter matter →
      UniformityCareRequiredByCanon1316 c matter
  | revised : c.textVersion = .revised2021 →
      c.diocesanBishop → c.sameCityOrRegion →
      c.uniformEnactmentPossibleForMatter matter →
      UniformityCareRequiredByCanon1316 c matter

theorem canon1316_original_requires_planned_penal_legislation
    (c : Canon1316UniformityCase) (matter : Nat)
    (original : c.textVersion = .original1983)
    (required : UniformityCareRequiredByCanon1316 c matter) :
    c.penalLawToBeEnactedForMatter matter := by
  cases required with
  | original _ _ _ _ planned => exact planned
  | revised revised _ _ _ => cases original.symm.trans revised

theorem canon1316_original_bishop_with_possible_planned_laws_has_uniformity_duty
    (c : Canon1316UniformityCase) (matter : Nat)
    (original : c.textVersion = .original1983)
    (bishop : c.diocesanBishop)
    (locality : c.sameCityOrRegion)
    (possible : c.uniformEnactmentPossibleForMatter matter)
    (planned : c.penalLawToBeEnactedForMatter matter) :
    UniformityCareRequiredByCanon1316 c matter :=
  .original original bishop locality possible planned

theorem canon1316_revised_bishop_with_possible_local_uniformity_has_duty
    (c : Canon1316UniformityCase) (matter : Nat)
    (revised : c.textVersion = .revised2021)
    (bishop : c.diocesanBishop)
    (locality : c.sameCityOrRegion)
    (possible : c.uniformEnactmentPossibleForMatter matter) :
    UniformityCareRequiredByCanon1316 c matter :=
  .revised revised bishop locality possible

theorem canon1316_impossibility_blocks_this_uniformity_duty
    (c : Canon1316UniformityCase) (matter : Nat)
    (impossible : ¬ c.uniformEnactmentPossibleForMatter matter) :
    ¬ UniformityCareRequiredByCanon1316 c matter := by
  intro required
  cases required with
  | original _ _ _ possible _ => exact impossible possible
  | revised _ _ _ possible => exact impossible possible

inductive Canon1372PenaltyClass where
  | c1336Paragraph2
  | c1336Paragraph3
  | c1336Paragraph4
  deriving DecidableEq, Repr

structure EcclesialLibertyPenaltyByCanon1372 where
  facts : EcclesialLibertyInterferenceByCanon1372
  proposedPenalty : EventId
  descriptor : ExpiatoryPenaltyDescriptorByCanon1336
  reviewedApplicablePenalty : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop

/-- The revised heading attaches the listed penalty duty to either
numbered interference class in the same identified, reviewed delict.
It does not establish the case facts or assert actual punishment. -/
def RevisedLibertyInterferencePenaltyDutyByCanon1372 (c : EcclesialLibertyInterferenceByCanon1372) : Prop :=
  (MinistryOrSacredUseInterferenceByCanon1372p1i1 c ∨ ElectionInterferenceByCanon1372p1i2 c) ∧
  c.reviewedGeneralPenaltyConditions c.offender c.delict

def PenaltyRouteByCanon1372 (c : EcclesialLibertyPenaltyByCanon1372) : Prop :=
  RevisedLibertyInterferencePenaltyDutyByCanon1372 c.facts ∧
  c.descriptor.kind ≠ .dismissFromClericalState ∧
  c.reviewedApplicablePenalty c.facts.offender c.facts.delict c.proposedPenalty c.descriptor

def RevisedLibertyInterferencePenaltyDutyFulfilledByCanon1372 (c : EcclesialLibertyPenaltyByCanon1372) : Prop :=
  PenaltyRouteByCanon1372 c ∧
  c.actualSelectedPenaltyImposed c.facts.offender c.facts.delict c.proposedPenalty c.descriptor

theorem canon1372_2021_listed_interference_requires_penalty
    (c : EcclesialLibertyInterferenceByCanon1372)
    (offense : MinistryOrSacredUseInterferenceByCanon1372p1i1 c ∨ ElectionInterferenceByCanon1372p1i2 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    RevisedLibertyInterferencePenaltyDutyByCanon1372 c := ⟨offense,reviewed⟩

theorem canon1372_offense_uses_canon1336_expiatory_penalty_range
    (c : EcclesialLibertyPenaltyByCanon1372) (route : PenaltyRouteByCanon1372 c) :
    c.descriptor.kind ≠ .dismissFromClericalState := route.2.1

/-- The revised heading distinguishes the source-listed expiatory
penalty from its actual imposition and preserves repair independently. -/
structure EcclesiasticalGoodsPenaltyResponseByCanon1376 where
  facts : EcclesiasticalGoodsOffenseByCanon1376
  proposedPenalty : EventId
  descriptor : ExpiatoryPenaltyDescriptorByCanon1336
  reviewedApplicablePenalty : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop

/-- Paragraph 1 concerns reviewed deliberate offenses; compare c.1321
paragraph 3 and Dicastery Guide section 110. Paragraph 2 culpable
routes are distinct. Damage is not a necessary element of all paragraph
1 offenses, including certain unauthorized administration acts. -/
def Canon1376p1ListedPenaltyDuty (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  (GoodsAppropriationOffenseByCanon1376p1i1 c ∨ UnauthorizedGoodsAdministrationByCanon1376p1i2 c) ∧
  c.reviewedDeliberateGoodsOffense c.offender c.delict ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict

def Canon1376p1ListedPenaltyRoute (c : EcclesiasticalGoodsPenaltyResponseByCanon1376) : Prop :=
  Canon1376p1ListedPenaltyDuty c.facts ∧ c.descriptor.kind ≠ .dismissFromClericalState ∧
  c.reviewedApplicablePenalty c.facts.offender c.facts.delict c.proposedPenalty c.descriptor

def Canon1376p1ListedPenaltyDutyFulfilled (c : EcclesiasticalGoodsPenaltyResponseByCanon1376) : Prop :=
  Canon1376p1ListedPenaltyRoute c ∧
  c.actualSelectedPenaltyImposed c.facts.offender c.facts.delict c.proposedPenalty c.descriptor

theorem canon1376p1_established_deliberate_goods_offense_requires_c1336_penalty
    (c : EcclesiasticalGoodsOffenseByCanon1376)
    (offense : GoodsAppropriationOffenseByCanon1376p1i1 c ∨ UnauthorizedGoodsAdministrationByCanon1376p1i2 c)
    (deliberate : c.reviewedDeliberateGoodsOffense c.offender c.delict)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    Canon1376p1ListedPenaltyDuty c := ⟨offense, deliberate, reviewed⟩

theorem canon1376p1i1_2021_actual_subtraction_or_obstruction_requires_listed_penalty
    (c : EcclesiasticalGoodsOffenseByCanon1376)
    (offense : GoodsAppropriationOffenseByCanon1376p1i1 c)
    (deliberate : c.reviewedDeliberateGoodsOffense c.offender c.delict)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    Canon1376p1ListedPenaltyDuty c :=
  canon1376p1_established_deliberate_goods_offense_requires_c1336_penalty c (Or.inl offense) deliberate reviewed

theorem canon1376p1i2_2021_actual_unauthorized_alienation_or_administration_requires_listed_penalty
    (c : EcclesiasticalGoodsOffenseByCanon1376)
    (offense : UnauthorizedGoodsAdministrationByCanon1376p1i2 c)
    (deliberate : c.reviewedDeliberateGoodsOffense c.offender c.delict)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    Canon1376p1ListedPenaltyDuty c :=
  canon1376p1_established_deliberate_goods_offense_requires_c1336_penalty c (Or.inr offense) deliberate reviewed

theorem canon1376p1_listed_penalty_excludes_c1336p5
    (c : EcclesiasticalGoodsPenaltyResponseByCanon1376) (route : Canon1376p1ListedPenaltyRoute c) :
    c.descriptor.kind ≠ .dismissFromClericalState := route.2.1

theorem canon1376p1_penalty_does_not_discharge_unrepaired_harm
    (c : EcclesiasticalGoodsPenaltyResponseByCanon1376) (harm : EventId)
    (repair : RepairObligationByCanon1376 c.facts harm)
    (notRepaired : ¬ c.facts.actualReviewedSatisfactionOfRepairObligation c.facts.offender c.facts.delict harm) :
    Canon1376p1ListedPenaltyDutyFulfilled c → OutstandingRepairObligationByCanon1376 c.facts harm :=
  fun _ => ⟨repair, notRepaired⟩

/-- The enacted `iusta poena` is generic, whereas Dicastery Guide
section 111 specifies an expiatory penalty in all cases. A supplied
qualified scope review is required for the non-expiatory candidate;
common expiatory candidates need no choice between these readings. -/
inductive GoodsPenaltyScopeReadingByCanon1376p2 where
  | statutoryJustPenalty
  | guideExpiatoryOnly
  deriving DecidableEq, Repr

inductive GoodsJustPenaltyKindByCanon1376p2 where
  | officeDeprivation (office : OfficeId)
  | otherExpiatory (descriptor : ExpiatoryPenaltyDescriptorByCanon1336)
  | censure (kind : CensureKind)

def GoodsJustPenaltyClassByCanon1376p2 : GoodsJustPenaltyKindByCanon1376p2 → SanctionKind
  | .officeDeprivation _ | .otherExpiatory _ => .expiatory
  | .censure _ => .censure

structure GoodsCensureReviewByCanon1376p2 where
  penalty : EventId
  warning : CensureWarningCaseByCanon1347
  contumacy : CensureContumacyCaseByCanon1347
  reviewedContinuedContumacy : Prop

structure GoodsJustPenaltyResponseByCanon1376p2 where
  facts : EcclesiasticalGoodsOffenseByCanon1376
  proposedPenalty : EventId
  kind : GoodsJustPenaltyKindByCanon1376p2
  reviewedScope : Option GoodsPenaltyScopeReadingByCanon1376p2
  selectionReview : IndeterminatePenaltySelectionByCanon1349
  censureReview : Option GoodsCensureReviewByCanon1376p2
  reviewedOtherLawSelection : PhysicalPersonId → EventId → EventId → GoodsJustPenaltyKindByCanon1376p2 → Prop
  reviewedApplicableJustPenalty : PhysicalPersonId → EventId → EventId → GoodsJustPenaltyKindByCanon1376p2 → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → GoodsJustPenaltyKindByCanon1376p2 → Prop

def Canon1376p2JustPenaltyDuty (c : EcclesiasticalGoodsOffenseByCanon1376) : Prop :=
  (GraveFaultGoodsOffenseByCanon1376p2i1 c ∨ GraveNegligenceGoodsOffenseByCanon1376p2i2 c) ∧
  c.reviewedGeneralPenaltyConditions c.offender c.delict

def GoodsPenaltyDurationAgreementByCanon1376p2 (c : GoodsJustPenaltyResponseByCanon1376p2) : Prop :=
  match c.kind with
  | .otherExpiatory descriptor =>
      c.selectionReview.candidate.selectedPerpetualPenalty ↔ descriptor.duration = .perpetual
  | .officeDeprivation _ | .censure _ => True

def GoodsJustPenaltySelectionReviewByCanon1376p2 (c : GoodsJustPenaltyResponseByCanon1376p2) : Prop :=
  let candidate := c.selectionReview.candidate
  candidate.offender = c.facts.offender ∧ candidate.delict = c.facts.delict ∧
  candidate.selectedPenalty = c.proposedPenalty ∧ candidate.selectedKind = GoodsJustPenaltyClassByCanon1376p2 c.kind ∧
  GoodsPenaltyDurationAgreementByCanon1376p2 c ∧ candidate.qualifiedCompetentJudge ∧
  (RevisedIndeterminateSelectionScreenByCanon1349 c.selectionReview ∨
   (candidate.determination = .otherLawProvidesOtherwise ∧
    c.reviewedOtherLawSelection c.facts.offender c.facts.delict c.proposedPenalty c.kind))

def GoodsCensureConditionByCanon1376p2 (c : GoodsJustPenaltyResponseByCanon1376p2) : Prop :=
  ∃ r, c.censureReview = some r ∧ r.penalty = c.proposedPenalty ∧
    r.warning.offender = c.facts.offender ∧ r.warning.delict = c.facts.delict ∧
    CensureValidityRequirementByCanon1347 r.warning ∧
    r.contumacy.offender = c.facts.offender ∧ r.contumacy.delict = c.facts.delict ∧
    r.reviewedContinuedContumacy ∧ ¬ ContumacyDepartedByCanon1347p2 r.contumacy

def GoodsPenaltyScopeConditionByCanon1376p2 (c : GoodsJustPenaltyResponseByCanon1376p2) : Prop :=
  match c.kind with
  | .officeDeprivation _ | .otherExpiatory _ => True
  | .censure _ => c.reviewedScope = some .statutoryJustPenalty ∧ GoodsCensureConditionByCanon1376p2 c

def Canon1376p2JustPenaltyRoute (c : GoodsJustPenaltyResponseByCanon1376p2) : Prop :=
  Canon1376p2JustPenaltyDuty c.facts ∧ GoodsJustPenaltySelectionReviewByCanon1376p2 c ∧
  GoodsPenaltyScopeConditionByCanon1376p2 c ∧
  c.reviewedApplicableJustPenalty c.facts.offender c.facts.delict c.proposedPenalty c.kind

def Canon1376p2JustPenaltyDutyFulfilled (c : GoodsJustPenaltyResponseByCanon1376p2) : Prop :=
  Canon1376p2JustPenaltyRoute c ∧
  c.actualSelectedPenaltyImposed c.facts.offender c.facts.delict c.proposedPenalty c.kind

theorem canon1376p2_established_grave_fault_or_negligence_requires_just_penalty
    (c : EcclesiasticalGoodsOffenseByCanon1376)
    (offense : GraveFaultGoodsOffenseByCanon1376p2i1 c ∨ GraveNegligenceGoodsOffenseByCanon1376p2i2 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    Canon1376p2JustPenaltyDuty c := ⟨offense, reviewed⟩

theorem canon1376p2i1_2021_actual_grave_personal_fault_requires_just_penalty
    (c : EcclesiasticalGoodsOffenseByCanon1376)
    (offense : GraveFaultGoodsOffenseByCanon1376p2i1 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    Canon1376p2JustPenaltyDuty c :=
  canon1376p2_established_grave_fault_or_negligence_requires_just_penalty c (Or.inl offense) reviewed

theorem canon1376p2i2_2021_actual_other_grave_negligence_requires_just_penalty
    (c : EcclesiasticalGoodsOffenseByCanon1376)
    (offense : GraveNegligenceGoodsOffenseByCanon1376p2i2 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    Canon1376p2JustPenaltyDuty c :=
  canon1376p2_established_grave_fault_or_negligence_requires_just_penalty c (Or.inr offense) reviewed

theorem canon1376p2_guide_scope_excludes_censure_candidate
    (c : GoodsJustPenaltyResponseByCanon1376p2) (kind : CensureKind)
    (censure : c.kind = .censure kind) (scope : c.reviewedScope = some .guideExpiatoryOnly) :
    ¬ Canon1376p2JustPenaltyRoute c := by
  intro route
  have scopeCondition := route.2.2.1
  unfold GoodsPenaltyScopeConditionByCanon1376p2 at scopeCondition
  rw [censure, scope] at scopeCondition
  have wrong := scopeCondition.1
  contradiction

theorem canon1376p2_penalty_does_not_discharge_unrepaired_harm
    (c : GoodsJustPenaltyResponseByCanon1376p2) (harm : EventId)
    (repair : RepairObligationByCanon1376 c.facts harm)
    (notRepaired : ¬ c.facts.actualReviewedSatisfactionOfRepairObligation c.facts.offender c.facts.delict harm) :
    Canon1376p2JustPenaltyDutyFulfilled c → OutstandingRepairObligationByCanon1376 c.facts harm :=
  fun _ => ⟨repair, notRepaired⟩

structure ActiveBriberyPenaltyResponseByCanon1377p1 where
  facts : EcclesialBriberyByCanon1377
  proposedPenalty : EventId
  descriptor : ExpiatoryPenaltyDescriptorByCanon1336
  reviewedApplicableJustPenalty : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop

def ActiveBriberyPenaltyRouteByCanon1377p1 (c : ActiveBriberyPenaltyResponseByCanon1377p1) : Prop :=
  ActiveBriberyPenaltyDutyByCanon1377p1 c.facts ∧ c.descriptor.kind ≠ .dismissFromClericalState ∧
  c.reviewedApplicableJustPenalty c.facts.giver c.facts.activeDelict c.proposedPenalty c.descriptor

def ActiveBriberyPenaltyDutyFulfilledByCanon1377p1 (c : ActiveBriberyPenaltyResponseByCanon1377p1) : Prop :=
  ActiveBriberyPenaltyRouteByCanon1377p1 c ∧
  c.actualSelectedPenaltyImposed c.facts.giver c.facts.activeDelict c.proposedPenalty c.descriptor

/-- Section 112 of the Dicastery Guide describes a censure or expiatory
penalty, with office deprivation not excluded, for passive corruption.
Unlike the active route, the source does not enumerate §§2–4 here. -/
inductive PassiveBriberyPenaltyKindByCanon1377p1 where
  | censure (kind : CensureKind)
  | officeDeprivation (office : OfficeId)
  | otherExpiatory (descriptor : ExpiatoryPenaltyDescriptorByCanon1336)

def PassiveBriberyPenaltyClassByCanon1377p1 : PassiveBriberyPenaltyKindByCanon1377p1 → SanctionKind
  | .censure _ => .censure
  | .officeDeprivation _ | .otherExpiatory _ => .expiatory

structure PassiveBriberyCensureReviewByCanon1377p1 where
  penalty : EventId
  warning : CensureWarningCaseByCanon1347
  contumacy : CensureContumacyCaseByCanon1347
  reviewedContinuedContumacy : Prop

structure PassiveBriberyPenaltyResponseByCanon1377p1 where
  facts : EcclesialBriberyByCanon1377
  proposedPenalty : EventId
  kind : PassiveBriberyPenaltyKindByCanon1377p1
  selectionReview : IndeterminatePenaltySelectionByCanon1349
  censureReview : Option PassiveBriberyCensureReviewByCanon1377p1
  reviewedOtherLawSelection : PhysicalPersonId → EventId → EventId → PassiveBriberyPenaltyKindByCanon1377p1 → Prop
  reviewedPenaltyAppropriateAccordingToGravity : PhysicalPersonId → EventId → EventId → PassiveBriberyPenaltyKindByCanon1377p1 → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → PassiveBriberyPenaltyKindByCanon1377p1 → Prop

def PassiveBriberyCensureConditionByCanon1377p1 (c : PassiveBriberyPenaltyResponseByCanon1377p1) : Prop :=
  match c.kind with
  | .officeDeprivation _ | .otherExpiatory _ => True
  | .censure _ => ∃ r, c.censureReview = some r ∧ r.penalty = c.proposedPenalty ∧
    r.warning.offender = c.facts.recipient ∧ r.warning.delict = c.facts.passiveDelict ∧
    CensureValidityRequirementByCanon1347 r.warning ∧
    r.contumacy.offender = c.facts.recipient ∧ r.contumacy.delict = c.facts.passiveDelict ∧
    r.reviewedContinuedContumacy ∧ ¬ ContumacyDepartedByCanon1347p2 r.contumacy

def PassiveBriberyPenaltyDurationAgreementByCanon1377p1 (c : PassiveBriberyPenaltyResponseByCanon1377p1) : Prop :=
  match c.kind with
  | .otherExpiatory descriptor => c.selectionReview.candidate.selectedPerpetualPenalty ↔ descriptor.duration = .perpetual
  | .officeDeprivation _ | .censure _ => True

def PassiveBriberyPenaltySelectionByCanon1377p1 (c : PassiveBriberyPenaltyResponseByCanon1377p1) : Prop :=
  let candidate := c.selectionReview.candidate
  candidate.offender = c.facts.recipient ∧ candidate.delict = c.facts.passiveDelict ∧
  candidate.selectedPenalty = c.proposedPenalty ∧ candidate.selectedKind = PassiveBriberyPenaltyClassByCanon1377p1 c.kind ∧
  PassiveBriberyPenaltyDurationAgreementByCanon1377p1 c ∧ candidate.qualifiedCompetentJudge ∧
  (RevisedIndeterminateSelectionScreenByCanon1349 c.selectionReview ∨
   (candidate.determination = .otherLawProvidesOtherwise ∧
    c.reviewedOtherLawSelection c.facts.recipient c.facts.passiveDelict c.proposedPenalty c.kind))

def PassiveBriberyPenaltyRouteByCanon1377p1 (c : PassiveBriberyPenaltyResponseByCanon1377p1) : Prop :=
  PassiveBriberyPenaltyDutyByCanon1377p1 c.facts ∧ PassiveBriberyPenaltySelectionByCanon1377p1 c ∧
  PassiveBriberyCensureConditionByCanon1377p1 c ∧
  c.reviewedPenaltyAppropriateAccordingToGravity c.facts.recipient c.facts.passiveDelict c.proposedPenalty c.kind

def PassiveBriberyPenaltyDutyFulfilledByCanon1377p1 (c : PassiveBriberyPenaltyResponseByCanon1377p1) : Prop :=
  PassiveBriberyPenaltyRouteByCanon1377p1 c ∧
  c.actualSelectedPenaltyImposed c.facts.recipient c.facts.passiveDelict c.proposedPenalty c.kind

theorem canon1377p1_2021_active_offer_requires_listed_penalty
    (c : EcclesialBriberyByCanon1377) (actual : BriberyOfferTriggerByCanon1377p1 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.giver c.activeDelict) :
    ActiveBriberyPenaltyDutyByCanon1377p1 c := ⟨actual, reviewed⟩

theorem canon1377p1_2021_passive_acceptance_requires_gravity_selected_penalty
    (c : EcclesialBriberyByCanon1377) (actual : BriberyAcceptanceTriggerByCanon1377p1 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.recipient c.passiveDelict) :
    PassiveBriberyPenaltyDutyByCanon1377p1 c := ⟨actual, reviewed⟩

theorem canon1377p1_active_penalty_excludes_c1336p5
    (c : ActiveBriberyPenaltyResponseByCanon1377p1) (route : ActiveBriberyPenaltyRouteByCanon1377p1 c) :
    c.descriptor.kind ≠ .dismissFromClericalState := route.2.1

theorem canon1377p1_active_penalty_preserves_outstanding_repair
    (c : ActiveBriberyPenaltyResponseByCanon1377p1) (harm : EventId)
    (repair : BriberyRepairObligationByCanon1377p1 c.facts .giver harm)
    (notRepaired : ¬ c.facts.actualReviewedSatisfactionOfRepairObligation c.facts.giver c.facts.activeDelict harm) :
    ActiveBriberyPenaltyDutyFulfilledByCanon1377p1 c → OutstandingBriberyRepairObligationByCanon1377p1 c.facts .giver harm :=
  fun _ => ⟨repair, notRepaired⟩

theorem canon1377p1_passive_penalty_preserves_outstanding_repair
    (c : PassiveBriberyPenaltyResponseByCanon1377p1) (harm : EventId)
    (repair : BriberyRepairObligationByCanon1377p1 c.facts .acceptor harm)
    (notRepaired : ¬ c.facts.actualReviewedSatisfactionOfRepairObligation c.facts.recipient c.facts.passiveDelict harm) :
    PassiveBriberyPenaltyDutyFulfilledByCanon1377p1 c → OutstandingBriberyRepairObligationByCanon1377p1 c.facts .acceptor harm :=
  fun _ => ⟨repair, notRepaired⟩

inductive ExcessChargePenaltyKindByCanon1377p2 where
  | monetaryFine (amount : Nat) (denomination : String)
  | other (kind : PassiveBriberyPenaltyKindByCanon1377p1)

def ExcessChargePenaltyClassByCanon1377p2 : ExcessChargePenaltyKindByCanon1377p2 → SanctionKind
  | .monetaryFine _ _ => .expiatory
  | .other kind => PassiveBriberyPenaltyClassByCanon1377p1 kind

structure ExcessChargePenaltyResponseByCanon1377p2 where
  facts : EcclesialExcessChargeByCanon1377p2
  proposedPenalty : EventId
  kind : ExcessChargePenaltyKindByCanon1377p2
  selectionReview : IndeterminatePenaltySelectionByCanon1349
  censureReview : Option PassiveBriberyCensureReviewByCanon1377p1
  reviewedOtherLawSelection : PhysicalPersonId → EventId → EventId → ExcessChargePenaltyKindByCanon1377p2 → Prop
  reviewedApplicableAndAppropriatePenalty : PhysicalPersonId → EventId → EventId → ExcessChargePenaltyKindByCanon1377p2 → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → ExcessChargePenaltyKindByCanon1377p2 → Prop

def ExcessChargePenaltyShapeByCanon1377p2 (c : ExcessChargePenaltyResponseByCanon1377p2) : Prop :=
  match c.kind with
  | .monetaryFine amount _ => 0 < amount ∧ ¬ c.selectionReview.candidate.selectedPerpetualPenalty
  | .other (.otherExpiatory descriptor) =>
    descriptor.kind ≠ .ecclesiasticalFine ∧
    (c.selectionReview.candidate.selectedPerpetualPenalty ↔ descriptor.duration = .perpetual)
  | .other (.officeDeprivation _) | .other (.censure _) => True

def ExcessChargeCensureConditionByCanon1377p2 (c : ExcessChargePenaltyResponseByCanon1377p2) : Prop :=
  match c.kind with
  | .other (.censure _) => ∃ r, c.censureReview = some r ∧ r.penalty = c.proposedPenalty ∧
    r.warning.offender = c.facts.offender ∧ r.warning.delict = c.facts.delict ∧
    CensureValidityRequirementByCanon1347 r.warning ∧
    r.contumacy.offender = c.facts.offender ∧ r.contumacy.delict = c.facts.delict ∧
    r.reviewedContinuedContumacy ∧ ¬ ContumacyDepartedByCanon1347p2 r.contumacy
  | _ => True

def ExcessChargePenaltySelectionByCanon1377p2 (c : ExcessChargePenaltyResponseByCanon1377p2) : Prop :=
  let candidate := c.selectionReview.candidate
  candidate.offender = c.facts.offender ∧ candidate.delict = c.facts.delict ∧
  candidate.selectedPenalty = c.proposedPenalty ∧ candidate.selectedKind = ExcessChargePenaltyClassByCanon1377p2 c.kind ∧
  candidate.qualifiedCompetentJudge ∧
  (RevisedIndeterminateSelectionScreenByCanon1349 c.selectionReview ∨
   (candidate.determination = .otherLawProvidesOtherwise ∧
    c.reviewedOtherLawSelection c.facts.offender c.facts.delict c.proposedPenalty c.kind))

def ExcessChargePenaltyRouteByCanon1377p2 (c : ExcessChargePenaltyResponseByCanon1377p2) : Prop :=
  ExcessChargePenaltyDutyByCanon1377p2 c.facts ∧ ExcessChargePenaltyShapeByCanon1377p2 c ∧
  ExcessChargePenaltySelectionByCanon1377p2 c ∧ ExcessChargeCensureConditionByCanon1377p2 c ∧
  c.reviewedApplicableAndAppropriatePenalty c.facts.offender c.facts.delict c.proposedPenalty c.kind

def ExcessChargePenaltyDutyFulfilledByCanon1377p2 (c : ExcessChargePenaltyResponseByCanon1377p2) : Prop :=
  ExcessChargePenaltyRouteByCanon1377p2 c ∧
  c.actualSelectedPenaltyImposed c.facts.offender c.facts.delict c.proposedPenalty c.kind

theorem canon1377p2_2021_actual_excess_charge_requires_appropriate_penalty
    (c : EcclesialExcessChargeByCanon1377p2) (trigger : ExcessChargeTriggerByCanon1377p2 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    ExcessChargePenaltyDutyByCanon1377p2 c := ⟨trigger, reviewed⟩

theorem canon1377p2_penalty_preserves_outstanding_repair
    (c : ExcessChargePenaltyResponseByCanon1377p2) (harm : EventId)
    (repair : ExcessChargeRepairObligationByCanon1377p2 c.facts harm)
    (notRepaired : ¬ c.facts.actualReviewedSatisfactionOfRepairObligation c.facts.offender c.facts.delict harm) :
    ExcessChargePenaltyDutyFulfilledByCanon1377p2 c →
      OutstandingExcessChargeRepairObligationByCanon1377p2 c.facts harm :=
  fun _ => ⟨repair, notRepaired⟩

inductive AbusePenaltyKindByCanon1378p1 where
  | deprivationOfCapacity (target : AbusedEcclesiasticalCapacityByCanon1378p1)
  | censure (kind : CensureKind)
  | otherExpiatory (descriptor : ExpiatoryPenaltyDescriptorByCanon1336)

def AbusePenaltyClassByCanon1378p1 : AbusePenaltyKindByCanon1378p1 → SanctionKind
  | .censure _ => .censure
  | .deprivationOfCapacity _ | .otherExpiatory _ => .expiatory

structure AbusePenaltyResponseByCanon1378p1 where
  facts : EcclesiasticalAbuseByCanon1378p1
  proposedPenalty : EventId
  kind : AbusePenaltyKindByCanon1378p1
  selectionReview : IndeterminatePenaltySelectionByCanon1349
  censureReview : Option PassiveBriberyCensureReviewByCanon1377p1
  reviewedOtherLawSelection : PhysicalPersonId → EventId → EventId → AbusePenaltyKindByCanon1378p1 → Prop
  reviewedPenaltyApplicableAccordingToConductGravity : PhysicalPersonId → EventId → EventId → AbuseConductByCanon1378p1 →
    EventId → AbusePenaltyKindByCanon1378p1 → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → AbusePenaltyKindByCanon1378p1 → Prop

def AbusePenaltyShapeByCanon1378p1 (c : AbusePenaltyResponseByCanon1378p1) : Prop :=
  match c.kind with
  | .deprivationOfCapacity target => target = c.facts.capacity ∨
    c.reviewedOtherLawSelection c.facts.offender c.facts.delict c.proposedPenalty c.kind
  | .censure _ => True
  | .otherExpiatory descriptor =>
    descriptor.kind ≠ .depriveOfficeOrFunction ∧ descriptor.kind ≠ .depriveDelegatedGovernancePower ∧
    (c.selectionReview.candidate.selectedPerpetualPenalty ↔ descriptor.duration = .perpetual)

def AbuseCensureConditionByCanon1378p1 (c : AbusePenaltyResponseByCanon1378p1) : Prop :=
  match c.kind with
  | .censure _ => ∃ r, c.censureReview = some r ∧ r.penalty = c.proposedPenalty ∧
    r.warning.offender = c.facts.offender ∧ r.warning.delict = c.facts.delict ∧
    CensureValidityRequirementByCanon1347 r.warning ∧
    r.contumacy.offender = c.facts.offender ∧ r.contumacy.delict = c.facts.delict ∧
    r.reviewedContinuedContumacy ∧ ¬ ContumacyDepartedByCanon1347p2 r.contumacy
  | _ => True

def AbusePenaltySelectionByCanon1378p1 (c : AbusePenaltyResponseByCanon1378p1) : Prop :=
  let candidate := c.selectionReview.candidate
  candidate.offender = c.facts.offender ∧ candidate.delict = c.facts.delict ∧
  candidate.selectedPenalty = c.proposedPenalty ∧ candidate.selectedKind = AbusePenaltyClassByCanon1378p1 c.kind ∧
  candidate.qualifiedCompetentJudge ∧
  (RevisedIndeterminateSelectionScreenByCanon1349 c.selectionReview ∨
   (candidate.determination = .otherLawProvidesOtherwise ∧
    c.reviewedOtherLawSelection c.facts.offender c.facts.delict c.proposedPenalty c.kind))

def AbusePenaltyRouteByCanon1378p1 (c : AbusePenaltyResponseByCanon1378p1) : Prop :=
  AbusePenaltyDutyByCanon1378p1 c.facts ∧ AbusePenaltyShapeByCanon1378p1 c ∧
  AbusePenaltySelectionByCanon1378p1 c ∧ AbuseCensureConditionByCanon1378p1 c ∧
  c.reviewedPenaltyApplicableAccordingToConductGravity c.facts.offender c.facts.delict c.facts.conduct c.facts.conductKind
    c.proposedPenalty c.kind

def AbusePenaltyDutyFulfilledByCanon1378p1 (c : AbusePenaltyResponseByCanon1378p1) : Prop :=
  AbusePenaltyRouteByCanon1378p1 c ∧
  c.actualSelectedPenaltyImposed c.facts.offender c.facts.delict c.proposedPenalty c.kind

def AbuseDeprivationOfSameCapacityRouteByCanon1378p1 (c : AbusePenaltyResponseByCanon1378p1) : Prop :=
  AbusePenaltyRouteByCanon1378p1 c ∧ c.kind = .deprivationOfCapacity c.facts.capacity

theorem canon1378p1_2021_actual_abuse_requires_gravity_selected_penalty
    (c : EcclesiasticalAbuseByCanon1378p1) (trigger : AbuseTriggerByCanon1378p1 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    AbusePenaltyDutyByCanon1378p1 c := ⟨trigger, reviewed⟩

theorem canon1378p1_2021_abuse_penalty_preserves_outstanding_repair
    (c : AbusePenaltyResponseByCanon1378p1) (harm : EventId)
    (repair : AbuseRepairObligationByCanon1378p1 c.facts harm)
    (notRepaired : ¬ c.facts.actualReviewedSatisfactionOfRepairObligation c.facts.offender c.facts.delict harm) :
    AbusePenaltyDutyFulfilledByCanon1378p1 c → OutstandingAbuseRepairObligationByCanon1378p1 c.facts harm :=
  fun _ => ⟨repair, notRepaired⟩

structure NegligentAbusePenaltyResponseByCanon1378p2 where
  facts : NegligentEcclesiasticalAbuseByCanon1378p2
  proposedPenalty : EventId
  descriptor : ExpiatoryPenaltyDescriptorByCanon1336
  reviewedApplicableJustPenalty : PhysicalPersonId → EventId → EventId → EventId →
    ExpiatoryPenaltyDescriptorByCanon1336 → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop

def NegligentAbusePenaltyRouteByCanon1378p2 (c : NegligentAbusePenaltyResponseByCanon1378p2) : Prop :=
  NegligentAbusePenaltyDutyByCanon1378p2 c.facts ∧ c.descriptor.kind ≠ .dismissFromClericalState ∧
  c.reviewedApplicableJustPenalty c.facts.offender c.facts.delict c.facts.conduct c.proposedPenalty c.descriptor

def NegligentAbusePenaltyDutyFulfilledByCanon1378p2 (c : NegligentAbusePenaltyResponseByCanon1378p2) : Prop :=
  NegligentAbusePenaltyRouteByCanon1378p2 c ∧
  c.actualSelectedPenaltyImposed c.facts.offender c.facts.delict c.proposedPenalty c.descriptor

theorem canon1378p2_2021_culpably_negligent_abuse_requires_listed_just_penalty
    (c : NegligentEcclesiasticalAbuseByCanon1378p2) (trigger : NegligentAbuseTriggerByCanon1378p2 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    NegligentAbusePenaltyDutyByCanon1378p2 c := ⟨trigger, reviewed⟩

theorem canon1378p2_2021_negligent_abuse_penalty_preserves_outstanding_repair
    (c : NegligentAbusePenaltyResponseByCanon1378p2) (subject : SubjectId) (harm : EventId)
    (repair : NegligentAbuseRepairObligationByCanon1378p2 c.facts subject harm)
    (notRepaired : ¬ c.facts.actualReviewedSatisfactionOfRepairObligation c.facts.offender c.facts.delict c.facts.conduct subject harm) :
    NegligentAbusePenaltyDutyFulfilledByCanon1378p2 c → OutstandingNegligentAbuseRepairObligationByCanon1378p2 c.facts subject harm :=
  fun _ => ⟨repair, notRepaired⟩

inductive RevisedAdditionalSacramentalPenaltyKindByCanon1379p2 where
  | censure (kind : CensureKind)
  | expiatory (descriptor : ExpiatoryPenaltyDescriptorByCanon1336)

def RevisedAdditionalSacramentalPenaltyClassByCanon1379p2 : RevisedAdditionalSacramentalPenaltyKindByCanon1379p2 → SanctionKind
  | .censure _ => .censure
  | .expiatory _ => .expiatory

structure RevisedAdditionalSacramentalPenaltyCaseByCanon1379p2 where
  facts : RevisedAutomaticCensureCaseByCanon1379p1
  proposedPenalty : EventId
  kind : RevisedAdditionalSacramentalPenaltyKindByCanon1379p2
  selectionReview : IndeterminatePenaltySelectionByCanon1349
  censureReview : Option PassiveBriberyCensureReviewByCanon1377p1
  reviewedSeparateAdditionalSanction : PhysicalPersonId → EventId → EventId → Prop
  knownBaselineAutomaticSanction : PhysicalPersonId → EventId → EventId → Prop
  reviewedOtherLawSelection : PhysicalPersonId → EventId → EventId → RevisedAdditionalSacramentalPenaltyKindByCanon1379p2 → Prop
  reviewedApplicableAdditionAccordingToDelictGravity : PhysicalPersonId → EventId → EventId → EventId →
    RevisedAdditionalSacramentalPenaltyKindByCanon1379p2 → Prop
  actualSelectedAdditionalPenaltyImposed : PhysicalPersonId → EventId → EventId → RevisedAdditionalSacramentalPenaltyKindByCanon1379p2 → Prop

def RevisedAdditionalSacramentalPenaltyKindConditionByCanon1379p2
    (c : RevisedAdditionalSacramentalPenaltyCaseByCanon1379p2) : Prop :=
  match c.kind with
  | .censure _ => ∃ review, c.censureReview = some review ∧ review.penalty = c.proposedPenalty ∧
    review.warning.offender = c.facts.offender ∧ review.warning.delict = c.facts.delict ∧
    CensureValidityRequirementByCanon1347 review.warning ∧
    review.contumacy.offender = c.facts.offender ∧ review.contumacy.delict = c.facts.delict ∧
    review.reviewedContinuedContumacy ∧ ¬ ContumacyDepartedByCanon1347p2 review.contumacy
  | .expiatory descriptor => c.selectionReview.candidate.selectedPerpetualPenalty ↔ descriptor.duration = .perpetual

def RevisedAdditionalSacramentalPenaltySelectionByCanon1379p2
    (c : RevisedAdditionalSacramentalPenaltyCaseByCanon1379p2) : Prop :=
  let candidate := c.selectionReview.candidate
  candidate.offender = c.facts.offender ∧ candidate.delict = c.facts.delict ∧
  candidate.selectedPenalty = c.proposedPenalty ∧
  candidate.selectedKind = RevisedAdditionalSacramentalPenaltyClassByCanon1379p2 c.kind ∧ candidate.qualifiedCompetentJudge ∧
  (RevisedIndeterminateSelectionScreenByCanon1349 c.selectionReview ∨
   (candidate.determination = .otherLawProvidesOtherwise ∧
    c.reviewedOtherLawSelection c.facts.offender c.facts.delict c.proposedPenalty c.kind))

def Canon1379p2AdditionalPenaltyRoute (c : RevisedAdditionalSacramentalPenaltyCaseByCanon1379p2) : Prop :=
  c.facts.reviewedActualListedOffense c.facts.offender c.facts.delict c.facts.act c.facts.conduct ∧
  c.reviewedSeparateAdditionalSanction c.facts.offender c.facts.delict c.proposedPenalty ∧
  ¬ c.knownBaselineAutomaticSanction c.facts.offender c.facts.delict c.proposedPenalty ∧
  RevisedAdditionalSacramentalPenaltySelectionByCanon1379p2 c ∧
  RevisedAdditionalSacramentalPenaltyKindConditionByCanon1379p2 c ∧
  c.reviewedApplicableAdditionAccordingToDelictGravity c.facts.offender c.facts.delict c.facts.act c.proposedPenalty c.kind

def RevisedAdditionalSacramentalPenaltyActuallyImposedByCanon1379p2
    (c : RevisedAdditionalSacramentalPenaltyCaseByCanon1379p2) : Prop :=
  Canon1379p2AdditionalPenaltyRoute c ∧
  c.actualSelectedAdditionalPenaltyImposed c.facts.offender c.facts.delict c.proposedPenalty c.kind

theorem canon1379p2_2021_gravity_allows_reviewed_additional_penalty
    (c : RevisedAdditionalSacramentalPenaltyCaseByCanon1379p2)
    (offense : c.facts.reviewedActualListedOffense c.facts.offender c.facts.delict c.facts.act c.facts.conduct)
    (separate : c.reviewedSeparateAdditionalSanction c.facts.offender c.facts.delict c.proposedPenalty)
    (notBaseline : ¬ c.knownBaselineAutomaticSanction c.facts.offender c.facts.delict c.proposedPenalty)
    (selection : RevisedAdditionalSacramentalPenaltySelectionByCanon1379p2 c)
    (kind : RevisedAdditionalSacramentalPenaltyKindConditionByCanon1379p2 c)
    (applicable : c.reviewedApplicableAdditionAccordingToDelictGravity c.facts.offender c.facts.delict c.facts.act c.proposedPenalty c.kind) :
    Canon1379p2AdditionalPenaltyRoute c :=
  ⟨offense, separate, notBaseline, selection, kind, applicable⟩

theorem canon1379p2_2021_excommunication_included_with_reviewed_censure_conditions
    (c : RevisedAdditionalSacramentalPenaltyCaseByCanon1379p2) (excommunication : c.kind = .censure .excommunication)
    (route : Canon1379p2AdditionalPenaltyRoute c) :
    c.kind = .censure .excommunication ∧ RevisedAdditionalSacramentalPenaltyKindConditionByCanon1379p2 c :=
  ⟨excommunication, route.2.2.2.2.1⟩

structure ProhibitedRecipientAdministrationByCanon1379p4 where
  minister : PhysicalPersonId
  recipient : PhysicalPersonId
  delict : EventId
  administration : EventId
  sacrament : Sacrament
  actualSacramentAdministration : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Sacrament → Prop
  actualDeliberateAdministrationKnowingProhibition : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Sacrament → Prop
  reviewedEffectiveProhibitionOnReceipt : PhysicalPersonId → EventId → Sacrament → Prop
  knownApplicableException : PhysicalPersonId → EventId → PhysicalPersonId → Sacrament → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop

def DeliberateProhibitedRecipientOffenseByCanon1379p4 (c : ProhibitedRecipientAdministrationByCanon1379p4) : Prop :=
  c.actualSacramentAdministration c.minister c.delict c.administration c.recipient c.sacrament ∧
  c.actualDeliberateAdministrationKnowingProhibition c.minister c.delict c.administration c.recipient c.sacrament ∧
  c.reviewedEffectiveProhibitionOnReceipt c.recipient c.administration c.sacrament ∧
  ¬ c.knownApplicableException c.minister c.administration c.recipient c.sacrament

def ProhibitedRecipientSuspensionDutyByCanon1379p4 (c : ProhibitedRecipientAdministrationByCanon1379p4) : Prop :=
  DeliberateProhibitedRecipientOffenseByCanon1379p4 c ∧ c.reviewedGeneralPenaltyConditions c.minister c.delict

structure ProhibitedRecipientPenaltyResponseByCanon1379p4 where
  facts : ProhibitedRecipientAdministrationByCanon1379p4
  suspension : EventId
  additional : EventId
  additionalDescriptor : ExpiatoryPenaltyDescriptorByCanon1336
  reviewedApplicableSuspension : PhysicalPersonId → EventId → EventId → Prop
  actualSuspensionImposed : PhysicalPersonId → EventId → EventId → Prop
  reviewedApplicableAdditionalPenalty : PhysicalPersonId → EventId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop
  actualAdditionalPenaltyImposedWithSuspension : PhysicalPersonId → EventId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop

def ProhibitedRecipientSuspensionRouteByCanon1379p4 (c : ProhibitedRecipientPenaltyResponseByCanon1379p4) : Prop :=
  ProhibitedRecipientSuspensionDutyByCanon1379p4 c.facts ∧
  c.reviewedApplicableSuspension c.facts.minister c.facts.delict c.suspension

def ProhibitedRecipientSuspensionDutyFulfilledByCanon1379p4 (c : ProhibitedRecipientPenaltyResponseByCanon1379p4) : Prop :=
  ProhibitedRecipientSuspensionRouteByCanon1379p4 c ∧
  c.actualSuspensionImposed c.facts.minister c.facts.delict c.suspension

def ProhibitedRecipientAdditionalPenaltyPermittedByCanon1379p4 (c : ProhibitedRecipientPenaltyResponseByCanon1379p4) : Prop :=
  ProhibitedRecipientSuspensionRouteByCanon1379p4 c ∧ c.additional ≠ c.suspension ∧
  c.additionalDescriptor.kind ≠ .dismissFromClericalState ∧
  c.reviewedApplicableAdditionalPenalty c.facts.minister c.facts.delict c.suspension c.additional c.additionalDescriptor

def ProhibitedRecipientAdditionalPenaltyActuallyImposedByCanon1379p4 (c : ProhibitedRecipientPenaltyResponseByCanon1379p4) : Prop :=
  ProhibitedRecipientAdditionalPenaltyPermittedByCanon1379p4 c ∧ ProhibitedRecipientSuspensionDutyFulfilledByCanon1379p4 c ∧
  c.actualAdditionalPenaltyImposedWithSuspension c.facts.minister c.facts.delict c.suspension c.additional c.additionalDescriptor

theorem canon1379p4_2021_deliberate_administration_requires_suspension
    (c : ProhibitedRecipientAdministrationByCanon1379p4) (offense : DeliberateProhibitedRecipientOffenseByCanon1379p4 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.minister c.delict) :
    ProhibitedRecipientSuspensionDutyByCanon1379p4 c := ⟨offense, reviewed⟩

theorem canon1379p4_2021_addition_keeps_suspension_and_excludes_c1336p5
    (c : ProhibitedRecipientPenaltyResponseByCanon1379p4) (permitted : ProhibitedRecipientAdditionalPenaltyPermittedByCanon1379p4 c) :
    ProhibitedRecipientSuspensionRouteByCanon1379p4 c ∧ c.additionalDescriptor.kind ≠ .dismissFromClericalState :=
  ⟨permitted.1, permitted.2.2.1⟩

-- Section 2 refers back to §1 cases and supplies an additional penalty
-- possibility. The residual exception covers those cases under the §1 tags.
inductive RevisedSpecificSacramentalCaseByCanon1379p5 where
  | eucharisticAttempt | incapablePenance | attemptedOrdination | prohibitedAdministration | accompliceAbsolution

structure RevisedSacramentSimulationByCanon1379p5 where
  offender : PhysicalPersonId
  delict : EventId
  simulationAct : EventId
  sacrament : Sacrament
  actualSimulationAsPersonAdministering : PhysicalPersonId → EventId → EventId → Sacrament → Prop
  reviewedOutsideListedCases : PhysicalPersonId → EventId → EventId → Prop
  knownSpecificCase : PhysicalPersonId → EventId → EventId → RevisedSpecificSacramentalCaseByCanon1379p5 → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  reviewedApplicableJustPenalty : PhysicalPersonId → EventId → EventId → EventId → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → Prop

def SimulatedSacramentOffenseByCanon1379p5 (c : RevisedSacramentSimulationByCanon1379p5) : Prop :=
  c.actualSimulationAsPersonAdministering c.offender c.delict c.simulationAct c.sacrament ∧
  c.reviewedOutsideListedCases c.offender c.delict c.simulationAct ∧
  ∀ kind, ¬ c.knownSpecificCase c.offender c.delict c.simulationAct kind

def RevisedSimulationJustPenaltyDutyByCanon1379p5 (c : RevisedSacramentSimulationByCanon1379p5) : Prop :=
  SimulatedSacramentOffenseByCanon1379p5 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict

def RevisedSimulationJustPenaltyFulfilledByCanon1379p5 (c : RevisedSacramentSimulationByCanon1379p5) : Prop :=
  RevisedSimulationJustPenaltyDutyByCanon1379p5 c ∧ ∃ penalty,
    c.reviewedApplicableJustPenalty c.offender c.delict c.simulationAct penalty ∧
    c.actualSelectedPenaltyImposed c.offender c.delict penalty

theorem canon1379p5_2021_simulation_outside_specific_cases_requires_just_penalty
    (c : RevisedSacramentSimulationByCanon1379p5) (offense : SimulatedSacramentOffenseByCanon1379p5 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    RevisedSimulationJustPenaltyDutyByCanon1379p5 c := ⟨offense, reviewed⟩

theorem canon1379p5_2021_known_specific_same_act_excludes_residual_simulation
    (c : RevisedSacramentSimulationByCanon1379p5) (kind : RevisedSpecificSacramentalCaseByCanon1379p5)
    (specific : c.knownSpecificCase c.offender c.delict c.simulationAct kind) :
    ¬ SimulatedSacramentOffenseByCanon1379p5 c := fun offense => offense.2.2 kind specific

/-! Consequence layer for the listed c.1371 offenses. This records the
statutory response conditionally on an established trigger; it does not
establish the underlying duty, offense, imputability, or procedural validity. -/
inductive RevisedDisobediencePenaltyKindByCanon1371p1 where
  | censure
  | officeDeprivation
  | otherExpiatoryPenalty (descriptor : ExpiatoryPenaltyDescriptorByCanon1336)

structure RevisedDisobediencePenaltyCandidateByCanon1371p1 where
  offense : EcclesialObligationOffensesByCanon1371
  proposedPenalty : EventId
  kind : RevisedDisobediencePenaltyKindByCanon1371p1
  reviewedPenaltyAppropriateAccordingToGravity : PhysicalPersonId → EventId → EventId →
    RevisedDisobediencePenaltyKindByCanon1371p1 → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → RevisedDisobediencePenaltyKindByCanon1371p1 → Prop

def RevisedDisobediencePenaltyKindAvailableByCanon1371p1 : RevisedDisobediencePenaltyKindByCanon1371p1 → Prop
  | .censure | .officeDeprivation => True
  | .otherExpiatoryPenalty descriptor => descriptor.kind ≠ .dismissFromClericalState

def RevisedDisobediencePenaltyDutyByCanon1371p1 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  DisobedienceTriggerByCanon1371p1 c

def RevisedDisobediencePenaltyCandidateAvailableByCanon1371p1 (c : RevisedDisobediencePenaltyCandidateByCanon1371p1) : Prop :=
  RevisedDisobediencePenaltyDutyByCanon1371p1 c.offense ∧ RevisedDisobediencePenaltyKindAvailableByCanon1371p1 c.kind ∧
  c.reviewedPenaltyAppropriateAccordingToGravity c.offense.disobedienceReview.offender c.offense.disobedienceReview.delict
    c.proposedPenalty c.kind

def RevisedDisobediencePenaltyDutyFulfilledByCanon1371p1 (c : RevisedDisobediencePenaltyCandidateByCanon1371p1) : Prop :=
  RevisedDisobediencePenaltyCandidateAvailableByCanon1371p1 c ∧
  c.actualSelectedPenaltyImposed c.offense.disobedienceReview.offender c.offense.disobedienceReview.delict c.proposedPenalty c.kind

theorem canon1371p1_2021_warned_disobedience_requires_gravity_appropriate_listed_penalty
    (c : EcclesialObligationOffensesByCanon1371) (offense : DisobedienceTriggerByCanon1371p1 c) :
    RevisedDisobediencePenaltyDutyByCanon1371p1 c := offense

theorem canon1371p1_2021_reviewed_listed_gravity_appropriate_candidate_is_available
    (c : RevisedDisobediencePenaltyCandidateByCanon1371p1)
    (duty : RevisedDisobediencePenaltyDutyByCanon1371p1 c.offense)
    (kind : RevisedDisobediencePenaltyKindAvailableByCanon1371p1 c.kind)
    (appropriate : c.reviewedPenaltyAppropriateAccordingToGravity c.offense.disobedienceReview.offender c.offense.disobedienceReview.delict
      c.proposedPenalty c.kind) :
    RevisedDisobediencePenaltyCandidateAvailableByCanon1371p1 c := ⟨duty, kind, appropriate⟩

/-- C.1371 §2 refers specifically to §§2–4 of c.1336; the listed penalty
selection remains a supplied, case-specific reviewed consequence. -/
structure RevisedPenalObligationPenaltyCandidateByCanon1371p2 where
  offense : EcclesialObligationOffensesByCanon1371
  proposedPenalty : EventId
  descriptor : ExpiatoryPenaltyDescriptorByCanon1336
  reviewedPenaltyConditions : PhysicalPersonId -> EventId -> EventId -> ExpiatoryPenaltyDescriptorByCanon1336 -> Prop
  actualSelectedPenaltyImposed : PhysicalPersonId -> EventId -> EventId -> ExpiatoryPenaltyDescriptorByCanon1336 -> Prop

def RevisedPenalObligationPenaltyDutyByCanon1371p2 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  PenalObligationViolationByCanon1371p2 c

def RevisedPenalObligationPenaltyCandidateAvailableByCanon1371p2 (c : RevisedPenalObligationPenaltyCandidateByCanon1371p2) : Prop :=
  RevisedPenalObligationPenaltyDutyByCanon1371p2 c.offense /\ c.descriptor.kind ≠ .dismissFromClericalState /\
  c.reviewedPenaltyConditions c.offense.penalObligationReview.offender c.offense.penalObligationReview.delict c.proposedPenalty c.descriptor

def RevisedPenalObligationPenaltyDutyFulfilledByCanon1371p2 (c : RevisedPenalObligationPenaltyCandidateByCanon1371p2) : Prop :=
  RevisedPenalObligationPenaltyCandidateAvailableByCanon1371p2 c /\
  c.actualSelectedPenaltyImposed c.offense.penalObligationReview.offender c.offense.penalObligationReview.delict c.proposedPenalty c.descriptor

theorem canon1371p2_2021_penal_obligation_violation_requires_listed_penalty
    (c : EcclesialObligationOffensesByCanon1371) (offense : PenalObligationViolationByCanon1371p2 c) :
    RevisedPenalObligationPenaltyDutyByCanon1371p2 c := offense

structure RevisedPerjuryPenaltyCandidateByCanon1371p3 where
  offense : EcclesialObligationOffensesByCanon1371
  proposedPenalty : EventId
  reviewedJustPenalty : PhysicalPersonId → EventId → EventId → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → Prop

def RevisedPerjuryPenaltyDutyByCanon1371p3 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  PerjuryTriggerByCanon1371p3 c

def RevisedPerjuryPenaltyDutyFulfilledByCanon1371p3 (c : RevisedPerjuryPenaltyCandidateByCanon1371p3) : Prop :=
  RevisedPerjuryPenaltyDutyByCanon1371p3 c.offense ∧
  c.reviewedJustPenalty c.offense.perjuryReview.offender c.offense.perjuryReview.delict c.proposedPenalty ∧
  c.actualSelectedPenaltyImposed c.offense.perjuryReview.offender c.offense.perjuryReview.delict c.proposedPenalty

theorem canon1371p3_2021_perjury_in_assertion_or_promise_requires_just_penalty
    (c : EcclesialObligationOffensesByCanon1371) (offense : PerjuryTriggerByCanon1371p3 c) :
    RevisedPerjuryPenaltyDutyByCanon1371p3 c := offense

structure RevisedPontificalSecretPenaltyCandidateByCanon1371p4 where
  offense : EcclesialObligationOffensesByCanon1371
  proposedPenalty : EventId
  descriptor : ExpiatoryPenaltyDescriptorByCanon1336
  reviewedPenaltyConditions : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop

def RevisedPontificalSecretPenaltyDutyByCanon1371p4 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  PontificalSecretViolationByCanon1371p4 c

def RevisedPontificalSecretPenaltyCandidateAvailableByCanon1371p4 (c : RevisedPontificalSecretPenaltyCandidateByCanon1371p4) : Prop :=
  RevisedPontificalSecretPenaltyDutyByCanon1371p4 c.offense ∧ c.descriptor.kind ≠ .dismissFromClericalState ∧
  c.reviewedPenaltyConditions c.offense.pontificalSecretReview.offender c.offense.pontificalSecretReview.delict c.proposedPenalty c.descriptor

def RevisedPontificalSecretPenaltyDutyFulfilledByCanon1371p4 (c : RevisedPontificalSecretPenaltyCandidateByCanon1371p4) : Prop :=
  RevisedPontificalSecretPenaltyCandidateAvailableByCanon1371p4 c ∧
  c.actualSelectedPenaltyImposed c.offense.pontificalSecretReview.offender c.offense.pontificalSecretReview.delict c.proposedPenalty c.descriptor

theorem canon1371p4_2021_violation_of_actual_pontifical_secret_requires_listed_penalty
    (c : EcclesialObligationOffensesByCanon1371) (offense : PontificalSecretViolationByCanon1371p4 c) :
    RevisedPontificalSecretPenaltyDutyByCanon1371p4 c := offense

theorem canon1371p4_2019_instruction_excluded_information_has_no_source_trigger
    (c : EcclesialObligationOffensesByCanon1371) (excluded : ExcludedPontificalSecretBy2019Instruction c.pontificalSecretReview) :
    ¬ PontificalSecretViolationByCanon1371p4 c := fun offense => offense.2.2.1 excluded

inductive NonexecutionPenaltyKindByCanon1371p5 where
  | censure | otherJustPenalty
  deriving DecidableEq

structure NonexecutionPenaltyCandidateByCanon1371p5 where
  offense : EcclesialObligationOffensesByCanon1371
  proposedPenalty : EventId
  kind : NonexecutionPenaltyKindByCanon1371p5
  reviewedJustPenalty : PhysicalPersonId → EventId → EventId → NonexecutionPenaltyKindByCanon1371p5 → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → NonexecutionPenaltyKindByCanon1371p5 → Prop

def NonexecutionPenaltyDutyByCanon1371p5 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  NonexecutionTriggerByCanon1371p5 c

def NonexecutionPenaltyDutyFulfilledByCanon1371p5 (c : NonexecutionPenaltyCandidateByCanon1371p5) : Prop :=
  NonexecutionPenaltyDutyByCanon1371p5 c.offense ∧
  c.reviewedJustPenalty c.offense.executionDutyReview.offender c.offense.executionDutyReview.delict c.proposedPenalty c.kind ∧
  c.actualSelectedPenaltyImposed c.offense.executionDutyReview.offender c.offense.executionDutyReview.delict c.proposedPenalty c.kind

theorem canon1371p5_2021_breach_of_executable_sentence_or_penal_decree_requires_just_penalty
    (c : EcclesialObligationOffensesByCanon1371) (offense : NonexecutionTriggerByCanon1371p5 c) :
    NonexecutionPenaltyDutyByCanon1371p5 c := offense

/-- The primary penalty is selected from c.1336 sections 2--4.
Additional penalties follow a separately reviewed gravity-specific
assessment of the omission, and must be distinct from the primary one.
The reviewed set can be empty only when that assessment establishes no
additional requirement; no absence of a record is used as a finding. -/
structure RevisedReportingFailurePenaltyCaseByCanon1371p6 where
  offense : EcclesialObligationOffensesByCanon1371
  proposedPrimaryPenalty : EventId
  selectedDescriptor : ExpiatoryPenaltyDescriptorByCanon1336
  reviewedAppropriatePrimaryPenalty : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop
  actualPrimaryPenaltyImposed : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop
  requiredAdditionalPenalties : EventId → Prop
  reviewedAdditionalPenaltySetAccordingToGravity : PhysicalPersonId → EventId → EventId → (EventId → Prop) → Prop
  actualAdditionalPenaltyImposed : PhysicalPersonId → EventId → EventId → Prop

def RevisedReportingFailurePenaltyDutyByCanon1371p6 (c : EcclesialObligationOffensesByCanon1371) : Prop :=
  FailureToReportTriggerByCanon1371p6 c

def RevisedReportingFailurePrimaryPenaltyAvailableByCanon1371p6
    (c : RevisedReportingFailurePenaltyCaseByCanon1371p6) : Prop :=
  RevisedReportingFailurePenaltyDutyByCanon1371p6 c.offense ∧
  c.selectedDescriptor.kind ≠ .dismissFromClericalState ∧
  c.reviewedAppropriatePrimaryPenalty c.offense.reportingFailureReview.offender
    c.offense.reportingFailureReview.omissionDelict c.proposedPrimaryPenalty c.selectedDescriptor

def RevisedReportingFailurePenaltyDutyFulfilledByCanon1371p6
    (c : RevisedReportingFailurePenaltyCaseByCanon1371p6) : Prop :=
  RevisedReportingFailurePrimaryPenaltyAvailableByCanon1371p6 c ∧
  c.actualPrimaryPenaltyImposed c.offense.reportingFailureReview.offender
    c.offense.reportingFailureReview.omissionDelict c.proposedPrimaryPenalty c.selectedDescriptor ∧
  c.reviewedAdditionalPenaltySetAccordingToGravity c.offense.reportingFailureReview.offender
    c.offense.reportingFailureReview.omissionDelict c.proposedPrimaryPenalty c.requiredAdditionalPenalties ∧
  (∀ additional, c.requiredAdditionalPenalties additional →
     additional ≠ c.proposedPrimaryPenalty ∧
     c.actualAdditionalPenaltyImposed c.offense.reportingFailureReview.offender
       c.offense.reportingFailureReview.omissionDelict additional)

theorem canon1371p6_2021_negligent_failure_to_report_requires_listed_penalty
    (c : EcclesialObligationOffensesByCanon1371) (offense : FailureToReportTriggerByCanon1371p6 c) :
    RevisedReportingFailurePenaltyDutyByCanon1371p6 c := offense

theorem canon1371p6_required_additional_penalty_must_be_distinct_and_imposed
    (c : RevisedReportingFailurePenaltyCaseByCanon1371p6) (additional : EventId)
    (fulfilled : RevisedReportingFailurePenaltyDutyFulfilledByCanon1371p6 c)
    (required : c.requiredAdditionalPenalties additional) :
    additional ≠ c.proposedPrimaryPenalty ∧
      c.actualAdditionalPenaltyImposed c.offense.reportingFailureReview.offender
        c.offense.reportingFailureReview.omissionDelict additional :=
  fulfilled.2.2.2 additional required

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
    (c : EcclesialLibertyPenaltyByCanon1372) (fulfilled : RevisedLibertyInterferencePenaltyDutyFulfilledByCanon1372 c) :
    c.descriptor.kind ≠ .dismissFromClericalState := fulfilled.1.2.1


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

-- The revised item explicitly references the three censure canons.
def CensureReferenceByCanon1312p1i1 (canon : Nat) : Prop :=
  canon = 1331 ∨ canon = 1332 ∨ canon = 1333

theorem canon1312p1i1_censure_references :
    CensureReferenceByCanon1312p1i1 1331 ∧
      CensureReferenceByCanon1312p1i1 1332 ∧
      CensureReferenceByCanon1312p1i1 1333 := by
  simp [CensureReferenceByCanon1312p1i1]

theorem canon1312p1i2_expiatory_penalties_are_the_other_principal_class :
    PrincipalClassOfSanctionByCanon1312p1 .expiatory = some .expiatoryPenalty := rfl

def ExpiatoryReferenceByCanon1312p1i2 (canon : Nat) : Prop :=
  canon = 1336

theorem canon1312p1i2_expiatory_reference :
    ExpiatoryReferenceByCanon1312p1i2 1336 := rfl

/-! The original c.1312 has the same two principal classes and cites
cc.1331–1333 and c.1336. The historical witness theorems keep these source
references explicit and leave the two other measures outside that pair. -/
def OriginalSanctionClassByCanon1312 (kind : SanctionKind) :
    Option PrincipalPenalClassByCanon1312p1 :=
  PrincipalClassOfSanctionByCanon1312p1 kind

def OriginalCensureReferenceByCanon1312 (canon : Nat) : Prop :=
  canon = 1331 ∨ canon = 1332 ∨ canon = 1333

def OriginalExpiatoryReferenceByCanon1312 (canon : Nat) : Prop :=
  canon = 1336

theorem canon1312p1_1983_two_principal_classes_distinct :
    OriginalSanctionClassByCanon1312 .censure ≠
      OriginalSanctionClassByCanon1312 .expiatory ∧
    OriginalSanctionClassByCanon1312 .penalRemedy = none ∧
    OriginalSanctionClassByCanon1312 .penance = none := by
  decide

theorem canon1312p1i1_1983_censure_class_and_references :
    OriginalSanctionClassByCanon1312 .censure = some .medicinalCensure ∧
      OriginalCensureReferenceByCanon1312 1331 ∧
      OriginalCensureReferenceByCanon1312 1332 ∧
      OriginalCensureReferenceByCanon1312 1333 := by
  simp [OriginalSanctionClassByCanon1312, PrincipalClassOfSanctionByCanon1312p1,
    OriginalCensureReferenceByCanon1312]

theorem canon1312p1i2_1983_expiatory_class_and_reference :
    OriginalSanctionClassByCanon1312 .expiatory = some .expiatoryPenalty ∧
      OriginalExpiatoryReferenceByCanon1312 1336 := by
  simp [OriginalSanctionClassByCanon1312, PrincipalClassOfSanctionByCanon1312p1,
    OriginalExpiatoryReferenceByCanon1312]

theorem canon1312p2_1983_other_expiatory_penalty_requires_law_deprivation_and_purpose
    (c : OtherExpiatoryPenaltyByCanon1312p2)
    (law : c.constitutedByLaw = true)
    (faithful : c.targetIsChristianFaithful = true)
    (deprivation : c.deprivesSpiritualOrTemporalGood = true)
    (purpose : c.consistentWithSupernaturalPurpose = true) :
    OtherExpiatoryPenaltyPermittedByCanon1312p2 c :=
  ⟨law, faithful, deprivation, purpose⟩

theorem canon1312p3_1983_remedy_and_penance_emphasized_purposes :
    PurposeEmphasizedForPenalRemedyByCanon1312p3 = .preventOffenses ∧
      PurposeEmphasizedForPenanceByCanon1312p3 .substituteForPenalty ∧
      PurposeEmphasizedForPenanceByCanon1312p3 .increasePenalty ∧
      ¬ PurposeEmphasizedForPenanceByCanon1312p3 .preventOffenses := by
  simp [PurposeEmphasizedForPenalRemedyByCanon1312p3, PurposeEmphasizedForPenanceByCanon1312p3]

theorem canon1331p1_excommunication_prohibits_each_enumerated_act
    (c : ExcommunicationDispositionByCanon1331)
    (act : ExcommunicationForbiddenActByCanon1331p1)
    (incurred : ExcommunicatedByCanon1331p1 c) : ProhibitedActByCanon1331p1 c act := incurred

theorem canon1331p1i1_2021_eucharist_and_other_sacraments_prohibited
    (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    ProhibitedActByCanon1331p1 c .celebrateEucharisticSacrifice ∧
      ProhibitedActByCanon1331p1 c .celebrateOtherSacrament :=
  ⟨bound, bound⟩

theorem canon1331p1i2_2021_receiving_sacraments_prohibited
    (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    ProhibitedActByCanon1331p1 c .receiveSacraments :=
  bound

theorem canon1331p1i3_2021_sacramental_administration_and_other_worship_celebration_prohibited
    (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    ProhibitedActByCanon1331p1 c .administerSacramental ∧
      ProhibitedActByCanon1331p1 c .celebrateOtherLiturgicalWorshipCeremony :=
  ⟨bound, bound⟩

structure ActiveParticipationCaseByCanon1331p1i4 where
  celebrationPreviouslyListedInCanon1331p1 : Prop
  activeParticipationInThisCelebration : Prop

def ActiveParticipationProhibitedByCanon1331p1i4
    (c : ExcommunicationDispositionByCanon1331)
    (participation : ActiveParticipationCaseByCanon1331p1i4) : Prop :=
  ExcommunicatedByCanon1331p1 c ∧ participation.celebrationPreviouslyListedInCanon1331p1 ∧
    participation.activeParticipationInThisCelebration

theorem canon1331p1i4_2021_active_participation_in_listed_celebration_prohibited
    (c : ExcommunicationDispositionByCanon1331)
    (participation : ActiveParticipationCaseByCanon1331p1i4)
    (bound : ExcommunicatedByCanon1331p1 c)
    (listed : participation.celebrationPreviouslyListedInCanon1331p1)
    (activePart : participation.activeParticipationInThisCelebration) :
    ActiveParticipationProhibitedByCanon1331p1i4 c participation :=
  ⟨bound, listed, activePart⟩

theorem canon1331p1i4_2021_nonlisted_or_nonactive_outside_this_prohibition
    (c : ExcommunicationDispositionByCanon1331)
    (participation : ActiveParticipationCaseByCanon1331p1i4)
    (outside : ¬ participation.celebrationPreviouslyListedInCanon1331p1 ∨
      ¬ participation.activeParticipationInThisCelebration) :
    ¬ ActiveParticipationProhibitedByCanon1331p1i4 c participation := by
  intro prohibited
  rcases outside with unlisted | nonactive
  · exact unlisted prohibited.2.1
  · exact nonactive prohibited.2.2

theorem canon1331p1i5_2021_ecclesiastical_offices_duties_ministries_functions_prohibited
    (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    ProhibitedActByCanon1331p1 c .exerciseEcclesiasticalOffice ∧
      ProhibitedActByCanon1331p1 c .exerciseEcclesiasticalDuty ∧
      ProhibitedActByCanon1331p1 c .exerciseEcclesiasticalMinistry ∧
      ProhibitedActByCanon1331p1 c .exerciseEcclesiasticalFunction :=
  ⟨bound, bound, bound, bound⟩

theorem canon1331p1i6_2021_governance_acts_prohibited
    (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    ProhibitedActByCanon1331p1 c .performGovernanceAct :=
  bound

theorem canon1331p1_without_current_excommunication_no_enumerated_act_prohibition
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

structure ReparationCompulsionCaseByCanon1361p4 where
  remission : RemissionFormByCanon1361
  compellingOrdinary : SubjectId
  proposedPenalty : EventId
  descriptor : ExpiatoryPenaltyDescriptorByCanon1336
  actualReparationOrRestitutionStillDue : PhysicalPersonId → EventId → Prop
  qualifiedOrdinaryToCompel : SubjectId → PhysicalPersonId → EventId → EventId → Prop
  candidateApplicableAndSuitableToUrgeRepair : SubjectId → PhysicalPersonId → EventId → EventId →
    ExpiatoryPenaltyDescriptorByCanon1336 → Prop
  actualCensureRemittedUnderCanon1358p1 : PhysicalPersonId → EventId → ActId → Prop

def ReparationCompulsionCandidateByCanon1361p4 (c : ReparationCompulsionCaseByCanon1361p4) : Prop :=
  Canon1336ParagraphOfPenaltyKind c.descriptor.kind = .prescription ∨
  Canon1336ParagraphOfPenaltyKind c.descriptor.kind = .prohibition ∨
  Canon1336ParagraphOfPenaltyKind c.descriptor.kind = .deprivation

/-- A permitted candidate to urge remaining reparation or restitution;
the local permission does not assert actual imposition. -/
def ReparationMayBeCompelledByCanon1361p4 (c : ReparationCompulsionCaseByCanon1361p4) : Prop :=
  c.remission.reparation.penaltyForDelict c.remission.base.recipient c.remission.reparation.delict
    c.remission.base.penalty ∧
  c.actualReparationOrRestitutionStillDue c.remission.base.recipient c.remission.reparation.delict ∧
  c.qualifiedOrdinaryToCompel c.compellingOrdinary c.remission.base.recipient c.remission.reparation.delict
    c.proposedPenalty ∧
  ReparationCompulsionCandidateByCanon1361p4 c ∧
  c.candidateApplicableAndSuitableToUrgeRepair c.compellingOrdinary c.remission.base.recipient
    c.remission.reparation.delict c.proposedPenalty c.descriptor

def ReparationMayBeCompelledAfterCensureRemissionByCanon1361p4 (c : ReparationCompulsionCaseByCanon1361p4) : Prop :=
  c.actualCensureRemittedUnderCanon1358p1 c.remission.base.recipient c.remission.base.penalty
    c.remission.base.proposedRemission ∧ ReparationMayBeCompelledByCanon1361p4 c

theorem canon1361p4_reparation_can_be_compelled_even_after_censure_is_remitted
    (c : ReparationCompulsionCaseByCanon1361p4)
    (remitted : c.actualCensureRemittedUnderCanon1358p1 c.remission.base.recipient c.remission.base.penalty
      c.remission.base.proposedRemission)
    (compulsion : ReparationMayBeCompelledByCanon1361p4 c) :
    ReparationMayBeCompelledAfterCensureRemissionByCanon1361p4 c := ⟨remitted, compulsion⟩

theorem canon1361p4_dismissal_not_in_referenced_paragraphs
    (c : ReparationCompulsionCaseByCanon1361p4) (dismissal : c.descriptor.kind = .dismissFromClericalState) :
    ¬ ReparationMayBeCompelledByCanon1361p4 c := by
  intro allowed
  have candidate := allowed.2.2.2.1
  simp [ReparationCompulsionCandidateByCanon1361p4, dismissal, Canon1336ParagraphOfPenaltyKind] at candidate

/-- Invalidation as a consequence of this particular listed prohibition
is excluded. The act may independently fail another validity requirement. -/
def NullityExcludedFromReferencedProhibitionByCanon1338p5
    (kind : ExpiatoryPenaltyKindByCanon1336) : Prop :=
  Canon1336ParagraphOfPenaltyKind kind = .prohibition

theorem canon1338p5_c1336_prohibition_is_never_under_penalty_of_nullity
    (kind : ExpiatoryPenaltyKindByCanon1336)
    (listed : Canon1336ParagraphOfPenaltyKind kind = .prohibition) :
    NullityExcludedFromReferencedProhibitionByCanon1338p5 kind := listed

theorem canon1338p5_nonprohibition_outside_this_exclusion
    (kind : ExpiatoryPenaltyKindByCanon1336)
    (notListed : Canon1336ParagraphOfPenaltyKind kind ≠ .prohibition) :
    ¬ NullityExcludedFromReferencedProhibitionByCanon1338p5 kind :=
  notListed

/-- The catalogue in §1 is open to other penalties established by law.
A listed descriptor remains useful for precise paragraph classification. -/
structure RevisedExpiatoryPenaltyCatalogueCaseByCanon1336p1 where
  listedKind : Option ExpiatoryPenaltyKindByCanon1336
  constitutedOtherwiseByLaw : Bool
  duration : ExpiatoryPenaltyDurationByCanon1336p1
  targetIsOffender : Bool

def RevisedExpiatoryPenaltyMayAffectOffenderByCanon1336p1
    (c : RevisedExpiatoryPenaltyCatalogueCaseByCanon1336p1) : Prop :=
  c.targetIsOffender = true ∧
    (c.listedKind.isSome = true ∨ c.constitutedOtherwiseByLaw = true)

theorem canon1336p1_2021_listed_or_other_law_constituted_penalty_qualifies_catalogue
    (c : RevisedExpiatoryPenaltyCatalogueCaseByCanon1336p1)
    (offender : c.targetIsOffender = true)
    (source : c.listedKind.isSome = true ∨ c.constitutedOtherwiseByLaw = true) :
    RevisedExpiatoryPenaltyMayAffectOffenderByCanon1336p1 c :=
  ⟨offender, source⟩

theorem canon1336p1_2021_no_listed_or_law_constituted_kind_no_catalogue_ground
    (c : RevisedExpiatoryPenaltyCatalogueCaseByCanon1336p1)
    (unlisted : c.listedKind = none)
    (noLaw : c.constitutedOtherwiseByLaw = false) :
    ¬ RevisedExpiatoryPenaltyMayAffectOffenderByCanon1336p1 c := by
  intro may
  simpa [unlisted, noLaw] using may.2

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

inductive MonetaryOrderKindByCanon1336p2i2 where
  | monetaryFine | otherSumOfMoney | nonMonetaryOrder
  deriving DecidableEq, Repr

structure EcclesiasticalMonetaryOrderByCanon1336p2i2 where
  kind : MonetaryOrderKindByCanon1336p2i2
  paymentForChurchPurposes : Bool
  followsGuidelinesEstablishedByEpiscopalConference : Bool

def MonetaryOrderCatalogueEntryByCanon1336p2i2
    (c : EcclesiasticalMonetaryOrderByCanon1336p2i2) : Prop :=
  (c.kind = .monetaryFine ∨ c.kind = .otherSumOfMoney) ∧
    c.paymentForChurchPurposes = true ∧
    c.followsGuidelinesEstablishedByEpiscopalConference = true

theorem canon1336p2i2_2021_monetary_order_for_church_purposes_follows_conference_guidelines
    (c : EcclesiasticalMonetaryOrderByCanon1336p2i2)
    (kind : c.kind = .monetaryFine ∨ c.kind = .otherSumOfMoney)
    (purposes : c.paymentForChurchPurposes = true)
    (guidelines : c.followsGuidelinesEstablishedByEpiscopalConference = true) :
    MonetaryOrderCatalogueEntryByCanon1336p2i2 c :=
  ⟨kind, purposes, guidelines⟩

theorem canon1336p2i2_2021_missing_purposes_or_guidelines_no_this_order
    (c : EcclesiasticalMonetaryOrderByCanon1336p2i2)
    (missing : c.paymentForChurchPurposes ≠ true ∨
      c.followsGuidelinesEstablishedByEpiscopalConference ≠ true) :
    ¬ MonetaryOrderCatalogueEntryByCanon1336p2i2 c := by
  intro entry
  exact missing.elim (fun h => h entry.2.1) (fun h => h entry.2.2)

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

inductive RevisedExpiatoryPowerActKindByCanon1336 where
  | orderPower | governancePower | otherAct
  deriving DecidableEq, Repr

structure RevisedExpiatoryPowerActScopeByCanon1336 where
  kindAtIssue : RevisedExpiatoryPowerActKindByCanon1336
  actIdentity : Nat
  /-- Shared representation of all or individually specified acts; its
    membership predicate says nothing about which legal sanction applies. -/
  selectedActs : SuspensionActScopeByCanon1333p1

def RevisedOrderActProhibitionCoversByCanon1336p3i3
    (c : RevisedExpiatoryPowerActScopeByCanon1336) : Prop :=
  c.kindAtIssue = .orderPower ∧
    SuspensionActIncludedByCanon1333p1 c.selectedActs c.actIdentity

theorem canon1336p3i3_2021_selected_order_act_within_prohibition_scope
    (c : RevisedExpiatoryPowerActScopeByCanon1336)
    (kind : c.kindAtIssue = .orderPower)
    (selected : SuspensionActIncludedByCanon1333p1 c.selectedActs c.actIdentity) :
    RevisedOrderActProhibitionCoversByCanon1336p3i3 c :=
  ⟨kind, selected⟩

theorem canon1336p3i3_2021_unselected_or_nonorder_act_no_this_scope
    (c : RevisedExpiatoryPowerActScopeByCanon1336)
    (missing : c.kindAtIssue ≠ .orderPower ∨
      ¬ SuspensionActIncludedByCanon1333p1 c.selectedActs c.actIdentity) :
    ¬ RevisedOrderActProhibitionCoversByCanon1336p3i3 c :=
  fun covered => missing.elim (fun h => h covered.1) (fun h => h covered.2)

theorem canon1336p3i3_order_act_prohibition_classification :
    Canon1336ParagraphOfPenaltyKind .prohibitOrderAct = .prohibition := rfl

def RevisedGovernanceActProhibitionCoversByCanon1336p3i4
    (c : RevisedExpiatoryPowerActScopeByCanon1336) : Prop :=
  c.kindAtIssue = .governancePower ∧
    SuspensionActIncludedByCanon1333p1 c.selectedActs c.actIdentity

theorem canon1336p3i4_2021_selected_governance_act_within_prohibition_scope
    (c : RevisedExpiatoryPowerActScopeByCanon1336)
    (kind : c.kindAtIssue = .governancePower)
    (selected : SuspensionActIncludedByCanon1333p1 c.selectedActs c.actIdentity) :
    RevisedGovernanceActProhibitionCoversByCanon1336p3i4 c :=
  ⟨kind, selected⟩

theorem canon1336p3i4_2021_unselected_or_nongovernance_act_no_this_scope
    (c : RevisedExpiatoryPowerActScopeByCanon1336)
    (missing : c.kindAtIssue ≠ .governancePower ∨
      ¬ SuspensionActIncludedByCanon1333p1 c.selectedActs c.actIdentity) :
    ¬ RevisedGovernanceActProhibitionCoversByCanon1336p3i4 c :=
  fun covered => missing.elim (fun h => h covered.1) (fun h => h covered.2)

theorem canon1336p3i4_governance_act_prohibition_classification :
    Canon1336ParagraphOfPenaltyKind .prohibitGovernanceAct = .prohibition := rfl

inductive RevisedRightOrInsigniaExerciseByCanon1336p3i5 where
  | exerciseRight (identity : Nat)
  | exercisePrivilege (identity : Nat)
  | useInsignia (identity : Nat)
  | useTitle (identity : Nat)
  | otherAction (identity : Nat)
  deriving DecidableEq, Repr

def RevisedRightOrInsigniaActionListedByCanon1336p3i5
    (action : RevisedRightOrInsigniaExerciseByCanon1336p3i5) : Prop :=
  match action with
  | .exerciseRight _ | .exercisePrivilege _ | .useInsignia _ | .useTitle _ => True
  | .otherAction _ => False

structure RevisedRightOrInsigniaProhibitionByCanon1336p3i5 where
  specifiedAction : RevisedRightOrInsigniaExerciseByCanon1336p3i5 → Prop

def RevisedRightOrInsigniaProhibitionCoversByCanon1336p3i5
    (c : RevisedRightOrInsigniaProhibitionByCanon1336p3i5)
    (action : RevisedRightOrInsigniaExerciseByCanon1336p3i5) : Prop :=
  RevisedRightOrInsigniaActionListedByCanon1336p3i5 action ∧ c.specifiedAction action

theorem canon1336p3i5_2021_exact_listed_exercise_or_use_within_prohibition
    (c : RevisedRightOrInsigniaProhibitionByCanon1336p3i5)
    (action : RevisedRightOrInsigniaExerciseByCanon1336p3i5)
    (listed : RevisedRightOrInsigniaActionListedByCanon1336p3i5 action)
    (specified : c.specifiedAction action) :
    RevisedRightOrInsigniaProhibitionCoversByCanon1336p3i5 c action :=
  ⟨listed, specified⟩

theorem canon1336p3i5_2021_unlisted_or_unspecified_action_no_covered_scope
    (c : RevisedRightOrInsigniaProhibitionByCanon1336p3i5)
    (action : RevisedRightOrInsigniaExerciseByCanon1336p3i5)
    (missing : ¬ RevisedRightOrInsigniaActionListedByCanon1336p3i5 action ∨
      ¬ c.specifiedAction action) :
    ¬ RevisedRightOrInsigniaProhibitionCoversByCanon1336p3i5 c action :=
  fun covered => missing.elim (fun h => h covered.1) (fun h => h covered.2)

theorem canon1336p3i5_right_privilege_or_title_prohibition_classification :
    Canon1336ParagraphOfPenaltyKind .prohibitRightPrivilegeOrTitle = .prohibition := rfl

inductive ElectoralOrCollegialTargetByCanon1336p3i6 where
  | activeVoice (electionIdentity : Nat)
  | passiveVoice (electionIdentity : Nat)
  | councilParticipation (councilIdentity : Nat)
  | collegeParticipation (collegeIdentity : Nat)
  | otherParticipation (identity : Nat)
  deriving DecidableEq, Repr

structure ElectoralOrCollegialProhibitionByCanon1336p3i6 where
  targetAtIssue : ElectoralOrCollegialTargetByCanon1336p3i6
  specifiedTarget : ElectoralOrCollegialTargetByCanon1336p3i6 → Prop
  electionAtIssueIsCanonical : Bool
  participationAtIssueBodyIsEcclesial : Bool
  participationAtIssueIncludesRightToVote : Bool

def ElectoralOrCollegialTargetListedByCanon1336p3i6
    (c : ElectoralOrCollegialProhibitionByCanon1336p3i6) : Prop :=
  match c.targetAtIssue with
  | .activeVoice _ | .passiveVoice _ => c.electionAtIssueIsCanonical = true
  | .councilParticipation _ | .collegeParticipation _ =>
      c.participationAtIssueBodyIsEcclesial = true ∧
        c.participationAtIssueIncludesRightToVote = true
  | .otherParticipation _ => False

def ElectoralOrCollegialProhibitionCoversByCanon1336p3i6
    (c : ElectoralOrCollegialProhibitionByCanon1336p3i6) : Prop :=
  ElectoralOrCollegialTargetListedByCanon1336p3i6 c ∧ c.specifiedTarget c.targetAtIssue

theorem canon1336p3i6_2021_listed_voice_or_voting_participation_in_selected_scope
    (c : ElectoralOrCollegialProhibitionByCanon1336p3i6)
    (listed : ElectoralOrCollegialTargetListedByCanon1336p3i6 c)
    (specified : c.specifiedTarget c.targetAtIssue) :
    ElectoralOrCollegialProhibitionCoversByCanon1336p3i6 c :=
  ⟨listed, specified⟩

theorem canon1336p3i6_2021_unlisted_or_unselected_participation_no_scope
    (c : ElectoralOrCollegialProhibitionByCanon1336p3i6)
    (missing : ¬ ElectoralOrCollegialTargetListedByCanon1336p3i6 c ∨
      ¬ c.specifiedTarget c.targetAtIssue) :
    ¬ ElectoralOrCollegialProhibitionCoversByCanon1336p3i6 c :=
  fun covered => missing.elim (fun h => h covered.1) (fun h => h covered.2)

theorem canon1336p3i6_electoral_or_collegial_participation_prohibition_classification :
    Canon1336ParagraphOfPenaltyKind .prohibitElectoralOrCollegialParticipation = .prohibition := rfl

inductive DressKindByCanon1336p3i7 where
  | ecclesiasticalDress | religiousDress | otherDress
  deriving DecidableEq, Repr

structure DressWearingProhibitionByCanon1336p3i7 where
  garmentKindAtIssue : DressKindByCanon1336p3i7
  conductAtIssueIsWearing : Bool
  garmentKindSpecifiedByProhibition : DressKindByCanon1336p3i7 → Prop

def DressWearingProhibitionCoversByCanon1336p3i7
    (c : DressWearingProhibitionByCanon1336p3i7) : Prop :=
  (c.garmentKindAtIssue = .ecclesiasticalDress ∨ c.garmentKindAtIssue = .religiousDress) ∧
    c.conductAtIssueIsWearing = true ∧ c.garmentKindSpecifiedByProhibition c.garmentKindAtIssue

theorem canon1336p3i7_2021_specified_ecclesiastical_or_religious_wearing_is_covered
    (c : DressWearingProhibitionByCanon1336p3i7)
    (dress : c.garmentKindAtIssue = .ecclesiasticalDress ∨ c.garmentKindAtIssue = .religiousDress)
    (wearing : c.conductAtIssueIsWearing = true)
    (specified : c.garmentKindSpecifiedByProhibition c.garmentKindAtIssue) :
    DressWearingProhibitionCoversByCanon1336p3i7 c :=
  ⟨dress, wearing, specified⟩

theorem canon1336p3i7_2021_nonwearing_no_this_prohibition_scope
    (c : DressWearingProhibitionByCanon1336p3i7)
    (notWearing : c.conductAtIssueIsWearing ≠ true) :
    ¬ DressWearingProhibitionCoversByCanon1336p3i7 c :=
  fun covered => notWearing covered.2.1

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

inductive FacultyTargetByCanon1336p4i2 where
  | hearConfessions (identity : Nat)
  | preach (identity : Nat)
  | otherFaculty (identity : Nat)
  deriving DecidableEq, Repr

structure FacultyDeprivationByCanon1336p4i2 where
  facultyAtIssue : FacultyTargetByCanon1336p4i2
  facultyHeldByOffender : Bool
  specifiedFaculty : FacultyTargetByCanon1336p4i2 → Prop

def FacultyListedByCanon1336p4i2 (faculty : FacultyTargetByCanon1336p4i2) : Prop :=
  match faculty with
  | .hearConfessions _ | .preach _ => True
  | .otherFaculty _ => False

def FacultyDeprivationCoversByCanon1336p4i2
    (c : FacultyDeprivationByCanon1336p4i2) : Prop :=
  FacultyListedByCanon1336p4i2 c.facultyAtIssue ∧
    c.facultyHeldByOffender = true ∧ c.specifiedFaculty c.facultyAtIssue

theorem canon1336p4i2_2021_held_specified_confession_or_preaching_faculty_covered
    (c : FacultyDeprivationByCanon1336p4i2)
    (listed : FacultyListedByCanon1336p4i2 c.facultyAtIssue)
    (held : c.facultyHeldByOffender = true)
    (specified : c.specifiedFaculty c.facultyAtIssue) :
    FacultyDeprivationCoversByCanon1336p4i2 c :=
  ⟨listed, held, specified⟩

theorem canon1336p4i2_2021_unheld_or_unspecified_faculty_no_this_scope
    (c : FacultyDeprivationByCanon1336p4i2)
    (missing : c.facultyHeldByOffender ≠ true ∨ ¬ c.specifiedFaculty c.facultyAtIssue) :
    ¬ FacultyDeprivationCoversByCanon1336p4i2 c :=
  fun covered => missing.elim (fun h => h covered.2.1) (fun h => h covered.2.2)

theorem canon1336p4i2_confession_or_preaching_faculty_deprivation_classification :
    Canon1336ParagraphOfPenaltyKind .depriveConfessionFacultyOrPreachingFaculty = .deprivation := rfl

inductive PowerDeprivationTargetByCanon1336p4i3 where
  | delegatedGovernancePower (identity : Nat)
  | ordinaryGovernancePower (identity : Nat)
  | orderPower (identity : Nat)
  | otherPower (identity : Nat)
  deriving DecidableEq, Repr

structure DelegatedGovernancePowerDeprivationByCanon1336p4i3 where
  powerAtIssue : PowerDeprivationTargetByCanon1336p4i3
  powerHeldByOffender : Bool
  specifiedPower : PowerDeprivationTargetByCanon1336p4i3 → Prop

def DelegatedGovernancePowerListedByCanon1336p4i3
    (target : PowerDeprivationTargetByCanon1336p4i3) : Prop :=
  match target with
  | .delegatedGovernancePower _ => True
  | _ => False

def DelegatedGovernancePowerDeprivationCoversByCanon1336p4i3
    (c : DelegatedGovernancePowerDeprivationByCanon1336p4i3) : Prop :=
  DelegatedGovernancePowerListedByCanon1336p4i3 c.powerAtIssue ∧
    c.powerHeldByOffender = true ∧ c.specifiedPower c.powerAtIssue

theorem canon1336p4i3_2021_held_specified_delegated_power_covered
    (c : DelegatedGovernancePowerDeprivationByCanon1336p4i3)
    (delegated : DelegatedGovernancePowerListedByCanon1336p4i3 c.powerAtIssue)
    (held : c.powerHeldByOffender = true)
    (specified : c.specifiedPower c.powerAtIssue) :
    DelegatedGovernancePowerDeprivationCoversByCanon1336p4i3 c :=
  ⟨delegated, held, specified⟩

theorem canon1336p4i3_2021_nondelegated_power_no_this_deprivation_scope
    (c : DelegatedGovernancePowerDeprivationByCanon1336p4i3)
    (notDelegated : ¬ DelegatedGovernancePowerListedByCanon1336p4i3 c.powerAtIssue) :
    ¬ DelegatedGovernancePowerDeprivationCoversByCanon1336p4i3 c :=
  fun covered => notDelegated covered.1

theorem canon1336p4i3_delegated_governance_power_deprivation_classification :
    Canon1336ParagraphOfPenaltyKind .depriveDelegatedGovernancePower = .deprivation := rfl

theorem canon1336p4i4_right_privilege_insignia_or_title_deprivation_classification :
    Canon1336ParagraphOfPenaltyKind .depriveRightPrivilegeInsigniaOrTitle = .deprivation := rfl

inductive RemunerationDeprivationExtentByCanon1336p4i5 where
  | entireRemuneration
  | specifiedPart (portionIdentity : Nat)
  deriving DecidableEq, Repr

structure RemunerationDeprivationByCanon1336p4i5 where
  remunerationIdentity : Nat
  remunerationHeldByOffender : Bool
  remunerationIsEcclesiastical : Bool
  extent : RemunerationDeprivationExtentByCanon1336p4i5
  followsGuidelinesEstablishedByEpiscopalConference : Bool
  affectedOffenderIsCleric : Prop
  affectedOffender : PhysicalPersonId
  proposedPenalty : EventId
  sustenanceReview : ClericalSustenanceCaseByCanon1350p1

/-- Review the very same offender and candidate under c.1350 §1. Remuneration
may be replaced by other means of sustaining him, but an unrelated penalty
review cannot establish the required protection. -/
def RemunerationSustenanceSafeguardByCanon1336p4i5
    (c : RemunerationDeprivationByCanon1336p4i5) : Prop :=
  c.sustenanceReview.subject = c.affectedOffender ∧
  c.sustenanceReview.penaltyIdentity = c.proposedPenalty ∧
  c.sustenanceReview.penaltyKind = .otherThanDismissal ∧
  ClericalSustenanceSafeguardSatisfiedByCanon1350p1 c.sustenanceReview

def RemunerationDeprivationCatalogueGateByCanon1336p4i5
    (c : RemunerationDeprivationByCanon1336p4i5) : Prop :=
  c.remunerationHeldByOffender = true ∧ c.remunerationIsEcclesiastical = true ∧
    c.followsGuidelinesEstablishedByEpiscopalConference = true ∧
    (c.affectedOffenderIsCleric → RemunerationSustenanceSafeguardByCanon1336p4i5 c)

theorem canon1336p4i5_2021_held_ecclesiastical_remuneration_guidelines_and_support
    (c : RemunerationDeprivationByCanon1336p4i5)
    (held : c.remunerationHeldByOffender = true)
    (ecclesiastical : c.remunerationIsEcclesiastical = true)
    (guidelines : c.followsGuidelinesEstablishedByEpiscopalConference = true)
    (preserves : c.affectedOffenderIsCleric → RemunerationSustenanceSafeguardByCanon1336p4i5 c) :
    RemunerationDeprivationCatalogueGateByCanon1336p4i5 c :=
  ⟨held, ecclesiastical, guidelines, preserves⟩

theorem canon1336p4i5_2021_cleric_lacking_necessary_sustenance_no_this_gate
    (c : RemunerationDeprivationByCanon1336p4i5)
    (cleric : c.affectedOffenderIsCleric)
    (notPreserved : ¬ RemunerationSustenanceSafeguardByCanon1336p4i5 c) :
    ¬ RemunerationDeprivationCatalogueGateByCanon1336p4i5 c :=
  fun allowed => notPreserved (allowed.2.2.2 cleric)

theorem canon1336p4i5_ecclesiastical_remuneration_deprivation_classification :
    Canon1336ParagraphOfPenaltyKind .depriveEcclesiasticalRemuneration = .deprivation := rfl

theorem canon1336p5_dismissal_is_its_own_penalty_classification :
    Canon1336ParagraphOfPenaltyKind .dismissFromClericalState = .clericalDismissal := rfl

inductive ExpiatoryPenaltyEstablishingInstrumentByCanon1338p4 where
  | law | precept | otherOrUnreviewed
  deriving DecidableEq, Repr

structure AutomaticExpiatoryPenaltyByCanon1338p4 where
  penaltyIdentity : Nat
  listedKind : Option ExpiatoryPenaltyKindByCanon1336
  additionalInstrument : ExpiatoryPenaltyEstablishingInstrumentByCanon1338p4
  additionalEstablishedPenaltyIdentity : Option Nat
  additionallyConstitutedExpiatoryPenalty : Prop

def ListedProhibitionRouteByCanon1338p4 (c : AutomaticExpiatoryPenaltyByCanon1338p4) : Prop :=
  ∃ kind, c.listedKind = some kind ∧ Canon1336ParagraphOfPenaltyKind kind = .prohibition

def AdditionalEstablishmentRouteByCanon1338p4
    (c : AutomaticExpiatoryPenaltyByCanon1338p4) : Prop :=
  (c.additionalInstrument = .law ∨ c.additionalInstrument = .precept) ∧
    c.additionalEstablishedPenaltyIdentity = some c.penaltyIdentity ∧
    c.additionallyConstitutedExpiatoryPenalty

/-- The catalogue screen for an automatic expiatory penalty. Other conditions
such as express automatic provision (c.1314) and lawful establishment remain separate. -/
def AutomaticExpiatoryCatalogueGateByCanon1338p4
    (c : AutomaticExpiatoryPenaltyByCanon1338p4) : Prop :=
  ListedProhibitionRouteByCanon1338p4 c ∨ AdditionalEstablishmentRouteByCanon1338p4 c

theorem canon1338p4_listed_prohibition_or_additional_establishment_qualifies_catalogue
    (c : AutomaticExpiatoryPenaltyByCanon1338p4)
    (route : ListedProhibitionRouteByCanon1338p4 c ∨ AdditionalEstablishmentRouteByCanon1338p4 c) :
    AutomaticExpiatoryCatalogueGateByCanon1338p4 c := route

theorem canon1338p4_unlisted_automatic_expiatory_penalty_needs_law_or_precept
    (c : AutomaticExpiatoryPenaltyByCanon1338p4)
    (notListedProhibition : ¬ ListedProhibitionRouteByCanon1338p4 c)
    (candidate : AutomaticExpiatoryCatalogueGateByCanon1338p4 c) :
    AdditionalEstablishmentRouteByCanon1338p4 c :=
  candidate.elim (fun listed => False.elim (notListedProhibition listed)) id

theorem canon1338p4_neither_route_no_automatic_catalogue_ground
    (c : AutomaticExpiatoryPenaltyByCanon1338p4)
    (notListed : ¬ ListedProhibitionRouteByCanon1338p4 c)
    (notEstablished : ¬ AdditionalEstablishmentRouteByCanon1338p4 c) :
    ¬ AutomaticExpiatoryCatalogueGateByCanon1338p4 c :=
  fun candidate => candidate.elim notListed notEstablished

def ExpressAutomaticExpiatoryModeScreenByCanon1338p4And1314
    (c : AutomaticExpiatoryPenaltyByCanon1338p4)
    (modePenaltyIdentity : Nat) (modeReview : PenaltyDisposition) : Prop :=
  AutomaticExpiatoryCatalogueGateByCanon1338p4 c ∧
    modePenaltyIdentity = c.penaltyIdentity ∧
    modeReview.mode = .lataeSententiae ∧ ExpressAutomaticTextByCanon1314 modeReview

theorem canon1338p4_catalogue_alone_does_not_supply_express_automatic_mode
    (c : AutomaticExpiatoryPenaltyByCanon1338p4)
    (modePenaltyIdentity : Nat) (p : PenaltyDisposition)
    (notExpress : ¬ ExpressAutomaticTextByCanon1314 p) :
    ¬ ExpressAutomaticExpiatoryModeScreenByCanon1338p4And1314 c modePenaltyIdentity p :=
  fun screen => notExpress screen.2.2.2

theorem canon1336p2i1_residence_prescription_still_requires_local_consent_or_designated_house
    (c : ResidencePrescriptionByCanon1337p2)
    (allowed : ResidencePrescriptionPermittedByCanon1337p2 c)
    (noConsent : ¬ LocalOrdinaryConsentByCanon1337p2 c) :
    DesignatedHouseExceptionByCanon1337p2 c :=
  canon1337p2_no_local_consent_requires_designated_house_exception c noConsent allowed

/-! Original c.1336 has five listed expiatory penalty families, with other
penalties possible by law. Only its third listed family can be automatic.
This catalogue is not the revised multi-paragraph c.1336 catalogue. -/
inductive OriginalListedExpiatoryKindByCanon1336 where
  | residenceProhibitionOrPrescription
  | deprivationOfOfficePowerRightOrHonor
  | prohibitionOfExercise
  | penalTransferToAnotherOffice
  | dismissalFromClericalState
  deriving DecidableEq, Repr

def originalExpiatoryKindsByCanon1336 : List OriginalListedExpiatoryKindByCanon1336 :=
  [.residenceProhibitionOrPrescription, .deprivationOfOfficePowerRightOrHonor,
   .prohibitionOfExercise, .penalTransferToAnotherOffice,
   .dismissalFromClericalState]

/-- In the express c.1338 §3 referral, the c.1335 fact record is applied
to the actual expiatory restriction in question. Its current-prohibition
field is assessed for that restriction and identified act. -/
def ExpiatoryRestrictionExceptionReviewedByCanon1338p3
    (actualRestriction : CensureRestrictionIdentityByCanon1335)
    (review : IdentifiedCensureExceptionByCanon1335) : Prop :=
  review.restriction = actualRestriction ∧
    ProhibitionSuspendedByCanon1335p2 review.facts

structure OriginalExpiatoryProhibitionEmergencyByCanon1338p3 where
  penaltyKind : OriginalListedExpiatoryKindByCanon1336
  actualRestriction : CensureRestrictionIdentityByCanon1335
  exceptionReview : IdentifiedCensureExceptionByCanon1335

def OriginalProhibitionSuspendedByCanon1338p3
    (c : OriginalExpiatoryProhibitionEmergencyByCanon1338p3) : Prop :=
  c.penaltyKind = .prohibitionOfExercise ∧
    ExpiatoryRestrictionExceptionReviewedByCanon1338p3 c.actualRestriction c.exceptionReview

theorem canon1338p3_1983_original_c1336_n3_prohibition_observes_c1335_emergency
    (c : OriginalExpiatoryProhibitionEmergencyByCanon1338p3)
    (listed : c.penaltyKind = .prohibitionOfExercise)
    (matched : c.exceptionReview.restriction = c.actualRestriction)
    (exception : ProhibitionSuspendedByCanon1335p2 c.exceptionReview.facts) :
    OriginalProhibitionSuspendedByCanon1338p3 c :=
  ⟨listed, matched, exception⟩

theorem canon1338p3_1983_unlisted_penalty_no_suspension_under_this_referral
    (c : OriginalExpiatoryProhibitionEmergencyByCanon1338p3)
    (unlisted : c.penaltyKind ≠ .prohibitionOfExercise) :
    ¬ OriginalProhibitionSuspendedByCanon1338p3 c :=
  fun suspended => unlisted suspended.1

theorem canon1338p3_1983_mismatched_restriction_or_unestablished_exception_no_suspension
    (c : OriginalExpiatoryProhibitionEmergencyByCanon1338p3)
    (missing : c.exceptionReview.restriction ≠ c.actualRestriction ∨
      ¬ ProhibitionSuspendedByCanon1335p2 c.exceptionReview.facts) :
    ¬ OriginalProhibitionSuspendedByCanon1338p3 c :=
  fun suspended => missing.elim (fun h => h suspended.2.1) (fun h => h suspended.2.2)

structure ExpiatoryProhibitionEmergencyByCanon1338p3 where
  penaltyKind : ExpiatoryPenaltyKindByCanon1336
  actualRestriction : CensureRestrictionIdentityByCanon1335
  exceptionReview : IdentifiedCensureExceptionByCanon1335

def ProhibitionSuspendedByCanon1338p3 (c : ExpiatoryProhibitionEmergencyByCanon1338p3) : Prop :=
  Canon1336ParagraphOfPenaltyKind c.penaltyKind = .prohibition ∧
    ExpiatoryRestrictionExceptionReviewedByCanon1338p3 c.actualRestriction c.exceptionReview

theorem canon1338p3_emergency_rule_applies_to_listed_expiatory_prohibitions
    (c : ExpiatoryProhibitionEmergencyByCanon1338p3)
    (listed : Canon1336ParagraphOfPenaltyKind c.penaltyKind = .prohibition)
    (matched : c.exceptionReview.restriction = c.actualRestriction)
    (exception : ProhibitionSuspendedByCanon1335p2 c.exceptionReview.facts) :
    ProhibitionSuspendedByCanon1338p3 c :=
  ⟨listed, matched, exception⟩

theorem canon1338p3_2021_unlisted_paragraph_no_suspension_under_this_referral
    (c : ExpiatoryProhibitionEmergencyByCanon1338p3)
    (unlisted : Canon1336ParagraphOfPenaltyKind c.penaltyKind ≠ .prohibition) :
    ¬ ProhibitionSuspendedByCanon1338p3 c :=
  fun suspended => unlisted suspended.1

theorem canon1338p3_2021_mismatched_restriction_or_unestablished_exception_no_suspension
    (c : ExpiatoryProhibitionEmergencyByCanon1338p3)
    (missing : c.exceptionReview.restriction ≠ c.actualRestriction ∨
      ¬ ProhibitionSuspendedByCanon1335p2 c.exceptionReview.facts) :
    ¬ ProhibitionSuspendedByCanon1338p3 c :=
  fun suspended => missing.elim (fun h => h suspended.2.1) (fun h => h suspended.2.2)

structure OriginalExpiatoryPenaltyByCanon1336 where
  listedKind : Option OriginalListedExpiatoryKindByCanon1336
  constitutedOtherwiseByLaw : Bool
  duration : ExpiatoryPenaltyDurationByCanon1336p1
  targetIsOffender : Bool

def OriginalExpiatorySourcePermittedByCanon1336p1
    (c : OriginalExpiatoryPenaltyByCanon1336) : Prop :=
  c.listedKind.isSome = true ∨ c.constitutedOtherwiseByLaw = true

/-- This is the local catalogue and offender scope, not a finding that any
specific sanction is lawfully imposed. -/
def OriginalExpiatoryPenaltyMayAffectOffenderByCanon1336p1
    (c : OriginalExpiatoryPenaltyByCanon1336) : Prop :=
  c.targetIsOffender = true ∧ OriginalExpiatorySourcePermittedByCanon1336p1 c

theorem canon1336p1_1983_listed_or_other_law_constituted_penalty_qualifies_catalogue
    (c : OriginalExpiatoryPenaltyByCanon1336)
    (offender : c.targetIsOffender = true)
    (source : c.listedKind.isSome = true ∨ c.constitutedOtherwiseByLaw = true) :
    OriginalExpiatoryPenaltyMayAffectOffenderByCanon1336p1 c :=
  ⟨offender, source⟩

theorem canon1336p1_1983_no_listed_or_law_constituted_kind_no_catalogue_ground
    (c : OriginalExpiatoryPenaltyByCanon1336)
    (unlisted : c.listedKind = none)
    (noLaw : c.constitutedOtherwiseByLaw = false) :
    ¬ OriginalExpiatoryPenaltyMayAffectOffenderByCanon1336p1 c := by
  intro may
  simpa [OriginalExpiatorySourcePermittedByCanon1336p1, unlisted, noLaw] using may.2

def OriginalAutomaticExpiatoryKindByCanon1336p2
    (c : OriginalExpiatoryPenaltyByCanon1336) : Prop :=
  c.listedKind = some .prohibitionOfExercise

def OriginalExerciseProhibitionUnderNullityByCanon1336p1i3 : Bool := false

theorem canon1336p1_1983_five_listed_kinds_with_three_durations
    (c : OriginalExpiatoryPenaltyByCanon1336) :
    originalExpiatoryKindsByCanon1336.length = 5 ∧
      originalExpiatoryKindsByCanon1336.Nodup ∧
      (c.duration = .perpetual ∨ c.duration = .fixedTerm ∨
        c.duration = .indeterminateTerm) := by
  cases c.duration <;> decide

inductive RevisedExpiatoryExerciseLocationByCanon1336p3i2 where
  | everywhere
  | inside (location : ResidencePenaltyLocationByCanon1336)
  | outside (location : ResidencePenaltyLocationByCanon1336)
  | notReviewed

inductive RevisedOfficeExerciseTargetByCanon1336p3i2 where
  | office (identity : Nat)
  | duty (identity : Nat)
  | ministry (identity : Nat)
  | function (identity : Nat)
  | taskAttachedToOffice (officeIdentity taskIdentity : Nat)
  | taskAttachedToDuty (dutyIdentity taskIdentity : Nat)
  | other (identity : Nat)
  deriving DecidableEq, Repr

inductive RevisedOfficeExerciseObjectScopeByCanon1336p3i2 where
  | allOfficesDutiesMinistriesFunctions
  | specifiedOfficesDutiesMinistriesFunctions
      (specified : RevisedOfficeExerciseTargetByCanon1336p3i2 → Prop)
  | onlyCertainAttachedTasks
      (specified : RevisedOfficeExerciseTargetByCanon1336p3i2 → Prop)
  | notReviewed

def RevisedNamedOfficeExerciseTargetByCanon1336p3i2
    (target : RevisedOfficeExerciseTargetByCanon1336p3i2) : Prop :=
  match target with
  | .office _ | .duty _ | .ministry _ | .function _ => True
  | _ => False

def RevisedAttachedTaskTargetByCanon1336p3i2
    (target : RevisedOfficeExerciseTargetByCanon1336p3i2) : Prop :=
  match target with
  | .taskAttachedToOffice _ _ | .taskAttachedToDuty _ _ => True
  | _ => False

/-- The identified parent office or duty is used when an exercise is
performed as an attached task. A restriction on the whole parent office
therefore covers its attached exercise, while a task-only restriction still
matches only its exact selected task identity. -/
def RevisedOfficeExerciseParentByCanon1336p3i2
    (target : RevisedOfficeExerciseTargetByCanon1336p3i2) : RevisedOfficeExerciseTargetByCanon1336p3i2 :=
  match target with
  | .taskAttachedToOffice identity _ => .office identity
  | .taskAttachedToDuty identity _ => .duty identity
  | _ => target

def RevisedOfficeExerciseObjectIncludedByCanon1336p3i2
    (scope : RevisedOfficeExerciseObjectScopeByCanon1336p3i2)
    (target : RevisedOfficeExerciseTargetByCanon1336p3i2) : Prop :=
  match scope with
  | .allOfficesDutiesMinistriesFunctions =>
      RevisedNamedOfficeExerciseTargetByCanon1336p3i2 (RevisedOfficeExerciseParentByCanon1336p3i2 target)
  | .specifiedOfficesDutiesMinistriesFunctions specified =>
      RevisedNamedOfficeExerciseTargetByCanon1336p3i2 (RevisedOfficeExerciseParentByCanon1336p3i2 target) ∧
        specified (RevisedOfficeExerciseParentByCanon1336p3i2 target)
  | .onlyCertainAttachedTasks specified => RevisedAttachedTaskTargetByCanon1336p3i2 target ∧ specified target
  | .notReviewed => False

def RevisedOfficeExerciseLocationIncludedByCanon1336p3i2
    (scope : RevisedExpiatoryExerciseLocationByCanon1336p3i2)
    (exerciseWithin : ResidencePenaltyLocationByCanon1336 → Bool) : Prop :=
  match scope with
  | .everywhere => True
  | .inside location => exerciseWithin location = true
  | .outside location => exerciseWithin location = false
  | .notReviewed => False

structure RevisedOfficeExerciseProhibitionByCanon1336p3i2 where
  objectScope : RevisedOfficeExerciseObjectScopeByCanon1336p3i2
  locationScope : RevisedExpiatoryExerciseLocationByCanon1336p3i2

def RevisedOfficeExerciseProhibitionCoversByCanon1336p3i2
    (c : RevisedOfficeExerciseProhibitionByCanon1336p3i2)
    (target : RevisedOfficeExerciseTargetByCanon1336p3i2)
    (exerciseWithin : ResidencePenaltyLocationByCanon1336 → Bool) : Prop :=
  RevisedOfficeExerciseObjectIncludedByCanon1336p3i2 c.objectScope target ∧
    RevisedOfficeExerciseLocationIncludedByCanon1336p3i2 c.locationScope exerciseWithin

theorem canon1336p3i2_2021_covered_object_and_location_establish_scope
    (c : RevisedOfficeExerciseProhibitionByCanon1336p3i2)
    (target : RevisedOfficeExerciseTargetByCanon1336p3i2)
    (exerciseWithin : ResidencePenaltyLocationByCanon1336 → Bool)
    (object : RevisedOfficeExerciseObjectIncludedByCanon1336p3i2 c.objectScope target)
    (location : RevisedOfficeExerciseLocationIncludedByCanon1336p3i2 c.locationScope exerciseWithin) :
    RevisedOfficeExerciseProhibitionCoversByCanon1336p3i2 c target exerciseWithin :=
  ⟨object, location⟩

theorem canon1336p3i2_2021_missing_object_or_location_no_this_covered_scope
    (c : RevisedOfficeExerciseProhibitionByCanon1336p3i2)
    (target : RevisedOfficeExerciseTargetByCanon1336p3i2)
    (exerciseWithin : ResidencePenaltyLocationByCanon1336 → Bool)
    (missing : ¬ RevisedOfficeExerciseObjectIncludedByCanon1336p3i2 c.objectScope target ∨
      ¬ RevisedOfficeExerciseLocationIncludedByCanon1336p3i2 c.locationScope exerciseWithin) :
    ¬ RevisedOfficeExerciseProhibitionCoversByCanon1336p3i2 c target exerciseWithin :=
  fun covered => missing.elim (fun h => h covered.1) (fun h => h covered.2)

/-- Deprivation concerns the identified held object itself. The shared
object-selection type carries only category membership and identifiers,
not the separate exercise-prohibition effect or its geography. -/
structure RevisedOfficeObjectDeprivationByCanon1336p4i1 where
  selectedObjectScope : RevisedOfficeExerciseObjectScopeByCanon1336p3i2
  heldTargetAtIssue : RevisedOfficeExerciseTargetByCanon1336p3i2
  targetActuallyHeld : Bool

def RevisedOfficeObjectDeprivationCoversByCanon1336p4i1
    (c : RevisedOfficeObjectDeprivationByCanon1336p4i1) : Prop :=
  c.targetActuallyHeld = true ∧
    RevisedOfficeExerciseObjectIncludedByCanon1336p3i2 c.selectedObjectScope c.heldTargetAtIssue

theorem canon1336p4i1_2021_selected_held_object_within_deprivation_scope
    (c : RevisedOfficeObjectDeprivationByCanon1336p4i1)
    (held : c.targetActuallyHeld = true)
    (selected : RevisedOfficeExerciseObjectIncludedByCanon1336p3i2 c.selectedObjectScope c.heldTargetAtIssue) :
    RevisedOfficeObjectDeprivationCoversByCanon1336p4i1 c :=
  ⟨held, selected⟩

theorem canon1336p4i1_2021_unheld_or_unselected_object_no_this_scope
    (c : RevisedOfficeObjectDeprivationByCanon1336p4i1)
    (missing : c.targetActuallyHeld ≠ true ∨
      ¬ RevisedOfficeExerciseObjectIncludedByCanon1336p3i2 c.selectedObjectScope c.heldTargetAtIssue) :
    ¬ RevisedOfficeObjectDeprivationCoversByCanon1336p4i1 c :=
  fun covered => missing.elim (fun h => h covered.1) (fun h => h covered.2)

structure ResidencePenaltyScopeByCanon1336 where
  kind : ResidencePenaltyKindByCanon1337p1
  location : Option ResidencePenaltyLocationByCanon1336

def OriginalResidencePenaltyPersonalAndLocationScopeByCanon1337p1
    (residence : ResidencePenaltyScopeByCanon1336)
    (target : ResidencePenaltyTargetByCanon1337p1) (withinConstitutions : Bool) : Prop :=
  residence.location.isSome = true ∧
    TargetCoveredByResidencePenaltyByCanon1337p1 residence.kind target withinConstitutions

theorem canon1337p1_1983_specified_residence_and_personal_scope_qualify
    (residence : ResidencePenaltyScopeByCanon1336)
    (target : ResidencePenaltyTargetByCanon1337p1) (withinConstitutions : Bool)
    (location : residence.location.isSome = true)
    (personal : TargetCoveredByResidencePenaltyByCanon1337p1 residence.kind target withinConstitutions) :
    OriginalResidencePenaltyPersonalAndLocationScopeByCanon1337p1 residence target withinConstitutions :=
  ⟨location, personal⟩

def RevisedResidencePenaltyPersonalAndLocationScopeByCanon1337p1
    (residence : ResidencePenaltyScopeByCanon1336)
    (target : ResidencePenaltyTargetByCanon1337p1) (withinConstitutions : Bool) : Prop :=
  residence.location.isSome = true ∧
    TargetCoveredByResidencePenaltyByCanon1337p1 residence.kind target withinConstitutions

theorem canon1337p1_2021_specified_residence_and_personal_scope_qualify
    (residence : ResidencePenaltyScopeByCanon1336)
    (target : ResidencePenaltyTargetByCanon1337p1) (withinConstitutions : Bool)
    (location : residence.location.isSome = true)
    (personal : TargetCoveredByResidencePenaltyByCanon1337p1 residence.kind target withinConstitutions) :
    RevisedResidencePenaltyPersonalAndLocationScopeByCanon1337p1 residence target withinConstitutions :=
  ⟨location, personal⟩

theorem canon1337p1_2021_nonsecular_target_prescription_needs_religious_constitution_scope
    (target : ResidencePenaltyTargetByCanon1337p1)
    (nonsecular : target.clericalStatus ≠ .secularCleric)
    (covered : TargetCoveredByResidencePenaltyByCanon1337p1 .prescribeResidence target true) :
    target.isReligious = true := by
  rcases covered with secular | religious
  · exact False.elim (nonsecular secular)
  · exact religious.1

def RevisedResidencePrescriptionCatalogueEntryByCanon1336p2i1
    (c : ResidencePenaltyScopeByCanon1336) : Prop :=
  c.kind = .prescribeResidence ∧ c.location.isSome = true

theorem canon1336p2i1_2021_prescription_to_specified_location_is_catalogue_entry
    (c : ResidencePenaltyScopeByCanon1336)
    (mode : c.kind = .prescribeResidence)
    (location : c.location.isSome = true) :
    RevisedResidencePrescriptionCatalogueEntryByCanon1336p2i1 c :=
  ⟨mode, location⟩

theorem canon1336p2i1_2021_unspecified_residence_no_this_catalogue_entry
    (c : ResidencePenaltyScopeByCanon1336)
    (unspecified : c.location = none) :
    ¬ RevisedResidencePrescriptionCatalogueEntryByCanon1336p2i1 c := by
  intro entry
  simpa [unspecified] using entry.2

def RevisedResidenceProhibitionCatalogueEntryByCanon1336p3i1
    (c : ResidencePenaltyScopeByCanon1336) : Prop :=
  c.kind = .prohibitResidence ∧ c.location.isSome = true

theorem canon1336p3i1_2021_prohibition_in_specified_location_is_catalogue_entry
    (c : ResidencePenaltyScopeByCanon1336)
    (mode : c.kind = .prohibitResidence)
    (location : c.location.isSome = true) :
    RevisedResidenceProhibitionCatalogueEntryByCanon1336p3i1 c :=
  ⟨mode, location⟩

theorem canon1336p3i1_2021_unspecified_residence_no_this_catalogue_entry
    (c : ResidencePenaltyScopeByCanon1336)
    (unspecified : c.location = none) :
    ¬ RevisedResidenceProhibitionCatalogueEntryByCanon1336p3i1 c := by
  intro entry
  simpa [unspecified] using entry.2

def OriginalResidencePenaltyCatalogueEntryByCanon1336p1i1
    (c : ResidencePenaltyScopeByCanon1336) : Prop :=
  (c.kind = .prohibitResidence ∨ c.kind = .prescribeResidence) ∧
    c.location.isSome = true

theorem canon1336p1i1_1983_either_residence_mode_requires_a_specified_location
    (c : ResidencePenaltyScopeByCanon1336)
    (kind : c.kind = .prohibitResidence ∨ c.kind = .prescribeResidence)
    (location : c.location.isSome = true) :
    OriginalResidencePenaltyCatalogueEntryByCanon1336p1i1 c :=
  ⟨kind, location⟩

theorem canon1336p1i1_1983_no_specified_location_no_this_catalogue_entry
    (c : ResidencePenaltyScopeByCanon1336)
    (unspecified : c.location = none) :
    ¬ OriginalResidencePenaltyCatalogueEntryByCanon1336p1i1 c := by
  intro entry
  simpa [unspecified] using entry.2

theorem canon1336p1i1_1983_residence_penalty_is_listed :
    .residenceProhibitionOrPrescription ∈ originalExpiatoryKindsByCanon1336 := by
  simp [originalExpiatoryKindsByCanon1336]

inductive OriginalExpiatoryRestrictedObjectByCanon1336p1i2 where
  | power | office | function | right | privilege | faculty | favor | title | insignia | unrelated
  deriving DecidableEq, Repr

structure OriginalExpiatoryObjectAtIssueByCanon1336p1i2 where
  kind : OriginalExpiatoryRestrictedObjectByCanon1336p1i2
  identity : Nat
  merelyHonorary : Bool

/-- Reuse the historical object identity type, but use the narrower revised
four-object classification. The earlier nine-category list does not become
the revised item by reuse of this representation. -/
structure RevisedRightOrInsigniaDeprivationByCanon1336p4i4 where
  objectAtIssue : OriginalExpiatoryObjectAtIssueByCanon1336p1i2
  objectHeldByOffender : Bool
  specifiedObject : OriginalExpiatoryObjectAtIssueByCanon1336p1i2 → Prop

def RevisedRightOrInsigniaDeprivationObjectListedByCanon1336p4i4
    (object : OriginalExpiatoryObjectAtIssueByCanon1336p1i2) : Prop :=
  object.kind = .right ∨ object.kind = .privilege ∨ object.kind = .insignia ∨ object.kind = .title

def RevisedRightOrInsigniaDeprivationCoversByCanon1336p4i4
    (c : RevisedRightOrInsigniaDeprivationByCanon1336p4i4) : Prop :=
  RevisedRightOrInsigniaDeprivationObjectListedByCanon1336p4i4 c.objectAtIssue ∧
    c.objectHeldByOffender = true ∧ c.specifiedObject c.objectAtIssue

theorem canon1336p4i4_2021_held_specified_listed_object_deprivation
    (c : RevisedRightOrInsigniaDeprivationByCanon1336p4i4)
    (listed : RevisedRightOrInsigniaDeprivationObjectListedByCanon1336p4i4 c.objectAtIssue)
    (held : c.objectHeldByOffender = true)
    (specified : c.specifiedObject c.objectAtIssue) :
    RevisedRightOrInsigniaDeprivationCoversByCanon1336p4i4 c :=
  ⟨listed, held, specified⟩

theorem canon1336p4i4_2021_unlisted_unheld_or_unspecified_no_scope
    (c : RevisedRightOrInsigniaDeprivationByCanon1336p4i4)
    (missing : ¬ RevisedRightOrInsigniaDeprivationObjectListedByCanon1336p4i4 c.objectAtIssue ∨
      c.objectHeldByOffender ≠ true ∨ ¬ c.specifiedObject c.objectAtIssue) :
    ¬ RevisedRightOrInsigniaDeprivationCoversByCanon1336p4i4 c :=
  fun covered => missing.elim (fun h => h covered.1)
    (fun h => h.elim (fun h' => h' covered.2.1) (fun h' => h' covered.2.2))

def OriginalDeprivationCatalogueEntryByCanon1336p1i2
    (object : OriginalExpiatoryObjectAtIssueByCanon1336p1i2) : Prop :=
  object.kind ≠ .unrelated

inductive ConstitutingSuperiorAuthorityStatusByCanon1338p1 where
  | withinAuthority | outsideAuthority | notReviewed
  deriving DecidableEq, Repr

structure ExpiatoryEffectScopeByCanon1338p1 where
  objectAtIssue : OriginalExpiatoryObjectAtIssueByCanon1336p1i2
  constitutingSuperiorIdentity : Nat
  authorityAssessedSuperiorIdentity : Nat
  authorityAssessedObjectIdentity : Nat
  authorityAssessedObjectKind : OriginalExpiatoryRestrictedObjectByCanon1336p1i2
  authorityStatus : ConstitutingSuperiorAuthorityStatusByCanon1338p1

def ExpiatoryAuthorityReviewMatchesByCanon1338p1
    (c : ExpiatoryEffectScopeByCanon1338p1) : Prop :=
  c.authorityAssessedSuperiorIdentity = c.constitutingSuperiorIdentity ∧
    c.authorityAssessedObjectIdentity = c.objectAtIssue.identity ∧
    c.authorityAssessedObjectKind = c.objectAtIssue.kind

structure OriginalExpiatoryEffectCaseByCanon1338p1 where
  penaltyKind : OriginalListedExpiatoryKindByCanon1336
  effectScope : ExpiatoryEffectScopeByCanon1338p1

def OriginalExpiatoryEffectWithinReferenceByCanon1338p1
    (c : OriginalExpiatoryEffectCaseByCanon1338p1) : Prop :=
  (c.penaltyKind = .deprivationOfOfficePowerRightOrHonor ∨
    c.penaltyKind = .prohibitionOfExercise) ∧
    OriginalDeprivationCatalogueEntryByCanon1336p1i2 c.effectScope.objectAtIssue

def OriginalExpiatoryEffectExcludedByCanon1338p1
    (c : OriginalExpiatoryEffectCaseByCanon1338p1) : Prop :=
  OriginalExpiatoryEffectWithinReferenceByCanon1338p1 c ∧
    ExpiatoryAuthorityReviewMatchesByCanon1338p1 c.effectScope ∧
    c.effectScope.authorityStatus = .outsideAuthority

/-- Only the competence screen for the clause's referenced effects.
Passing this screen does not establish legal authority for the penalty. -/
def OriginalExpiatoryEffectSurvivesAuthorityScreenByCanon1338p1
    (c : OriginalExpiatoryEffectCaseByCanon1338p1) : Prop :=
  OriginalExpiatoryEffectWithinReferenceByCanon1338p1 c ∧
    ExpiatoryAuthorityReviewMatchesByCanon1338p1 c.effectScope ∧
    c.effectScope.authorityStatus = .withinAuthority

theorem canon1338p1_1983_outside_constituting_superior_excludes_referenced_effect
    (c : OriginalExpiatoryEffectCaseByCanon1338p1)
    (reference : OriginalExpiatoryEffectWithinReferenceByCanon1338p1 c)
    (matched : ExpiatoryAuthorityReviewMatchesByCanon1338p1 c.effectScope)
    (outside : c.effectScope.authorityStatus = .outsideAuthority) :
    OriginalExpiatoryEffectExcludedByCanon1338p1 c :=
  ⟨reference, matched, outside⟩

theorem canon1338p1_1983_deprivation_or_prohibition_requires_superior_competence
    (c : OriginalExpiatoryEffectCaseByCanon1338p1)
    (survives : OriginalExpiatoryEffectSurvivesAuthorityScreenByCanon1338p1 c) :
    c.effectScope.authorityStatus = .withinAuthority :=
  survives.2.2

theorem canon1338p1_1983_excluded_effect_cannot_survive_authority_screen
    (c : OriginalExpiatoryEffectCaseByCanon1338p1)
    (excluded : OriginalExpiatoryEffectExcludedByCanon1338p1 c) :
    ¬ OriginalExpiatoryEffectSurvivesAuthorityScreenByCanon1338p1 c := by
  intro survives
  exact ConstitutingSuperiorAuthorityStatusByCanon1338p1.noConfusion
    (excluded.2.2.symm.trans survives.2.2)

structure RevisedExpiatoryEffectCaseByCanon1338p1 where
  listedKind : Option ExpiatoryPenaltyKindByCanon1336
  effectScope : ExpiatoryEffectScopeByCanon1338p1

def RevisedExpiatoryEffectWithinReferenceByCanon1338p1
    (c : RevisedExpiatoryEffectCaseByCanon1338p1) : Prop :=
  c.listedKind.isSome = true ∧
    OriginalDeprivationCatalogueEntryByCanon1336p1i2 c.effectScope.objectAtIssue

def RevisedExpiatoryEffectExcludedByCanon1338p1
    (c : RevisedExpiatoryEffectCaseByCanon1338p1) : Prop :=
  RevisedExpiatoryEffectWithinReferenceByCanon1338p1 c ∧
    ExpiatoryAuthorityReviewMatchesByCanon1338p1 c.effectScope ∧
    c.effectScope.authorityStatus = .outsideAuthority

/-- Survival of this competence screen alone, independent of other limitations. -/
def RevisedExpiatoryEffectSurvivesAuthorityScreenByCanon1338p1
    (c : RevisedExpiatoryEffectCaseByCanon1338p1) : Prop :=
  RevisedExpiatoryEffectWithinReferenceByCanon1338p1 c ∧
    ExpiatoryAuthorityReviewMatchesByCanon1338p1 c.effectScope ∧
    c.effectScope.authorityStatus = .withinAuthority

theorem canon1338p1_2021_outside_constituting_superior_excludes_listed_penalty_effect
    (c : RevisedExpiatoryEffectCaseByCanon1338p1)
    (reference : RevisedExpiatoryEffectWithinReferenceByCanon1338p1 c)
    (matched : ExpiatoryAuthorityReviewMatchesByCanon1338p1 c.effectScope)
    (outside : c.effectScope.authorityStatus = .outsideAuthority) :
    RevisedExpiatoryEffectExcludedByCanon1338p1 c :=
  ⟨reference, matched, outside⟩

theorem canon1338p1_2021_listed_penalty_effect_requires_superior_competence
    (c : RevisedExpiatoryEffectCaseByCanon1338p1)
    (survives : RevisedExpiatoryEffectSurvivesAuthorityScreenByCanon1338p1 c) :
    c.effectScope.authorityStatus = .withinAuthority :=
  survives.2.2

theorem canon1338p1_2021_excluded_effect_cannot_survive_authority_screen
    (c : RevisedExpiatoryEffectCaseByCanon1338p1)
    (excluded : RevisedExpiatoryEffectExcludedByCanon1338p1 c) :
    ¬ RevisedExpiatoryEffectSurvivesAuthorityScreenByCanon1338p1 c := by
  intro survives
  exact ConstitutingSuperiorAuthorityStatusByCanon1338p1.noConfusion
    (excluded.2.2.symm.trans survives.2.2)

theorem canon1336p1i2_1983_each_listed_object_is_a_deprivation_catalogue_entry
    (object : OriginalExpiatoryObjectAtIssueByCanon1336p1i2)
    (listed : object.kind ≠ .unrelated) :
    OriginalDeprivationCatalogueEntryByCanon1336p1i2 object := listed

theorem canon1336p1i2_1983_unrelated_object_no_deprivation_catalogue_entry
    (object : OriginalExpiatoryObjectAtIssueByCanon1336p1i2)
    (outside : object.kind = .unrelated) :
    ¬ OriginalDeprivationCatalogueEntryByCanon1336p1i2 object := by
  intro entry
  exact entry outside

theorem canon1336p1i2_1983_deprivation_is_listed :
    .deprivationOfOfficePowerRightOrHonor ∈ originalExpiatoryKindsByCanon1336 := by
  simp [originalExpiatoryKindsByCanon1336]

inductive OriginalExerciseProhibitionLocationByCanon1336p1i3 where
  | unrestrictedPlace
  | withinSpecifiedPlace (identity : Nat)
  | outsideSpecifiedPlace (identity : Nat)
  | notReviewed
  deriving DecidableEq, Repr

structure OriginalExerciseProhibitionByCanon1336p1i3 where
  object : OriginalExpiatoryObjectAtIssueByCanon1336p1i2
  locationScope : OriginalExerciseProhibitionLocationByCanon1336p1i3

def OriginalExerciseProhibitionCatalogueEntryByCanon1336p1i3
    (c : OriginalExerciseProhibitionByCanon1336p1i3) : Prop :=
  OriginalDeprivationCatalogueEntryByCanon1336p1i2 c.object ∧
    c.locationScope ≠ .notReviewed

def OriginalExerciseProhibitionCoversByCanon1336p1i3
    (c : OriginalExerciseProhibitionByCanon1336p1i3)
    (exercisedObject : OriginalExpiatoryObjectAtIssueByCanon1336p1i2)
    (exerciseWithinPlace : Nat → Bool) : Prop :=
  OriginalExerciseProhibitionCatalogueEntryByCanon1336p1i3 c ∧
    exercisedObject.identity = c.object.identity ∧ exercisedObject.kind = c.object.kind ∧
    (match c.locationScope with
     | .unrestrictedPlace => True
     | .withinSpecifiedPlace place => exerciseWithinPlace place = true
     | .outsideSpecifiedPlace place => exerciseWithinPlace place = false
     | .notReviewed => False)

theorem canon1336p1i3_1983_referenced_object_exercise_in_source_scope
    (c : OriginalExerciseProhibitionByCanon1336p1i3)
    (actualObject : OriginalExpiatoryObjectAtIssueByCanon1336p1i2)
    (whereExercised : Nat → Bool)
    (listed : OriginalExerciseProhibitionCatalogueEntryByCanon1336p1i3 c)
    (identity : actualObject.identity = c.object.identity)
    (kind : actualObject.kind = c.object.kind)
    (place : match c.locationScope with
     | .unrestrictedPlace => True
     | .withinSpecifiedPlace place => whereExercised place = true
     | .outsideSpecifiedPlace place => whereExercised place = false
     | .notReviewed => False) :
    OriginalExerciseProhibitionCoversByCanon1336p1i3 c actualObject whereExercised :=
  ⟨listed, identity, kind, place⟩

theorem canon1336p1i3_1983_different_object_no_this_exercise_prohibition
    (c : OriginalExerciseProhibitionByCanon1336p1i3)
    (actualObject : OriginalExpiatoryObjectAtIssueByCanon1336p1i2)
    (whereExercised : Nat → Bool)
    (different : actualObject.identity ≠ c.object.identity) :
    ¬ OriginalExerciseProhibitionCoversByCanon1336p1i3 c actualObject whereExercised :=
  fun covered => different covered.2.1

theorem canon1336p1i3_1983_covered_exercise_has_no_nullity_from_this_prohibition
    (c : OriginalExerciseProhibitionByCanon1336p1i3)
    (actualObject : OriginalExpiatoryObjectAtIssueByCanon1336p1i2)
    (whereExercised : Nat → Bool)
    (_covered : OriginalExerciseProhibitionCoversByCanon1336p1i3 c actualObject whereExercised) :
    OriginalExerciseProhibitionUnderNullityByCanon1336p1i3 = false := rfl

theorem canon1336p1i3_1983_exercise_prohibition_is_listed_without_nullity :
    .prohibitionOfExercise ∈ originalExpiatoryKindsByCanon1336 ∧
      OriginalAutomaticExpiatoryKindByCanon1336p2
        ⟨some .prohibitionOfExercise, false, .fixedTerm, true⟩ ∧
      OriginalExerciseProhibitionUnderNullityByCanon1336p1i3 = false := by
  simp [originalExpiatoryKindsByCanon1336,
    OriginalAutomaticExpiatoryKindByCanon1336p2,
    OriginalExerciseProhibitionUnderNullityByCanon1336p1i3]

structure OriginalPenalOfficeTransferByCanon1336p1i4 where
  currentOffice : OfficeId
  proposedDestinationOffice : OfficeId
  offenderHoldsCurrentOffice : Bool
  proposedTransferIsPenal : Bool

def OriginalPenalOfficeTransferCatalogueEntryByCanon1336p1i4
    (c : OriginalPenalOfficeTransferByCanon1336p1i4) : Prop :=
  c.offenderHoldsCurrentOffice = true ∧ c.proposedTransferIsPenal = true ∧
    c.proposedDestinationOffice ≠ c.currentOffice

theorem canon1336p1i4_1983_penal_transfer_to_distinct_office_is_catalogue_entry
    (c : OriginalPenalOfficeTransferByCanon1336p1i4)
    (holds : c.offenderHoldsCurrentOffice = true)
    (penal : c.proposedTransferIsPenal = true)
    (other : c.proposedDestinationOffice ≠ c.currentOffice) :
    OriginalPenalOfficeTransferCatalogueEntryByCanon1336p1i4 c :=
  ⟨holds, penal, other⟩

theorem canon1336p1i4_1983_same_office_no_this_penal_transfer
    (c : OriginalPenalOfficeTransferByCanon1336p1i4)
    (same : c.proposedDestinationOffice = c.currentOffice) :
    ¬ OriginalPenalOfficeTransferCatalogueEntryByCanon1336p1i4 c :=
  fun entry => entry.2.2 same

theorem canon1336p1i4_1983_penal_office_transfer_is_listed :
    .penalTransferToAnotherOffice ∈ originalExpiatoryKindsByCanon1336 := by
  simp [originalExpiatoryKindsByCanon1336]

theorem canon1336p1i5_1983_clerical_dismissal_is_listed :
    .dismissalFromClericalState ∈ originalExpiatoryKindsByCanon1336 := by
  simp [originalExpiatoryKindsByCanon1336]

structure OriginalAutomaticExpiatoryCandidateByCanon1336p2 where
  proposedPenalty : OriginalExpiatoryPenaltyByCanon1336
  proposedExerciseProhibition : Option OriginalExerciseProhibitionByCanon1336p1i3

def OriginalAutomaticExpiatoryCatalogueGateByCanon1336p2
    (c : OriginalAutomaticExpiatoryCandidateByCanon1336p2) : Prop :=
  OriginalAutomaticExpiatoryKindByCanon1336p2 c.proposedPenalty ∧
    ∃ prohibition, c.proposedExerciseProhibition = some prohibition ∧
      OriginalExerciseProhibitionCatalogueEntryByCanon1336p1i3 prohibition

theorem canon1336p2_1983_automatic_candidate_requires_item3_classification
    (c : OriginalAutomaticExpiatoryCandidateByCanon1336p2)
    (candidate : OriginalAutomaticExpiatoryCatalogueGateByCanon1336p2 c) :
    c.proposedPenalty.listedKind = some .prohibitionOfExercise ∧
      ∃ prohibition, c.proposedExerciseProhibition = some prohibition ∧
        OriginalExerciseProhibitionCatalogueEntryByCanon1336p1i3 prohibition :=
  candidate

theorem canon1336p2_1983_no_item3_prohibition_no_automatic_catalogue_ground
    (c : OriginalAutomaticExpiatoryCandidateByCanon1336p2)
    (missing : c.proposedExerciseProhibition = none) :
    ¬ OriginalAutomaticExpiatoryCatalogueGateByCanon1336p2 c := by
  intro candidate
  rcases candidate.2 with ⟨prohibition, selected, _⟩
  rw [missing] at selected
  cases selected

theorem canon1336p2_1983_only_exercise_prohibition_can_be_automatic
    (c : OriginalExpiatoryPenaltyByCanon1336)
    (automatic : OriginalAutomaticExpiatoryKindByCanon1336p2 c) :
    c.listedKind = some .prohibitionOfExercise := automatic

theorem canon1336p2_1983_deprivation_cannot_use_automatic_route
    (c : OriginalExpiatoryPenaltyByCanon1336)
    (deprivation : c.listedKind = some .deprivationOfOfficePowerRightOrHonor) :
    ¬ OriginalAutomaticExpiatoryKindByCanon1336p2 c := by
  intro automatic
  simp [OriginalAutomaticExpiatoryKindByCanon1336p2, deprivation] at automatic

/-! Original cc.1345–1352: permissions and limits are modelled as conditional
routes. In particular, original c.1345 has no revised c.1326 §1 n.4 exception
and no revised duty to punish when justice and scandal otherwise cannot be
provided for. Original c.1346 has only the moderation provision. -/
structure OriginalAbstentionCaseByCanon1345 where
  competentJudgeForThisOffense : Prop
  offenderIdentity : Nat
  offenseIdentity : Nat
  offenseEstablished : Prop
  imperfectUseOfReasonAtOffense : Prop
  offenseCommittedFromFear : Prop
  offenseCommittedFromNecessity : Prop
  offenseCommittedFromHeatOfPassion : Prop
  offenseCommittedInIntoxication : Prop
  offenseCommittedInLikeMentalDisturbance : Prop
  reformFindingReviewedOffenderIdentity : Nat
  reformFindingReviewedOffenseIdentity : Nat
  judgeFindsOtherMeansBetterForReform : Prop
  actuallyAbstainedFromPunishment : Prop

def OriginalAbstentionGroundByCanon1345 (c : OriginalAbstentionCaseByCanon1345) : Prop :=
  c.imperfectUseOfReasonAtOffense ∨ c.offenseCommittedFromFear ∨
    c.offenseCommittedFromNecessity ∨ c.offenseCommittedFromHeatOfPassion ∨
    c.offenseCommittedInIntoxication ∨ c.offenseCommittedInLikeMentalDisturbance

def BetterReformFindingForThisOffenderByCanon1345 (c : OriginalAbstentionCaseByCanon1345) : Prop :=
  c.reformFindingReviewedOffenderIdentity = c.offenderIdentity ∧
    c.reformFindingReviewedOffenseIdentity = c.offenseIdentity ∧
    c.judgeFindsOtherMeansBetterForReform

def OriginalMayAbstainByCanon1345 (c : OriginalAbstentionCaseByCanon1345) : Prop :=
  c.competentJudgeForThisOffense ∧ c.offenseEstablished ∧ OriginalAbstentionGroundByCanon1345 c ∧
    BetterReformFindingForThisOffenderByCanon1345 c

theorem canon1345_1983_each_listed_ground_allows_reform_based_abstention
    (c : OriginalAbstentionCaseByCanon1345)
    (judge : c.competentJudgeForThisOffense)
    (offense : c.offenseEstablished)
    (ground : OriginalAbstentionGroundByCanon1345 c)
    (finding : BetterReformFindingForThisOffenderByCanon1345 c) :
    OriginalMayAbstainByCanon1345 c := ⟨judge, offense, ground, finding⟩

theorem canon1345_1983_no_better_reform_finding_blocks_this_permission
    (c : OriginalAbstentionCaseByCanon1345)
    (noFinding : ¬ BetterReformFindingForThisOffenderByCanon1345 c) :
    ¬ OriginalMayAbstainByCanon1345 c :=
  fun allowed => noFinding allowed.2.2.2

theorem canon1345_1983_no_listed_ground_no_abstention_screen
    (c : OriginalAbstentionCaseByCanon1345)
    (noGround : ¬ OriginalAbstentionGroundByCanon1345 c) :
    ¬ OriginalMayAbstainByCanon1345 c :=
  fun allowed => noGround allowed.2.2.1

structure RevisedAbstentionCaseByCanon1345 where
  base : OriginalAbstentionCaseByCanon1345
  fearCausingOffenseWasGrave : Prop
  aggravationReviewedOffenderIdentity : Nat
  aggravationReviewedOffenseIdentity : Nat
  aggravationReviewCompleteForThisCase : Prop
  aggravationReview : AggravatingFactsByCanon1326p1
  /-- Any claim that another independent mitigating ground permits abstention
  despite an established c.1326 §1 n.4 mandatory consequence needs an
  independently qualified legal determination. -/
  qualifiedCompatibilityOfIndependentGroundDespiteN4 : Prop
  justiceAndAnyInflictedScandalAlternativeAdequacy : PastoralEndAdequacyByCanon1341

def RevisedIndependentGroundByCanon1345 (c : RevisedAbstentionCaseByCanon1345) : Prop :=
  c.base.imperfectUseOfReasonAtOffense ∨ c.base.offenseCommittedFromNecessity ∨
    (c.base.offenseCommittedFromFear ∧ c.fearCausingOffenseWasGrave) ∨
    c.base.offenseCommittedFromHeatOfPassion

def RevisedMentalStateGroundByCanon1345 (c : RevisedAbstentionCaseByCanon1345) : Prop :=
  c.base.offenseCommittedInIntoxication ∨ c.base.offenseCommittedInLikeMentalDisturbance

def Canon1326n4ReviewMatchesAbstentionByCanon1345 (c : RevisedAbstentionCaseByCanon1345) : Prop :=
  c.aggravationReviewedOffenderIdentity = c.base.offenderIdentity ∧
    c.aggravationReviewedOffenseIdentity = c.base.offenseIdentity ∧ c.aggravationReviewCompleteForThisCase

def Canon1326n4AggravationEstablishedByCanon1345 (c : RevisedAbstentionCaseByCanon1345) : Prop :=
  AggravationContextByCanon1326p1 c.aggravationReview ∧
    DeliberateDisturbanceOrPassionGroundByCanon1326p1i4 c.aggravationReview

def RevisedGroundRespectingCanon1326n4ByCanon1345 (c : RevisedAbstentionCaseByCanon1345) : Prop :=
  Canon1326n4ReviewMatchesAbstentionByCanon1345 c ∧
    (((RevisedIndependentGroundByCanon1345 c ∨ RevisedMentalStateGroundByCanon1345 c) ∧
      ¬ Canon1326n4AggravationEstablishedByCanon1345 c) ∨
     (RevisedIndependentGroundByCanon1345 c ∧ Canon1326n4AggravationEstablishedByCanon1345 c ∧
      c.qualifiedCompatibilityOfIndependentGroundDespiteN4))

def RevisedMayAbstainByCanon1345 (c : RevisedAbstentionCaseByCanon1345) : Prop :=
  c.base.competentJudgeForThisOffense ∧ c.base.offenseEstablished ∧
    RevisedGroundRespectingCanon1326n4ByCanon1345 c ∧
    BetterReformFindingForThisOffenderByCanon1345 c.base ∧
    c.justiceAndAnyInflictedScandalAlternativeAdequacy = .sufficient

def RevisedPunishmentRequiredByCanon1345 (c : RevisedAbstentionCaseByCanon1345) : Prop :=
  c.base.competentJudgeForThisOffense ∧ c.base.offenseEstablished ∧
    (RevisedIndependentGroundByCanon1345 c ∨ RevisedMentalStateGroundByCanon1345 c) ∧
    c.justiceAndAnyInflictedScandalAlternativeAdequacy = .insufficient

theorem canon1345_2021_necessity_of_justice_and_scandal_creates_punishment_duty
    (c : RevisedAbstentionCaseByCanon1345)
    (judge : c.base.competentJudgeForThisOffense) (offense : c.base.offenseEstablished)
    (ground : RevisedIndependentGroundByCanon1345 c ∨ RevisedMentalStateGroundByCanon1345 c)
    (necessity : c.justiceAndAnyInflictedScandalAlternativeAdequacy = .insufficient) :
    RevisedPunishmentRequiredByCanon1345 c := ⟨judge, offense, ground, necessity⟩

theorem canon1345_2021_c1326_intoxication_exception_blocks_abstention
    (c : RevisedAbstentionCaseByCanon1345)
    (noIndependentGround : ¬ RevisedIndependentGroundByCanon1345 c)
    (aggravation : Canon1326n4AggravationEstablishedByCanon1345 c) :
    ¬ RevisedMayAbstainByCanon1345 c := by
  intro permitted
  rcases permitted.2.2.1.2 with ordinary | qualified
  · exact ordinary.2 aggravation
  · exact noIndependentGround qualified.1

theorem canon1345_2021_required_punishment_blocks_abstention
    (c : RevisedAbstentionCaseByCanon1345)
    (required : RevisedPunishmentRequiredByCanon1345 c) :
    ¬ RevisedMayAbstainByCanon1345 c := by
  intro allowed
  exact PastoralEndAdequacyByCanon1341.noConfusion (required.2.2.2.symm.trans allowed.2.2.2.2)

theorem canon1345_2021_reviewed_ground_and_better_reform_and_other_repair_route_allow_abstention
    (c : RevisedAbstentionCaseByCanon1345)
    (judge : c.base.competentJudgeForThisOffense) (offense : c.base.offenseEstablished)
    (ground : RevisedGroundRespectingCanon1326n4ByCanon1345 c)
    (reform : BetterReformFindingForThisOffenderByCanon1345 c.base)
    (adequacy : c.justiceAndAnyInflictedScandalAlternativeAdequacy = .sufficient) :
    RevisedMayAbstainByCanon1345 c :=
  ⟨judge, offense, ground, reform, adequacy⟩

structure PenaltyAssignmentByCanon1346 where
  penaltyIdentity : Nat
  offenseIdentity : Nat
  mode : PenaltyMode
  deriving DecidableEq

structure OffensePenaltyAggregationCaseByCanon1346 where
  offenderIdentity : Nat
  offenses : List Nat
  establishedOffenseCommittedByPerson : Nat → Nat → Prop
  penaltyAssignments : List PenaltyAssignmentByCanon1346

def ActualOffenseScopeByCanon1346 (c : OffensePenaltyAggregationCaseByCanon1346) : Prop :=
  c.offenses.Nodup ∧ ∀ offense ∈ c.offenses,
    c.establishedOffenseCommittedByPerson offense c.offenderIdentity

def FerendaeAccumulationScopeByCanon1346 (c : OffensePenaltyAggregationCaseByCanon1346) : Prop :=
  ActualOffenseScopeByCanon1346 c ∧ 2 ≤ c.offenses.length ∧
    (c.penaltyAssignments.map PenaltyAssignmentByCanon1346.penaltyIdentity).Nodup ∧
    2 ≤ c.penaltyAssignments.length ∧
    ∀ assignment ∈ c.penaltyAssignments,
      assignment.offenseIdentity ∈ c.offenses ∧ assignment.mode = .ferendaeSententiae

structure OriginalPenaltyAggregationByCanon1346 where
  aggregation : OffensePenaltyAggregationCaseByCanon1346
  reviewedAccumulationPenaltyIds : List Nat
  competentJudgeForThisAggregation : Prop
  cumulativeFerendaePenaltiesAppearExcessive : Prop
  judgePrudentlySupportsThisModeration : Prop
  proposedModerationWithinEquitableLimits : Prop
  actualModerationChosen : Prop

def OriginalModerationPowerByCanon1346 (c : OriginalPenaltyAggregationByCanon1346) : Prop :=
  c.competentJudgeForThisAggregation ∧ FerendaeAccumulationScopeByCanon1346 c.aggregation ∧
    c.reviewedAccumulationPenaltyIds.Perm (c.aggregation.penaltyAssignments.map
      PenaltyAssignmentByCanon1346.penaltyIdentity) ∧ c.cumulativeFerendaePenaltiesAppearExcessive

def OriginalModerationPermittedByCanon1346 (c : OriginalPenaltyAggregationByCanon1346) : Prop :=
  OriginalModerationPowerByCanon1346 c ∧ c.judgePrudentlySupportsThisModeration ∧
    c.proposedModerationWithinEquitableLimits

theorem canon1346_1983_multiple_excessive_penalties_allow_equitable_moderation
    (c : OriginalPenaltyAggregationByCanon1346)
    (power : OriginalModerationPowerByCanon1346 c)
    (prudent : c.judgePrudentlySupportsThisModeration)
    (equitable : c.proposedModerationWithinEquitableLimits) :
    OriginalModerationPermittedByCanon1346 c := ⟨power, prudent, equitable⟩

theorem canon1346_1983_wrong_mode_or_unrelated_penalty_no_this_moderation
    (c : OriginalPenaltyAggregationByCanon1346)
    (notScope : ¬ FerendaeAccumulationScopeByCanon1346 c.aggregation) :
    ¬ OriginalModerationPermittedByCanon1346 c :=
  fun moderate => notScope moderate.1.2.1

structure RevisedPenaltyAggregationByCanon1346p2 where
  moderation : OriginalPenaltyAggregationByCanon1346
  vigilanceProposedForOffenderIdentity : Nat
  judgePrudentlySupportsVigilance : Prop
  actualVigilanceSelected : Prop

def MayModerateExcessivePenaltyAccumulationByCanon1346p2
    (c : RevisedPenaltyAggregationByCanon1346p2) : Prop :=
  OriginalModerationPermittedByCanon1346 c.moderation

/-- The revised clause additionally entrusts vigilance to the judge's
prudent discretion in the same excessive-accumulation case. -/
def MayPlaceOffenderUnderVigilanceByCanon1346p2
    (c : RevisedPenaltyAggregationByCanon1346p2) : Prop :=
  OriginalModerationPowerByCanon1346 c.moderation ∧
    c.vigilanceProposedForOffenderIdentity = c.moderation.aggregation.offenderIdentity ∧
    c.judgePrudentlySupportsVigilance

theorem canon1346p2_moderation_requires_multiple_offenses_and_excessive_accumulation
    (c : RevisedPenaltyAggregationByCanon1346p2)
    (moderation : MayModerateExcessivePenaltyAccumulationByCanon1346p2 c) :
    FerendaeAccumulationScopeByCanon1346 c.moderation.aggregation ∧
      c.moderation.cumulativeFerendaePenaltiesAppearExcessive :=
  ⟨moderation.1.2.1, moderation.1.2.2.2⟩

theorem canon1346p2_2021_judge_may_moderate_within_equitable_limits
    (c : RevisedPenaltyAggregationByCanon1346p2)
    (power : OriginalModerationPowerByCanon1346 c.moderation)
    (prudent : c.moderation.judgePrudentlySupportsThisModeration)
    (equitable : c.moderation.proposedModerationWithinEquitableLimits) :
    MayModerateExcessivePenaltyAccumulationByCanon1346p2 c :=
  ⟨power, prudent, equitable⟩

theorem canon1346p2_2021_judge_may_also_place_same_offender_under_vigilance
    (c : RevisedPenaltyAggregationByCanon1346p2)
    (power : OriginalModerationPowerByCanon1346 c.moderation)
    (matched : c.vigilanceProposedForOffenderIdentity = c.moderation.aggregation.offenderIdentity)
    (prudent : c.judgePrudentlySupportsVigilance) :
    MayPlaceOffenderUnderVigilanceByCanon1346p2 c :=
  ⟨power, matched, prudent⟩

def OrdinaryPenaltyCountDirectiveByCanon1346p1
    (c : OffensePenaltyAggregationCaseByCanon1346) (ordinaryCount : Nat) : Prop :=
  ActualOffenseScopeByCanon1346 c ∧ ordinaryCount = c.offenses.length

/-- The ordinary one-per-delict assignment must actually cover each distinct
established offense. Equal cardinalities alone would permit missing and
duplicated assignments. Exceptional moderation is separately governed. -/
def OrdinaryOnePenaltyPerOffenseByCanon1346 (c : OffensePenaltyAggregationCaseByCanon1346) : Prop :=
  ActualOffenseScopeByCanon1346 c ∧
    (c.penaltyAssignments.map PenaltyAssignmentByCanon1346.offenseIdentity).Perm c.offenses ∧
    (c.penaltyAssignments.map PenaltyAssignmentByCanon1346.penaltyIdentity).Nodup

theorem canon1346p1_2021_ordinary_count_is_per_offense
    (c : OffensePenaltyAggregationCaseByCanon1346)
    (scope : ActualOffenseScopeByCanon1346 c) :
    OrdinaryPenaltyCountDirectiveByCanon1346p1 c c.offenses.length := ⟨scope, rfl⟩

theorem canon1346p1_ordinary_penalty_count_matches_offense_count
    (c : OffensePenaltyAggregationCaseByCanon1346)
    (ordinaryRule : OrdinaryOnePenaltyPerOffenseByCanon1346 c) :
    c.penaltyAssignments.length = c.offenses.length := by
  simpa using ordinaryRule.2.1.length_eq

theorem canon1346p1_2021_identified_one_per_offense_assignment_fulfills_ordinary_rule
    (c : OffensePenaltyAggregationCaseByCanon1346)
    (scope : ActualOffenseScopeByCanon1346 c)
    (perOffense : (c.penaltyAssignments.map PenaltyAssignmentByCanon1346.offenseIdentity).Perm c.offenses)
    (distinctPenalties : (c.penaltyAssignments.map PenaltyAssignmentByCanon1346.penaltyIdentity).Nodup) :
    OrdinaryOnePenaltyPerOffenseByCanon1346 c := ⟨scope, perOffense, distinctPenalties⟩

theorem canon1347p1_1983_warning_and_time_satisfy_censure_validity_requirement
    (c : CensureWarningCaseByCanon1347)
    (offender : c.warnedOffender = c.offender) (delict : c.warnedDelict = c.delict)
    (warning : 0 < c.warningCount) (purpose : c.warnedToWithdrawFromContumacy)
    (interval : c.qualifyingWarningAt < c.allowedRepentanceUntil)
    (elapsed : c.allowedRepentanceUntil ≤ c.impositionAt)
    (adequate : c.allottedTimeAdequateForRepentance) :
    CensureValidityRequirementByCanon1347 c :=
  ⟨offender, delict, warning, purpose, interval, elapsed, adequate⟩

theorem canon1347p1_2021_warning_omission_blocks_censure_validity_requirement
    (c : CensureWarningCaseByCanon1347) (noWarning : c.warningCount = 0) :
    ¬ CensureValidityRequirementByCanon1347 c :=
  canon1347p1_warning_omission_blocks_validity_requirement c noWarning

theorem canon1347p2_1983_repentance_and_reparation_or_promise_end_contumacy
    (c : CensureContumacyCaseByCanon1347)
    (repentance : c.trulyRepentedOf c.offender c.delict)
    (repair : (c.adequatelyRepairedHarmOf c.offender c.delict ∧
      c.adequatelyRepairedScandalOf c.offender c.delict) ∨
      c.seriouslyPromisedAdequateRepairOfHarmAndScandal c.offender c.delict) :
    ContumacyDepartedByCanon1347p2 c := ⟨repentance, repair⟩

theorem canon1347p2_2021_missing_repentance_blocks_departure_from_contumacy
    (c : CensureContumacyCaseByCanon1347)
    (noRepentance : ¬ c.trulyRepentedOf c.offender c.delict) :
    ¬ ContumacyDepartedByCanon1347p2 c := by
  intro departed
  exact noRepentance departed.1

theorem canon1347p2_2021_repentance_and_repair_or_serious_promise_establish_departure
    (c : CensureContumacyCaseByCanon1347)
    (repentance : c.trulyRepentedOf c.offender c.delict)
    (repair : (c.adequatelyRepairedHarmOf c.offender c.delict ∧
      c.adequatelyRepairedScandalOf c.offender c.delict) ∨
      c.seriouslyPromisedAdequateRepairOfHarmAndScandal c.offender c.delict) :
    ContumacyDepartedByCanon1347p2 c := ⟨repentance, repair⟩

theorem canon1350p1_1983_nondismissal_penalty_protects_clerical_sustenance
    (c : ClericalSustenanceCaseByCanon1350p1)
    (cleric : c.subjectIsClericAtImposition) (imposition : c.proposedPenaltyIsToBeImposed)
    (notDismissal : c.penaltyKind ≠ .dismissalFromClericalState) :
    ClericalSustenanceMustBeProtectedByCanon1350p1 c := ⟨cleric, imposition, notDismissal⟩

theorem canon1350p2_1983_need_creates_care_duty_without_assuming_provision
    (c : DismissalCareCaseByCanon1350p2)
    (dismissed : c.actuallyDismissedFromClericalStateByPenalty c.dismissedPerson c.dismissalPenalty)
    (need : c.trulyInNeedBecauseOfPenalty c.dismissedPerson c.dismissalPenalty)
    (ordinary : c.competentOrdinaryForDismissedPerson c.respondingOrdinary c.dismissedPerson) :
    OriginalCareDutyByCanon1350p2 c := ⟨dismissed, need, ordinary⟩

theorem canon1350p2_1983_best_possible_care_proposal_meets_local_screen
    (c : DismissalCareProposalByCanon1350p2) (duty : OriginalCareDutyByCanon1350p2 c.care)
    (feasible : OriginalFeasibleCareMethodByCanon1350p2 c c.proposedMethod)
    (best : ∀ other, OriginalFeasibleCareMethodByCanon1350p2 c other →
      ¬ c.betterCareForPersonThan other c.proposedMethod) :
    OriginalBestPossibleCareScreenByCanon1350p2 c := ⟨duty, feasible, best⟩

abbrev OriginalContinuingPenaltyByCanon1351 := ContinuingPenaltyByCanon1351

abbrev OriginalPenaltyStillBindsByCanon1351 := PenaltyContinuesByCanon1351

def OriginalAuthorityRightEndedForPenaltyByCanon1351
    (c : ContinuingPenaltyByCanon1351) (authority : PhysicalPersonId) (role : AuthorityRoleByCanon1351) : Prop :=
  (role = .constituted ∨ role = .imposed) ∧
    c.authorityPerformedRoleForPenalty authority role c.penalty ∧ c.authorityRightHasEnded authority

theorem canon1351_1983_penalty_binds_everywhere_after_authority_ceases
    (c : OriginalContinuingPenaltyByCanon1351)
    (attached : c.penaltyActuallyAttachedToOffender c.offender c.penalty)
    (notTerminated : c.noIndependentTerminationOfPenaltyReviewed c.offender c.penalty)
    (noException : ∀ location, c.expressExceptionReview c.offender c.penalty location = .noneApplicable) :
    OriginalPenaltyStillBindsByCanon1351 c :=
  canon1351_penalty_survives_authority_ceasing_unless_law_says_otherwise c attached notTerminated noException

theorem canon1351_1983_authoritys_right_ending_does_not_end_penalty
    (c : OriginalContinuingPenaltyByCanon1351) (authority : PhysicalPersonId) (role : AuthorityRoleByCanon1351)
    (_ended : OriginalAuthorityRightEndedForPenaltyByCanon1351 c authority role)
    (attached : c.penaltyActuallyAttachedToOffender c.offender c.penalty)
    (notTerminated : c.noIndependentTerminationOfPenaltyReviewed c.offender c.penalty)
    (noException : ∀ location, c.expressExceptionReview c.offender c.penalty location = .noneApplicable) :
    OriginalPenaltyStillBindsByCanon1351 c :=
  canon1351_1983_penalty_binds_everywhere_after_authority_ceases c attached notTerminated noException

theorem canon1352p1_1983_danger_of_death_suspends_sacrament_prohibition
    (c : SacramentalReceptionProhibitionCaseByCanon1352p1) (atTime : Instant)
    (prohibition : c.underlyingPenaltyProhibitsActAt c.offender c.penalty c.prohibitedAct atTime)
    (reception : c.actKind = .receiveSacrament ∨ c.actKind = .receiveSacramental)
    (danger : c.offenderInDangerOfDeathAt c.offender atTime) :
    SuspensionByDangerOfDeathByCanon1352p1 c atTime := ⟨prohibition, reception, danger⟩

theorem canon1352p2_1983_undeclared_nonnotorious_penalty_suspends_only_for_risk
    (c : PenaltyObservanceByCanon1352) (component : ActId)
    (review : UndeclaredNonnotoriousAutomaticPenaltyReviewByCanon1352p2 c)
    (underlying : c.underlyingObservanceComponent c.offender c.penalty component c.assessedAt)
    (risk : c.cannotObserveComponentWithoutGraveScandal c.offender c.penalty component c.currentPlace c.assessedAt ∨
      c.cannotObserveComponentWithoutInfamy c.offender c.penalty component c.currentPlace c.assessedAt) :
    ObservanceDutySuspendedByCanon1352p2 c component := ⟨review, underlying, risk⟩

theorem canon1352p2_1983_whole_suspension_requires_every_component
    (c : PenaltyObservanceByCanon1352) (h : WholeObservanceDutySuspendedByCanon1352p2 c)
    (component : ActId) (underlying : c.underlyingObservanceComponent c.offender c.penalty component c.assessedAt) :
    ObservanceDutySuspendedByCanon1352p2 c component := h.2 component underlying

theorem canon1354p1_1983_dispensation_or_exemption_is_additional_remission_power
    (c : DispensationRemissionCaseByCanon1354p1)
    (samePenalty : c.normConstitutesOrThreatensPenalty c.norm c.associatedPenalty)
    (power : DispensationOrExemptionPowerByCanon1354p1 c) :
    RemissionCompetenceByCanon1354p1 c := ⟨samePenalty, power⟩

theorem canon1354p2_1983_law_or_precept_can_grant_other_remission_power
    (c : PenalNormRemissionGrantByCanon1354p2)
    (constituting : c.normValidlyConstitutesPenalty c.norm c.penalty) :
    MayGrantRemissionPowerByCanon1354p2 c := constituting

theorem canon1354p2_1983_actual_grant_establishes_additional_competence
    (c : PenalNormRemissionGrantByCanon1354p2) (constituting : MayGrantRemissionPowerByCanon1354p2 c)
    (grant : c.actualGrantForThisScope c.norm c.penalty c.proposedRemittingAuthority c.subjectOfRemission) :
    RemissionCompetenceByCanon1354p2 c := ⟨constituting, grant⟩

theorem canon1354p3_1983_reserved_remission_requires_strict_interpretation
    (c : ApostolicRemissionReservationByCanon1354p3)
    (reserved : c.actualApostolicSeeReservation c.reservation c.penalty c.recipient) :
    StrictReservationInterpretationDutyByCanon1354p3 c := reserved

theorem canon1354p3_1983_qualified_matching_strict_scope_respects_reservation
    (c : ApostolicRemissionReservationByCanon1354p3) (duty : StrictReservationInterpretationDutyByCanon1354p3 c)
    (reviewed : c.qualifiedStrictInterpretationReviewed)
    (matchingScope : ∀ p a, c.proposedInterpretationScope p a ↔ c.strictlyInterpretedScope p a) :
    ReservationRespectedByCanon1354p3 c := ⟨duty, reviewed, matchingScope⟩


/-! The original c.1355 §1 n.2 requires presence in the local Ordinary's
place. Its §2 also allows an offense-site connection for an undeclared
automatic penalty. These jurisdictional routes are kept separate. -/
inductive OriginalLawRemissionRoleByCanon1355 where
  | promotingOrdinary | decreeImposingOrdinary | localOrdinary | subjectOrdinary
  | territoryOrOffenseOrdinary | bishopInConfession
  deriving DecidableEq

abbrev OriginalLawRemissionCaseByCanon1355 := RemissionCaseByCanon1355

def OriginalMayRemitLawPenaltyByCanon1355
    (c : OriginalLawRemissionCaseByCanon1355)
    (role : OriginalLawRemissionRoleByCanon1355) : Prop :=
  match role with
  | .promotingOrdinary => OriginalLawPenaltyScopeByCanon1355p1 c.base ∧ PromotingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation
  | .decreeImposingOrdinary => OriginalLawPenaltyScopeByCanon1355p1 c.base ∧
      DecreeingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation
  | .localOrdinary => OriginalLawPenaltyScopeByCanon1355p1 c.base ∧
      LocalOrdinaryWithConsultationByCanon1355p1i2 c.base c.participation c.localConsultation
  | .subjectOrdinary => UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c.base ∧ OrdinaryOfSubjectByCanon1355p2 c.base c.undeclaredRelations
  | .territoryOrOffenseOrdinary => UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c.base ∧
      OrdinaryOfTerritoryOrOffenseByCanon1355p2 c.base c.undeclaredRelations
  | .bishopInConfession => UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c.base ∧ BishopInSacramentalConfessionByCanon1355p2 c.base c.undeclaredRelations

theorem canon1355p1_1983_only_imposed_or_declared_unreserved_law_penalty_uses_first_route
    (c : OriginalLawRemissionCaseByCanon1355)
    (permitted : OriginalMayRemitLawPenaltyByCanon1355 c .promotingOrdinary ∨
      OriginalMayRemitLawPenaltyByCanon1355 c .decreeImposingOrdinary ∨
      OriginalMayRemitLawPenaltyByCanon1355 c .localOrdinary) :
    OriginalLawPenaltyScopeByCanon1355p1 c.base := by
  rcases permitted with promoted | decreed | localRoute
  · exact promoted.1
  · exact decreed.1
  · exact localRoute.1

theorem canon1355p1_1983_law_and_actual_stage_and_no_apostolic_reservation_establish_scope
    (c : LawPenaltyRemissionCaseByCanon1355)
    (law : c.lawConstitutesPenalty c.law c.penalty)
    (stage : c.currentPenaltyStageForOffender c.offender c.penalty = .imposed ∨
      c.currentPenaltyStageForOffender c.offender c.penalty = .declared)
    (notReserved : c.apostolicReservationReview c.penalty = .notReservedToApostolicSee) :
    OriginalLawPenaltyScopeByCanon1355p1 c := ⟨law, stage, notReserved⟩

theorem canon1355p1i1_1983_promoting_ordinary_has_first_remission_route
    (c : OriginalLawRemissionCaseByCanon1355) (scope : OriginalLawPenaltyScopeByCanon1355p1 c.base)
    (promoted : PromotingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation) :
    OriginalMayRemitLawPenaltyByCanon1355 c .promotingOrdinary := ⟨scope, promoted⟩

theorem canon1355p1i1_1983_decree_imposing_ordinary_has_separate_remission_route
    (c : OriginalLawRemissionCaseByCanon1355) (scope : OriginalLawPenaltyScopeByCanon1355p1 c.base)
    (imposedOrDeclared : DecreeingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation) :
    OriginalMayRemitLawPenaltyByCanon1355 c .decreeImposingOrdinary := ⟨scope, imposedOrDeclared⟩

theorem canon1355p1i1_1983_promoting_route_requires_that_ordinary_to_promote
    (c : OriginalLawRemissionCaseByCanon1355)
    (permitted : OriginalMayRemitLawPenaltyByCanon1355 c .promotingOrdinary) :
    PromotingOrdinaryForPenaltyByCanon1355p1i1 c.base c.base.prospectiveRemitter c.participation := permitted.2

theorem canon1355p1i2_1983_local_ordinary_needs_presence_and_consultation
    (c : OriginalLawRemissionCaseByCanon1355) (scope : OriginalLawPenaltyScopeByCanon1355p1 c.base)
    (localRoute : LocalOrdinaryWithConsultationByCanon1355p1i2 c.base c.participation c.localConsultation) :
    OriginalMayRemitLawPenaltyByCanon1355 c .localOrdinary := ⟨scope, localRoute⟩

theorem canon1355p2_1983_undeclared_automatic_law_penalty_has_three_routes
    (c : OriginalLawRemissionCaseByCanon1355) (scope : UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c.base)
    (route : OrdinaryOfSubjectByCanon1355p2 c.base c.undeclaredRelations ∨
      OrdinaryOfTerritoryOrOffenseByCanon1355p2 c.base c.undeclaredRelations ∨
      BishopInSacramentalConfessionByCanon1355p2 c.base c.undeclaredRelations) :
    OriginalMayRemitLawPenaltyByCanon1355 c .subjectOrdinary ∨
      OriginalMayRemitLawPenaltyByCanon1355 c .territoryOrOffenseOrdinary ∨
      OriginalMayRemitLawPenaltyByCanon1355 c .bishopInConfession := by
  rcases route with subject | territory | bishop
  · exact Or.inl ⟨scope, subject⟩
  · exact Or.inr (Or.inl ⟨scope, territory⟩)
  · exact Or.inr (Or.inr ⟨scope, bishop⟩)

/-! Original c.1356 names the local Ordinary and, for an imposed or declared
penalty, the Ordinary who promoted or decreed the case. Its author is the
person consulted under §2, not a third listed remission role. -/
inductive OriginalPreceptRemissionRoleByCanon1356 where
  | localOrdinary | promotingOrdinary
  deriving DecidableEq

structure OriginalPreceptRemissionCaseByCanon1356 where
  base : PreceptPenaltyScopeByCanon1356
  localOrdinary : LocalOrdinaryPresenceByCanon1356
  participation : RemissionOrdinaryParticipationReviewByCanon1355p1i1
  consultation : PreceptRemissionConsultationByCanon1356

def OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2
    (c : OriginalPreceptRemissionCaseByCanon1356) : Prop :=
  c.base.actualAuthorOfPrecept c.base.preceptAuthor c.base.precept ∧
  (PriorConsultationForPreceptRemissionByCanon1356 c.base c.consultation c.base.preceptAuthor ∨
    ExtraordinaryConsultationImpossibilityByCanon1356 c.base c.consultation c.base.preceptAuthor)

def ImposedOrDeclaredPreceptPenaltyByCanon1356 (c : PreceptPenaltyScopeByCanon1356) : Prop :=
  c.currentPenaltyStageForOffender c.offender c.penalty = .imposed ∨
  c.currentPenaltyStageForOffender c.offender c.penalty = .declared

def OriginalPreceptCompetenceByCanon1356p1
    (c : OriginalPreceptRemissionCaseByCanon1356) (role : OriginalPreceptRemissionRoleByCanon1356) : Prop :=
  ParentPreceptPenaltyScopeByCanon1356p1 c.base ∧
  match role with
  | .localOrdinary => ActualLocalOrdinaryByCanon1356 c.base c.localOrdinary
  | .promotingOrdinary => ImposedOrDeclaredPreceptPenaltyByCanon1356 c.base ∧
      OrdinaryParticipatedForPreceptPenaltyByCanon1356 c.base c.participation

def OriginalMayRemitPreceptPenaltyByCanon1356
    (c : OriginalPreceptRemissionCaseByCanon1356) (role : OriginalPreceptRemissionRoleByCanon1356) : Prop :=
  OriginalPreceptCompetenceByCanon1356p1 c role ∧ OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2 c

theorem canon1356p1_1983_apostolic_precept_excludes_both_listed_routes
    (c : OriginalPreceptRemissionCaseByCanon1356)
    (apostolic : c.base.preceptIssuerReview c.base.preceptAuthor c.base.precept = .issuedByApostolicSee)
    (role : OriginalPreceptRemissionRoleByCanon1356) :
    ¬ OriginalPreceptCompetenceByCanon1356p1 c role := by
  intro permitted
  have wrong := apostolic.symm.trans permitted.1.2.2.1
  contradiction

theorem canon1356p1_1983_actual_precept_penalty_and_nonapostolic_author_establish_scope
    (c : PreceptPenaltyScopeByCanon1356)
    (constituted : c.preceptConstitutesPenalty c.precept c.penalty)
    (author : c.actualAuthorOfPrecept c.preceptAuthor c.precept)
    (notApostolic : c.preceptIssuerReview c.preceptAuthor c.precept = .issuedByOtherAuthority)
    (attached : PreceptPenaltyAttachedForRemissionByCanon1356 c) :
    ParentPreceptPenaltyScopeByCanon1356p1 c := ⟨constituted, author, notApostolic, attached⟩

theorem canon1356p1i1_1983_local_ordinary_requires_local_presence
    (c : OriginalPreceptRemissionCaseByCanon1356) (scope : ParentPreceptPenaltyScopeByCanon1356p1 c.base)
    (consulted : OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2 c)
    (present : ActualLocalOrdinaryByCanon1356 c.base c.localOrdinary) :
    OriginalMayRemitPreceptPenaltyByCanon1356 c .localOrdinary := ⟨⟨scope, present⟩, consulted⟩

theorem canon1356p1i2_1983_promoting_ordinary_needs_imposed_or_declared_penalty
    (c : OriginalPreceptRemissionCaseByCanon1356) (scope : ParentPreceptPenaltyScopeByCanon1356p1 c.base)
    (consulted : OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2 c)
    (stage : ImposedOrDeclaredPreceptPenaltyByCanon1356 c.base)
    (promoted : OrdinaryParticipatedForPreceptPenaltyByCanon1356 c.base c.participation) :
    OriginalMayRemitPreceptPenaltyByCanon1356 c .promotingOrdinary := ⟨⟨scope, stage, promoted⟩, consulted⟩

theorem canon1356p2_1983_no_author_consultation_needs_extraordinary_impossibility
    (c : OriginalPreceptRemissionCaseByCanon1356)
    (notConsulted : ¬ PriorConsultationForPreceptRemissionByCanon1356 c.base c.consultation c.base.preceptAuthor)
    (satisfied : OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2 c) :
    ExtraordinaryConsultationImpossibilityByCanon1356 c.base c.consultation c.base.preceptAuthor :=
  satisfied.2.resolve_left notConsulted

theorem canon1356p2_1983_actual_author_consulted_before_remission
    (c : OriginalPreceptRemissionCaseByCanon1356)
    (author : c.base.actualAuthorOfPrecept c.base.preceptAuthor c.base.precept)
    (consulted : PriorConsultationForPreceptRemissionByCanon1356 c.base c.consultation c.base.preceptAuthor) :
    OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2 c := ⟨author, Or.inl consulted⟩

theorem canon1356p2_1983_extraordinary_circumstances_cause_impossibility
    (c : OriginalPreceptRemissionCaseByCanon1356)
    (author : c.base.actualAuthorOfPrecept c.base.preceptAuthor c.base.precept)
    (impossible : ExtraordinaryConsultationImpossibilityByCanon1356 c.base c.consultation c.base.preceptAuthor) :
    OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2 c := ⟨author, Or.inr impossible⟩

/-! Original remission and prescription clauses, with the original periods
and original numbering kept apart from the registered revision. Cross-canon
conditions and offense classifications remain review inputs. -/
theorem canon1357p1_1983_only_undeclared_automatic_excommunication_or_interdict
    (c : ConfessionalRemissionByCanon1357)
    (route : RemissionPermittedInConfessionByCanon1357p1 c) :
    (c.base.censureKind c.base.censure = .excommunication ∨ c.base.censureKind c.base.censure = .interdict) ∧
      c.base.penaltyMode c.base.censure = .lataeSententiae ∧
      c.base.censureAttachmentStage c.base.penitent c.base.censure = .incurredUndeclared :=
  ⟨route.1, route.2.1, route.2.2.1⟩

/-- The listed referral and obedience duties are the required contents of
the burden the confessor is to impose; no actual imposition or re-incurrence
is inferred solely from these duties. -/
inductive ReferralObligationByCanon1357p2 where
  | withinMonth | obeyAuthority | underPainOfReincurrence | appropriatePenance
  | urgentRepair (kind : ReferralRepairKindByCanon1357)
  deriving DecidableEq

inductive ReferralDutyByCanon1357p2
    (c : ConfessionalRemissionByCanon1357) : ReferralObligationByCanon1357p2 → Prop where
  | withinMonth : ActualConfessionalRemissionByCanon1357 c → ReferralDutyByCanon1357p2 c .withinMonth
  | obeyAuthority : ActualConfessionalRemissionByCanon1357 c → ReferralDutyByCanon1357p2 c .obeyAuthority
  | underPainOfReincurrence : ActualConfessionalRemissionByCanon1357 c →
      ReferralDutyByCanon1357p2 c .underPainOfReincurrence
  | appropriatePenance : ActualConfessionalRemissionByCanon1357 c →
      ReferralDutyByCanon1357p2 c .appropriatePenance
  | urgentRepair (kind : ReferralRepairKindByCanon1357) : ActualConfessionalRemissionByCanon1357 c →
      ReferralRepairRequiredByCanon1357p2 c kind → ReferralDutyByCanon1357p2 c (.urgentRepair kind)

theorem canon1357p2_1983_remission_creates_referral_duty
    (c : ConfessionalRemissionByCanon1357)
    (remitted : ActualConfessionalRemissionByCanon1357 c) :
    ReferralDutyByCanon1357p2 c .withinMonth ∧
      ReferralDutyByCanon1357p2 c .obeyAuthority ∧
      ReferralDutyByCanon1357p2 c .underPainOfReincurrence ∧
      ReferralDutyByCanon1357p2 c .appropriatePenance :=
  ⟨.withinMonth remitted, .obeyAuthority remitted, .underPainOfReincurrence remitted, .appropriatePenance remitted⟩

theorem canon1357p2_2021_remission_creates_referral_duty
    (c : ConfessionalRemissionByCanon1357)
    (remitted : ActualConfessionalRemissionByCanon1357 c) :
    ReferralDutyByCanon1357p2 c .withinMonth ∧
      ReferralDutyByCanon1357p2 c .obeyAuthority ∧
      ReferralDutyByCanon1357p2 c .underPainOfReincurrence ∧
      ReferralDutyByCanon1357p2 c .appropriatePenance :=
  ⟨.withinMonth remitted, .obeyAuthority remitted, .underPainOfReincurrence remitted, .appropriatePenance remitted⟩

theorem canon1357p2_urgent_repair_extent_requires_imposition
    (c : ConfessionalRemissionByCanon1357) (kind : ReferralRepairKindByCanon1357)
    (remitted : ActualConfessionalRemissionByCanon1357 c)
    (urgent : ReferralRepairRequiredByCanon1357p2 c kind) :
    ReferralDutyByCanon1357p2 c (.urgentRepair kind) := .urgentRepair kind remitted urgent

structure Canon976RemittedCensureCaseByCanon1357p3 where
  censuredPerson : PhysicalPersonId
  censure : EventId
  priest : SubjectId
  remission : EventId
  dangerEpisode : EventId
  actualRemissionTime : Instant
  actualCensure : EventId → Prop
  actualRemissionUnderCanon976 : SubjectId → PhysicalPersonId → EventId → EventId → EventId → Instant → Prop
  attachmentStageBeforeRemission : PhysicalPersonId → EventId → LawPenaltyAttachmentStageByCanon1355
  reservedToApostolicSeeBeforeRemission : EventId → Prop

def RemittedImposedDeclaredOrReservedCensureByCanon1357p3 (c : Canon976RemittedCensureCaseByCanon1357p3) : Prop :=
  c.actualCensure c.censure ∧
  c.actualRemissionUnderCanon976 c.priest c.censuredPerson c.censure c.remission c.dangerEpisode c.actualRemissionTime ∧
  (c.attachmentStageBeforeRemission c.censuredPerson c.censure = .imposed ∨
    c.attachmentStageBeforeRemission c.censuredPerson c.censure = .declared ∨
    (c.attachmentStageBeforeRemission c.censuredPerson c.censure = .incurredUndeclared ∧
      c.reservedToApostolicSeeBeforeRemission c.censure))

structure OriginalCanon976RecoveryByCanon1357p3 where
  base : Canon976RemittedCensureCaseByCanon1357p3
  recoveryTime : Instant
  recoveredFromDanger : PhysicalPersonId → EventId → Instant → Prop

def OriginalRecoveryAfterRemissionByCanon1357p3 (c : OriginalCanon976RecoveryByCanon1357p3) : Prop :=
  c.base.actualRemissionTime.tick ≤ c.recoveryTime.tick ∧
  c.recoveredFromDanger c.base.censuredPerson c.base.dangerEpisode c.recoveryTime

/-- The same recourse burden is activated on the original recovery event;
the censure need not be re-incurred and recourse need not already have occurred. -/
inductive OriginalReferralDutyByCanon1357p3
    (c : OriginalCanon976RecoveryByCanon1357p3) : Prop where
  | afterRecovery : OriginalRecoveryAfterRemissionByCanon1357p3 c →
      RemittedImposedDeclaredOrReservedCensureByCanon1357p3 c.base →
      OriginalReferralDutyByCanon1357p3 c

theorem canon1357p3_1983_recovery_creates_same_referral_duty
    (c : OriginalCanon976RecoveryByCanon1357p3)
    (recovered : OriginalRecoveryAfterRemissionByCanon1357p3 c)
    (remitted : RemittedImposedDeclaredOrReservedCensureByCanon1357p3 c.base) :
    OriginalReferralDutyByCanon1357p3 c := .afterRecovery recovered remitted

def SameRecourseBurdenFulfilledByCanon1357p3 (c : Canon976RemittedCensureCaseByCanon1357p3)
    (start : Instant) (review : ConfessionalReferralReviewByCanon1357) : Prop :=
  TimelyIdentifiedConfessionalRecourse c.censuredPerson c.censure c.remission c.priest start review ∧
  review.penitentAbidesByRecipientInstructions c.censuredPerson c.censure c.remission review.recipient

def OriginalReferralBurdenAfterRecoveryByCanon1357p3 (c : OriginalCanon976RecoveryByCanon1357p3)
    (review : ConfessionalReferralReviewByCanon1357) : Prop :=
  OriginalReferralDutyByCanon1357p3 c ∧ SameRecourseBurdenFulfilledByCanon1357p3 c.base c.recoveryTime review

structure RevisedCanon976DangerCessationByCanon1357p3 where
  base : Canon976RemittedCensureCaseByCanon1357p3
  cessationTime : Instant
  dangerHasCeased : PhysicalPersonId → EventId → Instant → Prop

def DangerCeasedAfterRemissionByCanon1357p3 (c : RevisedCanon976DangerCessationByCanon1357p3) : Prop :=
  c.base.actualRemissionTime.tick ≤ c.cessationTime.tick ∧
  c.dangerHasCeased c.base.censuredPerson c.base.dangerEpisode c.cessationTime

inductive RevisedReferralDutyByCanon1357p3
    (c : RevisedCanon976DangerCessationByCanon1357p3) : Prop where
  | afterDanger : DangerCeasedAfterRemissionByCanon1357p3 c →
      RemittedImposedDeclaredOrReservedCensureByCanon1357p3 c.base →
      RevisedReferralDutyByCanon1357p3 c

def ReferralRequiredAfterCanon976DangerByCanon1357p3 (c : RevisedCanon976DangerCessationByCanon1357p3) : Prop :=
  RevisedReferralDutyByCanon1357p3 c

theorem canon1357p3_2021_danger_ceasing_creates_referral_duty
    (c : RevisedCanon976DangerCessationByCanon1357p3)
    (dangerCeased : DangerCeasedAfterRemissionByCanon1357p3 c)
    (remitted : RemittedImposedDeclaredOrReservedCensureByCanon1357p3 c.base) :
    RevisedReferralDutyByCanon1357p3 c := .afterDanger dangerCeased remitted

def RevisedReferralBurdenAfterDangerByCanon1357p3 (c : RevisedCanon976DangerCessationByCanon1357p3)
    (review : ConfessionalReferralReviewByCanon1357) : Prop :=
  RevisedReferralDutyByCanon1357p3 c ∧ SameRecourseBurdenFulfilledByCanon1357p3 c.base c.cessationTime review

/-- Explicit contents of the same recourse burden, including its source's
re-incurrence qualifier, but without deciding actual re-incurrence. -/
inductive SameRecourseObligationByCanon1357p3 : ReferralObligationByCanon1357p2 → Prop where
  | recourseWithinMonth : SameRecourseObligationByCanon1357p3 .withinMonth
  | obeyRecipient : SameRecourseObligationByCanon1357p3 .obeyAuthority
  | underPainOfReincurrence : SameRecourseObligationByCanon1357p3 .underPainOfReincurrence

def OriginalSameRecourseObligationByCanon1357p3 (c : OriginalCanon976RecoveryByCanon1357p3)
    (obligation : ReferralObligationByCanon1357p2) : Prop :=
  OriginalReferralDutyByCanon1357p3 c ∧ SameRecourseObligationByCanon1357p3 obligation

def RevisedSameRecourseObligationByCanon1357p3 (c : RevisedCanon976DangerCessationByCanon1357p3)
    (obligation : ReferralObligationByCanon1357p2) : Prop :=
  RevisedReferralDutyByCanon1357p3 c ∧ SameRecourseObligationByCanon1357p3 obligation

structure OriginalCensureRemissionByCanon1358 where
  base : CensureRemissionScopeByCanon1358

def OriginalCensureRemissionEligibleByCanon1358p1
    (c : OriginalCensureRemissionByCanon1358) : Prop :=
  SameCensureContumacyDepartedByCanon1358p1 c.base

inductive OriginalNonDenialDutyByCanon1358p1
    (c : OriginalCensureRemissionByCanon1358) : Prop where
  | afterDeparture : OriginalCensureRemissionEligibleByCanon1358p1 c →
      QualifiedCensureRemitterByCanon1358 c.base → OriginalNonDenialDutyByCanon1358p1 c

theorem canon1358p1_1983_departure_creates_non_denial_duty
    (c : OriginalCensureRemissionByCanon1358)
    (departed : OriginalCensureRemissionEligibleByCanon1358p1 c)
    (qualified : QualifiedCensureRemitterByCanon1358 c.base) :
    OriginalNonDenialDutyByCanon1358p1 c := .afterDeparture departed qualified

theorem canon1358p1_1983_mismatched_contumacy_cannot_establish_remission_condition
    (c : OriginalCensureRemissionByCanon1358)
    (different : c.base.contumacy.delict ≠ c.base.delict) :
    ¬ OriginalCensureRemissionEligibleByCanon1358p1 c :=
  fun eligible => different eligible.2.2.1

def OriginalRemedyAdditionPermittedByCanon1358p2
    (c : CensureRemissionAccompanimentByCanon1358p2) : Prop :=
  AccompanyingMeasurePermittedByCanon1358p2 c

theorem canon1358p2_1983_remitter_may_add_remedy_or_penance
    (c : CensureRemissionAccompanimentByCanon1358p2)
    (remits : ActualCensureRemitterByCanon1358p2 c)
    (measure : AccompanyingMeasureConditionByCanon1358p2 c) :
    OriginalRemedyAdditionPermittedByCanon1358p2 c := ⟨remits, measure⟩

theorem canon1358p2_1983_competence_without_actual_remission_does_not_establish_route
    (c : CensureRemissionAccompanimentByCanon1358p2)
    (noRemission : ¬ c.actualCensureRemission c.base.prospectiveRemitter c.base.offender c.base.censure c.base.proposedRemission) :
    ¬ OriginalRemedyAdditionPermittedByCanon1358p2 c :=
  fun allowed => noRemission allowed.1.2

theorem canon1359_1983_general_remission_excludes_bad_faith_omission
    (c : MultiplePenaltyRemissionByCanon1359) (penalty : EventId)
    (general : c.remissionScopeReview c.remission = .general)
    (omitted : c.concealmentReview c.offender c.petition penalty = .concealedInBadFaith) :
    ¬ PenaltyRemittedByCanon1359 c penalty :=
  canon1359_general_remission_excludes_maliciously_omitted_penalties c penalty general omitted

structure OriginalGraveFearRemissionByCanon1360 where
  base : PurportedPenaltyRemissionByCanon1360
  fearReview : GraveFearExtortionReviewByCanon1360

/-- This is the original clause's positive nullity ground. Failure to
establish this ground does not establish validity. -/
def OriginalRemissionInvalidByCanon1360 (c : OriginalGraveFearRemissionByCanon1360) : Prop :=
  ActualPurportedRemissionByCanon1360 c.base ∧ RemissionExtortedByGraveFearByCanon1360 c.base c.fearReview

theorem canon1360_1983_grave_fear_extortion_invalidates_remission
    (c : OriginalGraveFearRemissionByCanon1360)
    (remission : ActualPurportedRemissionByCanon1360 c.base)
    (fear : RemissionExtortedByGraveFearByCanon1360 c.base c.fearReview) :
    OriginalRemissionInvalidByCanon1360 c := ⟨remission, fear⟩

structure OriginalRemissionFormByCanon1361 where
  base : ProposedPenaltyRemissionByCanon1361
  formReview : ExternalRemissionFormReviewByCanon1361p2
  disclosureReview : RemissionDisclosureReviewByCanon1361p3

def OriginalRecipientModePermittedByCanon1361p1 (c : ProposedPenaltyRemissionByCanon1361)
    (review : RecipientModeReviewByCanon1361p1) (mode : RemissionRecipientModeByCanon1361p1) : Prop :=
  RecipientModePermittedByCanon1361p1 c review mode

def OriginalExternalFormCompliesByCanon1361p2
    (c : OriginalRemissionFormByCanon1361) : Prop :=
  RemissionFormConditionSatisfiedByCanon1361p2 c.base c.formReview

def OriginalDisclosurePermittedByCanon1361p3 (c : OriginalRemissionFormByCanon1361) : Prop :=
  DisclosureWithinExceptionByCanon1361p3 c.base c.disclosureReview

def OriginalConfidentialityCompliedWithByCanon1361p3 (c : OriginalRemissionFormByCanon1361) : Prop :=
  ConfidentialityConditionSatisfiedByCanon1361p3 c.base c.disclosureReview

theorem canon1361p1_1983_absence_and_condition_are_independent_permissions
    (c : ProposedPenaltyRemissionByCanon1361) (review : RecipientModeReviewByCanon1361p1)
    (qualified : QualifiedProposedRemissionByCanon1361 c) :
    (review.recipientAbsentAtProposedGrant c.recipient c.proposedRemission →
      OriginalRecipientModePermittedByCanon1361p1 c review .absentPerson) ∧
    (∀ condition, review.qualifiedConditionForGrant c.proposedRemission condition →
      OriginalRecipientModePermittedByCanon1361p1 c review (.conditionalGrant condition)) :=
  ⟨fun absent => ⟨qualified, absent⟩, fun _ lawful => ⟨qualified, lawful⟩⟩

theorem canon1361p2_1983_external_forum_needs_writing_or_grave_cause
    (c : OriginalRemissionFormByCanon1361)
    (required : WritingRequiredByCanon1361p2 c.base c.formReview)
    (noWriting : c.formReview.writingReview c.base.proposedRemission c.formReview.chosenForm ≠ .inWriting) :
    ¬ OriginalExternalFormCompliesByCanon1361p2 c := by
  intro complied
  rcases complied.2 with internal | external
  · have wrong := required.2.1.symm.trans internal
    contradiction
  · rcases external.2 with writing | exception
    · exact noWriting writing
    · exact required.2.2 exception.2

theorem canon1361p2_1983_external_writing_establishes_form_condition
    (c : OriginalRemissionFormByCanon1361)
    (qualified : QualifiedProposedRemissionByCanon1361 c.base)
    (external : c.formReview.forumReview c.base.proposedRemission = .externalForum)
    (writing : c.formReview.writingReview c.base.proposedRemission c.formReview.chosenForm = .inWriting) :
    OriginalExternalFormCompliesByCanon1361p2 c := ⟨qualified, Or.inr ⟨external, Or.inl writing⟩⟩

theorem canon1361p2_1983_grave_cause_recommending_other_form_is_exception
    (c : OriginalRemissionFormByCanon1361)
    (qualified : QualifiedProposedRemissionByCanon1361 c.base)
    (external : c.formReview.forumReview c.base.proposedRemission = .externalForum)
    (otherForm : c.formReview.writingReview c.base.proposedRemission c.formReview.chosenForm = .otherForm)
    (cause : c.formReview.graveCauseSuggestsDifferentForm c.base.proposedRemission c.formReview.chosenForm) :
    OriginalExternalFormCompliesByCanon1361p2 c := ⟨qualified, Or.inr ⟨external, Or.inr ⟨otherForm, cause⟩⟩⟩

theorem canon1361p3_1983_disclosure_needs_reputation_or_scandal_reason
    (c : OriginalRemissionFormByCanon1361)
    (noReputation : ¬ c.disclosureReview.usefulForOffenderReputation c.base.recipient
      c.disclosureReview.matter c.disclosureReview.disclosedExtent c.disclosureReview.audience)
    (noScandal : ¬ c.disclosureReview.necessaryForScandalRepair c.base.recipient
      c.disclosureReview.matter c.disclosureReview.disclosedExtent c.disclosureReview.audience) :
    ¬ OriginalDisclosurePermittedByCanon1361p3 c :=
  fun permitted => permitted.2.elim noReputation noScandal

theorem canon1361p3_1983_covered_actual_disclosure_without_exception_fails_confidentiality
    (c : OriginalRemissionFormByCanon1361)
    (required : ConfidentialityRequiredByCanon1361p3 c.base c.disclosureReview)
    (disclosed : ActualReviewedDisclosureByCanon1361p3 c.disclosureReview) :
    ¬ OriginalConfidentialityCompliedWithByCanon1361p3 c :=
  fun complied => complied.2.elim (fun noDisclosure => noDisclosure disclosed) required.2

theorem canon1361p3_1983_covered_matter_disclosure_allowed_with_qualified_exception
    (c : OriginalRemissionFormByCanon1361)
    (covered : CoveredConfidentialMatterByCanon1361p3 c.base c.disclosureReview)
    (exception : DisclosureExceptionAvailableByCanon1361p3 c.base c.disclosureReview) :
    OriginalDisclosurePermittedByCanon1361p3 c := ⟨covered, exception⟩

inductive OriginalPrescriptionExceptionByCanon1362p1 where
  | reservedToCongregationForDoctrineOfFaith | listedOffense | particularLawOtherTerm
  deriving DecidableEq, Repr

inductive OriginalFiveYearOffenseByCanon1362p1i2 where
  | canon1394 | canon1395 | canon1397 | canon1398
  deriving DecidableEq, Repr

structure OriginalGeneralPrescriptionCaseByCanon1362p1 where
  base : CriminalActionPrescriptionCaseByCanon1362
  timeReview : PrescriptionCompletionReviewByCanon1362
  startReview : PrescriptionStartDayReviewByCanon1362p2
  exceptionReview : EventId → EventId → OriginalPrescriptionExceptionByCanon1362p1 →
    PrescriptionExceptionReviewStatusByCanon1362
  originalListedOffenseEstablished : PhysicalPersonId → EventId → OriginalFiveYearOffenseByCanon1362p1i2 → Prop
  particularTermReview : ParticularPrescriptionTermReviewByCanon1362p1i3

def OriginalGeneralPrescriptionRouteByCanon1362p1 (c : OriginalGeneralPrescriptionCaseByCanon1362p1) : Prop :=
  c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction ∧
  c.exceptionReview c.base.criminalAction c.base.delict .reservedToCongregationForDoctrineOfFaith = .doesNotApply ∧
  c.exceptionReview c.base.criminalAction c.base.delict .listedOffense = .doesNotApply ∧
  c.exceptionReview c.base.criminalAction c.base.delict .particularLawOtherTerm = .doesNotApply ∧
  (¬ (∃ offense, c.originalListedOffenseEstablished c.base.offender c.base.delict offense)) ∧
  ¬ (∃ term, QualifyingParticularPrescriptionTermByCanon1362p1i3 c.base c.particularTermReview term)

def OriginalPrescriptionStartEstablishedByCanon1362p2 (c : OriginalGeneralPrescriptionCaseByCanon1362p1) : Prop :=
  c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction ∧
  StatutoryPrescriptionStartDayByCanon1362p2 c.base c.startReview ∧
  c.startReview.reviewedStartInstantCorrespondsToDay c.base.offender c.base.delict c.startReview.startDay c.timeReview.start

def OriginalPrescriptionTermElapsedByCanon1362 (c : OriginalGeneralPrescriptionCaseByCanon1362p1)
    (term : PrescriptionTermByCanon1362) : Prop :=
  OriginalPrescriptionStartEstablishedByCanon1362p2 c ∧
  PrescriptionTermElapsedByCanon1362 c.base c.timeReview term

def OriginalGeneralCriminalActionExtinguishedByCanon1362p1 (c : OriginalGeneralPrescriptionCaseByCanon1362p1) : Prop :=
  OriginalGeneralPrescriptionRouteByCanon1362p1 c ∧
  OriginalPrescriptionTermElapsedByCanon1362 c generalThreeYearTermByCanon1362

inductive OriginalPrescriptionClassByCanon1362 where
  | generalThreeYear | reservedToCongregationForDoctrineOfFaith
  | listedFiveYear | particularLaw (term : PrescriptionTermByCanon1362)
  deriving DecidableEq, Repr

def OriginalPrescriptionTermByCanon1362p1 :
    OriginalPrescriptionClassByCanon1362 → Option PrescriptionTermByCanon1362
  | .generalThreeYear => some ⟨.year,3⟩
  | .reservedToCongregationForDoctrineOfFaith => none
  | .listedFiveYear => some ⟨.year,5⟩
  | .particularLaw term => some term

theorem canon1362p1_1983_general_action_has_three_year_term
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1)
    (route : OriginalGeneralPrescriptionRouteByCanon1362p1 c)
    (elapsed : OriginalPrescriptionTermElapsedByCanon1362 c generalThreeYearTermByCanon1362) :
    OriginalGeneralCriminalActionExtinguishedByCanon1362p1 c := ⟨route, elapsed⟩

theorem canon1362p1_1983_any_applicable_exception_excludes_general_route
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1) (exception : OriginalPrescriptionExceptionByCanon1362p1)
    (applies : c.exceptionReview c.base.criminalAction c.base.delict exception = .applies) :
    ¬ OriginalGeneralPrescriptionRouteByCanon1362p1 c := by
  intro route
  cases exception with
  | reservedToCongregationForDoctrineOfFaith =>
    have wrong := applies.symm.trans route.2.1
    contradiction
  | listedOffense =>
    have wrong := applies.symm.trans route.2.2.1
    contradiction
  | particularLawOtherTerm =>
    have wrong := applies.symm.trans route.2.2.2.1
    contradiction

def OriginalReservedActionByCanon1362p1i1 (c : OriginalGeneralPrescriptionCaseByCanon1362p1) : Prop :=
  c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction ∧
  c.exceptionReview c.base.criminalAction c.base.delict .reservedToCongregationForDoctrineOfFaith = .applies

theorem canon1362p1i1_1983_reserved_offense_not_assigned_general_term
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1)
    (reserved : OriginalReservedActionByCanon1362p1i1 c) :
    ¬ OriginalGeneralPrescriptionRouteByCanon1362p1 c :=
  canon1362p1_1983_any_applicable_exception_excludes_general_route c
    .reservedToCongregationForDoctrineOfFaith reserved.2

def OriginalListedFiveYearRouteByCanon1362p1i2 (c : OriginalGeneralPrescriptionCaseByCanon1362p1) : Prop :=
  c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction ∧
  (∃ offense, c.originalListedOffenseEstablished c.base.offender c.base.delict offense)

def OriginalListedFiveYearCriminalActionExtinguishedByCanon1362p1i2 (c : OriginalGeneralPrescriptionCaseByCanon1362p1) : Prop :=
  OriginalListedFiveYearRouteByCanon1362p1i2 c ∧
  c.exceptionReview c.base.criminalAction c.base.delict .reservedToCongregationForDoctrineOfFaith = .doesNotApply ∧
  OriginalPrescriptionTermElapsedByCanon1362 c ⟨.year, 5⟩

theorem canon1362p1i2_1983_four_listed_canons_have_five_year_term
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1)
    (actual : c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction)
    (offense : OriginalFiveYearOffenseByCanon1362p1i2)
    (classified : c.originalListedOffenseEstablished c.base.offender c.base.delict offense) :
    OriginalListedFiveYearRouteByCanon1362p1i2 c :=
  ⟨actual, ⟨offense, classified⟩⟩

theorem canon1362p1i2_1983_actual_listed_offense_excludes_general_even_if_label_inconsistent
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1)
    (listed : OriginalListedFiveYearRouteByCanon1362p1i2 c) :
    ¬ OriginalGeneralPrescriptionRouteByCanon1362p1 c :=
  fun general => general.2.2.2.2.1 listed.2

theorem canon1362p1i2_1983_nonreserved_listed_action_extinguished_after_five_year_term
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1)
    (listed : OriginalListedFiveYearRouteByCanon1362p1i2 c)
    (notReserved : c.exceptionReview c.base.criminalAction c.base.delict .reservedToCongregationForDoctrineOfFaith = .doesNotApply)
    (elapsed : OriginalPrescriptionTermElapsedByCanon1362 c ⟨.year, 5⟩) :
    OriginalListedFiveYearCriminalActionExtinguishedByCanon1362p1i2 c := ⟨listed, notReserved, elapsed⟩

def OriginalParticularTermRouteByCanon1362p1i3 (c : OriginalGeneralPrescriptionCaseByCanon1362p1)
    (term : PrescriptionTermByCanon1362) : Prop :=
  c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction ∧
  QualifyingParticularPrescriptionTermByCanon1362p1i3 c.base c.particularTermReview term ∧
  (∀ other, QualifyingParticularPrescriptionTermByCanon1362p1i3 c.base c.particularTermReview other → other = term)

def OriginalParticularTermCriminalActionExtinguishedByCanon1362p1i3
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1) (term : PrescriptionTermByCanon1362) : Prop :=
  OriginalParticularTermRouteByCanon1362p1i3 c term ∧
  c.exceptionReview c.base.criminalAction c.base.delict .reservedToCongregationForDoctrineOfFaith = .doesNotApply ∧
  OriginalPrescriptionTermElapsedByCanon1362 c term

theorem canon1362p1i3_1983_particular_law_supplies_its_own_term
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1) (term : PrescriptionTermByCanon1362)
    (actual : c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction)
    (termEstablished : QualifyingParticularPrescriptionTermByCanon1362p1i3 c.base c.particularTermReview term)
    (agrees : ∀ other, QualifyingParticularPrescriptionTermByCanon1362p1i3 c.base c.particularTermReview other → other = term) :
    OriginalParticularTermRouteByCanon1362p1i3 c term := ⟨actual, termEstablished, agrees⟩

theorem canon1362p1i3_1983_actual_particular_term_excludes_general_even_if_label_inconsistent
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1) (term : PrescriptionTermByCanon1362)
    (otherTerm : QualifyingParticularPrescriptionTermByCanon1362p1i3 c.base c.particularTermReview term) :
    ¬ OriginalGeneralPrescriptionRouteByCanon1362p1 c :=
  fun general => general.2.2.2.2.2 ⟨term, otherTerm⟩

theorem canon1362p1i3_1983_nonreserved_action_extinguished_after_particular_term
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1) (term : PrescriptionTermByCanon1362)
    (route : OriginalParticularTermRouteByCanon1362p1i3 c term)
    (notReserved : c.exceptionReview c.base.criminalAction c.base.delict .reservedToCongregationForDoctrineOfFaith = .doesNotApply)
    (elapsed : OriginalPrescriptionTermElapsedByCanon1362 c term) :
    OriginalParticularTermCriminalActionExtinguishedByCanon1362p1i3 c term := ⟨route, notReserved, elapsed⟩

theorem canon1362p2_1983_permanent_or_habitual_clock_begins_at_cessation
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1)
    (action : c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction)
    (pattern : c.startReview.pattern c.base.offender c.base.delict = .permanent ∨
      c.startReview.pattern c.base.offender c.base.delict = .habitual)
    (cessation : c.startReview.actualCessationDay c.base.offender c.base.delict c.startReview.startDay)
    (correspondence : c.startReview.reviewedStartInstantCorrespondsToDay c.base.offender c.base.delict
      c.startReview.startDay c.timeReview.start) :
    OriginalPrescriptionStartEstablishedByCanon1362p2 c :=
  ⟨action, Or.inr ⟨pattern, cessation⟩, correspondence⟩

theorem canon1362p2_1983_noncontinuing_offense_clock_begins_at_commission_day
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1)
    (action : c.base.actualCriminalActionForDelict c.base.offender c.base.delict c.base.criminalAction)
    (pattern : c.startReview.pattern c.base.offender c.base.delict = .completedNoncontinuing)
    (commission : c.startReview.actualCommissionDay c.base.offender c.base.delict c.startReview.startDay)
    (correspondence : c.startReview.reviewedStartInstantCorrespondsToDay c.base.offender c.base.delict
      c.startReview.startDay c.timeReview.start) :
    OriginalPrescriptionStartEstablishedByCanon1362p2 c :=
  ⟨action, Or.inl ⟨pattern, commission⟩, correspondence⟩

theorem canon1362p2_1983_continuing_offense_without_cessation_has_no_established_start
    (c : OriginalGeneralPrescriptionCaseByCanon1362p1)
    (pattern : c.startReview.pattern c.base.offender c.base.delict = .permanent ∨
      c.startReview.pattern c.base.offender c.base.delict = .habitual)
    (noCessation : ¬ c.startReview.actualCessationDay c.base.offender c.base.delict c.startReview.startDay) :
    ¬ OriginalPrescriptionStartEstablishedByCanon1362p2 c := by
  intro starts
  rcases starts.2.1 with completed | continuing
  · rcases pattern with permanent | habitual
    · have wrong := permanent.symm.trans completed.1
      contradiction
    · have wrong := habitual.symm.trans completed.1
      contradiction
  · exact noCessation continuing.2

structure OriginalExecutionLimitByCanon1363 where
  base : ExecutionPrescriptionCaseByCanon1363
  timeReview : ExecutionPrescriptionTimeReviewByCanon1363
  judicialReview : JudicialExecutionReviewByCanon1363p1
  extrajudicialReview : ExtrajudicialExecutionReviewByCanon1363p2

inductive OriginalExecutionActionExtinguishedByCanon1363
    (c : OriginalExecutionLimitByCanon1363) : Prop where
  | afterFinalSentence : JudicialExecutionScopeByCanon1363p1 c.base c.timeReview c.judicialReview →
      NoTimelyJudicialExecutionNotificationByCanon1363p1 c.base c.timeReview c.judicialReview →
      ExecutionPeriodElapsedByCanon1363 c.base c.timeReview .original1983 →
      OriginalExecutionActionExtinguishedByCanon1363 c
  | afterExtraJudicialDecree : ExtrajudicialExecutionScopeByCanon1363p2 c.base c.timeReview c.extrajudicialReview →
      NoTimelyExtrajudicialExecutionNotificationByCanon1363p2 c.base c.timeReview c.extrajudicialReview →
      ExecutionPeriodElapsedByCanon1363 c.base c.timeReview .original1983 →
      OriginalExecutionActionExtinguishedByCanon1363 c

theorem canon1363p1_1983_unnotified_execution_after_original_term_extinguishes_action
    (c : OriginalExecutionLimitByCanon1363)
    (final : JudicialExecutionScopeByCanon1363p1 c.base c.timeReview c.judicialReview)
    (notNotified : NoTimelyJudicialExecutionNotificationByCanon1363p1 c.base c.timeReview c.judicialReview)
    (elapsed : ExecutionPeriodElapsedByCanon1363 c.base c.timeReview .original1983) :
    OriginalExecutionActionExtinguishedByCanon1363 c :=
  .afterFinalSentence final notNotified elapsed

theorem canon1363p1_1983_timely_same_sentence_execution_notice_excludes_judicial_expiry
    (c : OriginalExecutionLimitByCanon1363)
    (notified : TimelyJudicialExecutionNotificationByCanon1363p1 c.base c.timeReview c.judicialReview) :
    ¬ NoTimelyJudicialExecutionNotificationByCanon1363p1 c.base c.timeReview c.judicialReview :=
  fun noNotice => noNotice.2 notified

theorem canon1363p2_1983_extra_judicial_decree_uses_same_execution_term
    (c : OriginalExecutionLimitByCanon1363)
    (decree : ExtrajudicialExecutionScopeByCanon1363p2 c.base c.timeReview c.extrajudicialReview)
    (notNotified : NoTimelyExtrajudicialExecutionNotificationByCanon1363p2 c.base c.timeReview c.extrajudicialReview)
    (elapsed : ExecutionPeriodElapsedByCanon1363 c.base c.timeReview .original1983) :
    OriginalExecutionActionExtinguishedByCanon1363 c :=
  .afterExtraJudicialDecree decree notNotified elapsed

structure RevisedSupplementalFaithPenaltyByCanon1364p1 where
  offense : FaithOffenseCaseByCanon1364
  proposedPenalty : EventId
  descriptor : ExpiatoryPenaltyDescriptorByCanon1336
  reviewedSupplementalPenaltyForOffender : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop

def RevisedSupplementalPenaltyPermittedByCanon1364p1 (c : RevisedSupplementalFaithPenaltyByCanon1364p1) : Prop :=
  EstablishedFaithOffenseByCanon1364p1 c.offense ∧
  Canon1336ParagraphOfPenaltyKind c.descriptor.kind ≠ .clericalDismissal ∧
  c.reviewedSupplementalPenaltyForOffender c.offense.offender c.offense.delict c.proposedPenalty c.descriptor

theorem canon1364p1_2021_supplemental_penalty_within_referenced_paragraphs_is_available
    (c : RevisedSupplementalFaithPenaltyByCanon1364p1)
    (offense : EstablishedFaithOffenseByCanon1364p1 c.offense)
    (included : Canon1336ParagraphOfPenaltyKind c.descriptor.kind ≠ .clericalDismissal)
    (reviewed : c.reviewedSupplementalPenaltyForOffender c.offense.offender c.offense.delict c.proposedPenalty c.descriptor) :
    RevisedSupplementalPenaltyPermittedByCanon1364p1 c := ⟨offense, included, reviewed⟩

structure OriginalFaithOffenseByCanon1364 where
  base : FaithOffenseCaseByCanon1364
  additionalReview : AdditionalFaithPenaltyReviewByCanon1364p2
  offenderIsCleric : PhysicalPersonId → Prop
  supplementalPenalty : EventId
  supplementalKind : OriginalListedExpiatoryKindByCanon1336
  reviewedSupplementalPenaltyForOffender : PhysicalPersonId → EventId → EventId → OriginalListedExpiatoryKindByCanon1336 → Prop

def OriginalAutomaticExcommunicationByCanon1364p1 (c : OriginalFaithOffenseByCanon1364) : Prop :=
  AutomaticExcommunicationScopeByCanon1364p1 c.base .original1983

def OriginalSupplementalPenaltyPermittedByCanon1364p1 (c : OriginalFaithOffenseByCanon1364) : Prop :=
  EstablishedFaithOffenseByCanon1364p1 c.base ∧
  c.offenderIsCleric c.base.offender ∧
  (c.supplementalKind = .residenceProhibitionOrPrescription ∨
    c.supplementalKind = .deprivationOfOfficePowerRightOrHonor ∨
    c.supplementalKind = .prohibitionOfExercise) ∧
  c.reviewedSupplementalPenaltyForOffender c.base.offender c.base.delict c.supplementalPenalty c.supplementalKind

def OriginalAdditionalPenaltyPermittedByCanon1364p2
    (c : OriginalFaithOffenseByCanon1364) : Prop :=
  AdditionalFaithPenaltyScopeByCanon1364p2 c.base c.additionalReview .original1983

theorem canon1364p1_1983_established_faith_offense_and_automatic_conditions_incurs_excommunication
    (c : OriginalFaithOffenseByCanon1364)
    (offense : EstablishedFaithOffenseByCanon1364p1 c.base)
    (reviewed : c.base.reviewedGeneralAutomaticPenaltyConditions .original1983 c.base.offender c.base.delict) :
    OriginalAutomaticExcommunicationByCanon1364p1 c := ⟨offense, reviewed⟩

theorem canon1364p1_1983_original_three_supplemental_penalty_families_are_clerical
    (c : OriginalFaithOffenseByCanon1364)
    (permitted : OriginalSupplementalPenaltyPermittedByCanon1364p1 c) :
    c.offenderIsCleric c.base.offender ∧
      (c.supplementalKind = .residenceProhibitionOrPrescription ∨
        c.supplementalKind = .deprivationOfOfficePowerRightOrHonor ∨
        c.supplementalKind = .prohibitionOfExercise) := ⟨permitted.2.1, permitted.2.2.1⟩

theorem canon1364p2_1983_no_contumacy_or_grave_scandal_blocks_addition
    (c : OriginalFaithOffenseByCanon1364)
    (noContumacy : ¬ c.additionalReview.prolongedContumacyRequiresAddition c.base.offender c.base.delict c.additionalReview.proposedPenalty)
    (noScandal : ¬ c.additionalReview.gravityOfScandalRequiresAddition c.base.offender c.base.delict c.additionalReview.proposedPenalty) :
    ¬ OriginalAdditionalPenaltyPermittedByCanon1364p2 c :=
  fun additional => additional.2.1.elim noContumacy noScandal

theorem canon1364p2_1983_qualified_defiant_or_scandalous_faith_offense_permits_addition
    (c : OriginalFaithOffenseByCanon1364)
    (offense : EstablishedFaithOffenseByCanon1364p1 c.base)
    (requires : c.additionalReview.prolongedContumacyRequiresAddition c.base.offender c.base.delict c.additionalReview.proposedPenalty ∨
      c.additionalReview.gravityOfScandalRequiresAddition c.base.offender c.base.delict c.additionalReview.proposedPenalty)
    (target : c.additionalReview.kind = .otherPenalty ∨ c.additionalReview.offenderIsCleric c.base.offender)
    (candidate : c.additionalReview.reviewedActualCandidateAvailable .original1983 c.base.offender c.base.delict
      c.additionalReview.proposedPenalty c.additionalReview.kind) :
    OriginalAdditionalPenaltyPermittedByCanon1364p2 c := ⟨offense, requires, target, candidate⟩

structure OriginalForbiddenSacredCommunicationByCanon1365 where
  offender : PhysicalPersonId
  delict : EventId
  actualForbiddenSacredCommunication : PhysicalPersonId → EventId → Prop
  reviewedOriginalGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualJustPenaltyImposedForOffense : PhysicalPersonId → EventId → EventId → Prop

def OriginalJustPenaltyDutyByCanon1365 (c : OriginalForbiddenSacredCommunicationByCanon1365) : Prop :=
  c.actualForbiddenSacredCommunication c.offender c.delict ∧
  c.reviewedOriginalGeneralPenaltyConditions c.offender c.delict

def OriginalJustPenaltyDutyFulfilledByCanon1365 (c : OriginalForbiddenSacredCommunicationByCanon1365) : Prop :=
  OriginalJustPenaltyDutyByCanon1365 c ∧ ∃ penalty, c.actualJustPenaltyImposedForOffense c.offender c.delict penalty

theorem canon1365_1983_forbidden_sacred_communication_creates_just_penalty_duty
    (c : OriginalForbiddenSacredCommunicationByCanon1365)
    (offense : c.actualForbiddenSacredCommunication c.offender c.delict)
    (reviewed : c.reviewedOriginalGeneralPenaltyConditions c.offender c.delict) :
    OriginalJustPenaltyDutyByCanon1365 c := ⟨offense, reviewed⟩

abbrev OriginalChildUpbringingOffenseByCanon1366 := ChildHandoverOffenseCase

def OriginalCensureOrJustPenaltyDutyByCanon1366 (c : OriginalChildUpbringingOffenseByCanon1366) : Prop :=
  ChildHandoverPenaltyDuty c .original1366

theorem canon1366_1983_parental_handover_creates_censure_or_just_penalty_duty
    (c : OriginalChildUpbringingOffenseByCanon1366)
    (parent : c.actualParent c.offender c.child ∨ c.actuallyTakesParentPlace c.offender c.child)
    (handover : c.actualHandoverForNonCatholicReligiousPurpose c.offender c.child c.handover c.purpose)
    (reviewed : c.reviewedGeneralPenaltyConditions .original1366 c.offender c.handover) :
    OriginalCensureOrJustPenaltyDutyByCanon1366 c := ⟨parent, handover, reviewed⟩

def RevisedDoctrinePenaltyDutyByCanon1365 (c : TeachingOffenseAssessmentByCanon1365) : Prop :=
  CensureRequiredByCanon1365 c ∧ OfficeDeprivationRequiredByCanon1365 c

theorem canon1365_2021_unretracted_admonished_doctrine_creates_penalty_duty
    (c : TeachingOffenseAssessmentByCanon1365)
    (offense : CensureRequiredByCanon1365 c) :
    RevisedDoctrinePenaltyDutyByCanon1365 c := ⟨offense, offense⟩

structure RevisedSupplementalDoctrinePenaltyByCanon1365 where
  offense : TeachingOffenseAssessmentByCanon1365
  proposedPenalty : EventId
  descriptor : ExpiatoryPenaltyDescriptorByCanon1336
  reviewedSupplementalPenaltyForOffender : PhysicalPersonId → EventId → EventId → ExpiatoryPenaltyDescriptorByCanon1336 → Prop

def RevisedSupplementalPenaltyPermittedByCanon1365 (c : RevisedSupplementalDoctrinePenaltyByCanon1365) : Prop :=
  RevisedDoctrinePenaltyDutyByCanon1365 c.offense ∧
  Canon1336ParagraphOfPenaltyKind c.descriptor.kind ≠ .clericalDismissal ∧
  c.reviewedSupplementalPenaltyForOffender c.offense.offender c.offense.delict c.proposedPenalty c.descriptor

def RevisedAppealCensureDutyByCanon1366 (c : AppealAgainstPontificalActByCanon1366) : Prop :=
  CensureTriggerByCanon1366 c

def RevisedAppealCensureDutyFulfilledByCanon1366 (c : AppealAgainstPontificalActByCanon1366) : Prop :=
  RevisedAppealCensureDutyByCanon1366 c ∧ ∃ penalty, c.actualCensureImposed c.offender c.appeal penalty

theorem canon1366_2021_appeal_against_pontifical_act_creates_censure_duty
    (c : AppealAgainstPontificalActByCanon1366)
    (appeal : CensureTriggerByCanon1366 c) :
    RevisedAppealCensureDutyByCanon1366 c := appeal

/-! Original 1983 offense clauses use their original numbering. Conduct
classification and imputability are reviewed inputs. The outcomes below
state conditional penal routes; they do not establish that conduct occurred. -/
structure ConsecratedSpeciesIdByCanon1367 where
  key : String
  deriving Repr, DecidableEq

inductive SupplementalSpeciesPenaltyKindByCanon1367 where
  | otherPenalty | clericalDismissal
  deriving Repr, DecidableEq

structure OriginalConsecratedSpeciesCaseByCanon1367 where
  offender : PhysicalPersonId
  conduct : EventId
  species : ConsecratedSpeciesIdByCanon1367
  actualConsecratedSpecies : ConsecratedSpeciesIdByCanon1367 → Prop
  actualAbicereUnderSourceReview : PhysicalPersonId → EventId → ConsecratedSpeciesIdByCanon1367 → Prop
  authenticInterpretation1999Applicable : PhysicalPersonId → EventId → Prop
  actualVoluntaryAndGraveContemptForSpecies : PhysicalPersonId → EventId → ConsecratedSpeciesIdByCanon1367 → Prop
  actualRemoval : PhysicalPersonId → EventId → ConsecratedSpeciesIdByCanon1367 → Prop
  actualRetention : PhysicalPersonId → EventId → ConsecratedSpeciesIdByCanon1367 → Prop
  actualSacrilegiousPurpose : PhysicalPersonId → EventId → ConsecratedSpeciesIdByCanon1367 → Prop
  reviewedOriginalGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  reviewedOriginalAutomaticPenaltyConditions : PhysicalPersonId → EventId → Prop
  offenderIsCleric : PhysicalPersonId → Prop
  proposedAdditionalPenalty : EventId
  additionalPenaltyKind : SupplementalSpeciesPenaltyKindByCanon1367
  reviewedAdditionalPenaltyForOffender : PhysicalPersonId → EventId → EventId → SupplementalSpeciesPenaltyKindByCanon1367 → Prop

/-- AAS 91 (1999) p.918: the authentic interpretation includes any action
voluntarily and gravely despising the Sacred Species in abicere. Its
applicability for the identified historical case is separately supplied. -/
def OriginalAbicereScopeByCanon1367 (c : OriginalConsecratedSpeciesCaseByCanon1367) : Prop :=
  c.actualAbicereUnderSourceReview c.offender c.conduct c.species ∨
  (c.authenticInterpretation1999Applicable c.offender c.conduct ∧
    c.actualVoluntaryAndGraveContemptForSpecies c.offender c.conduct c.species)

def OriginalConsecratedSpeciesOffenseByCanon1367 (c : OriginalConsecratedSpeciesCaseByCanon1367) : Prop :=
  c.actualConsecratedSpecies c.species ∧
  (OriginalAbicereScopeByCanon1367 c ∨
    ((c.actualRemoval c.offender c.conduct c.species ∨ c.actualRetention c.offender c.conduct c.species) ∧
      c.actualSacrilegiousPurpose c.offender c.conduct c.species)) ∧
  c.reviewedOriginalGeneralPenaltyConditions c.offender c.conduct

def OriginalReservedExcommunicationByCanon1367 (c : OriginalConsecratedSpeciesCaseByCanon1367) : Prop :=
  OriginalConsecratedSpeciesOffenseByCanon1367 c ∧ c.reviewedOriginalAutomaticPenaltyConditions c.offender c.conduct

theorem canon1367_1983_three_species_acts_trigger_reserved_automatic_excommunication
    (c : OriginalConsecratedSpeciesCaseByCanon1367)
    (established : OriginalConsecratedSpeciesOffenseByCanon1367 c)
    (automatic : c.reviewedOriginalAutomaticPenaltyConditions c.offender c.conduct) :
    OriginalReservedExcommunicationByCanon1367 c := ⟨established, automatic⟩

def OriginalClericAdditionalPenaltyPermittedByCanon1367 (c : OriginalConsecratedSpeciesCaseByCanon1367) : Prop :=
  OriginalConsecratedSpeciesOffenseByCanon1367 c ∧ c.offenderIsCleric c.offender ∧
  c.reviewedAdditionalPenaltyForOffender c.offender c.conduct c.proposedAdditionalPenalty c.additionalPenaltyKind

theorem canon1367_1983_cleric_may_receive_additional_penalty_including_dismissal
    (c : OriginalConsecratedSpeciesCaseByCanon1367)
    (offense : OriginalConsecratedSpeciesOffenseByCanon1367 c)
    (cleric : c.offenderIsCleric c.offender)
    (candidate : c.reviewedAdditionalPenaltyForOffender c.offender c.conduct c.proposedAdditionalPenalty c.additionalPenaltyKind) :
    OriginalClericAdditionalPenaltyPermittedByCanon1367 c := ⟨offense, cleric, candidate⟩

inductive OriginalPerjuryStatementKindByCanon1368 where
  | assertion | promise
  deriving DecidableEq, Repr

structure OriginalPerjuryCaseByCanon1368 where
  offender : PhysicalPersonId
  statement : ActId
  delict : EventId
  authority : SubjectId
  kind : OriginalPerjuryStatementKindByCanon1368
  actualEcclesiasticalAuthority : SubjectId → Prop
  actualStatementBeforeAuthority : PhysicalPersonId → ActId → SubjectId → OriginalPerjuryStatementKindByCanon1368 → Prop
  actualPerjuryThroughStatement : PhysicalPersonId → EventId → ActId → Prop
  reviewedOriginalGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualJustPenaltyImposedForOffense : PhysicalPersonId → EventId → EventId → Prop

def OriginalJustPenaltyDutyByCanon1368 (c : OriginalPerjuryCaseByCanon1368) : Prop :=
  c.actualEcclesiasticalAuthority c.authority ∧
  c.actualStatementBeforeAuthority c.offender c.statement c.authority c.kind ∧
  c.actualPerjuryThroughStatement c.offender c.delict c.statement ∧
  c.reviewedOriginalGeneralPenaltyConditions c.offender c.delict

def OriginalJustPenaltyDutyFulfilledByCanon1368 (c : OriginalPerjuryCaseByCanon1368) : Prop :=
  OriginalJustPenaltyDutyByCanon1368 c ∧ ∃ penalty, c.actualJustPenaltyImposedForOffense c.offender c.delict penalty

theorem canon1368_1983_perjury_before_ecclesiastical_authority_requires_just_penalty
    (c : OriginalPerjuryCaseByCanon1368)
    (authority : c.actualEcclesiasticalAuthority c.authority)
    (forum : c.actualStatementBeforeAuthority c.offender c.statement c.authority c.kind)
    (perjury : c.actualPerjuryThroughStatement c.offender c.delict c.statement)
    (reviewed : c.reviewedOriginalGeneralPenaltyConditions c.offender c.delict) :
    OriginalJustPenaltyDutyByCanon1368 c := ⟨authority, forum, perjury, reviewed⟩

abbrev OriginalPublicOffenseByCanon1369 := PublicReligiousOffenseCase

def OriginalJustPenaltyDutyByCanon1369 (c : OriginalPublicOffenseByCanon1369) : Prop :=
  PublicReligiousOffensePenaltyDuty c .original1369

theorem canon1369_1983_four_public_offense_forms_require_just_penalty
    (c : OriginalPublicOffenseByCanon1369)
    (medium : c.actualExpressionInListedMedium c.offender c.expression c.medium)
    (established : c.actualListedOffenseThroughExpression c.offender c.delict c.expression c.form)
    (reviewed : c.reviewedGeneralPenaltyConditions .original1369 c.offender c.delict) :
    OriginalJustPenaltyDutyByCanon1369 c := ⟨medium, established, reviewed⟩

structure OriginalViolenceCaseByCanon1370 where
  base : ScopedViolenceCaseByCanon1370
  additional : AdditionalPontiffViolencePenaltyByCanon1370p1
  contemptReview : ContemptViolenceReviewByCanon1370p3

inductive OriginalPenaltyKindByCanon1370 where
  | pontiffExcommunication | bishopInterdict | bishopClericSuspension | otherJustPenalty
  deriving DecidableEq

inductive OriginalPenaltyByCanon1370
    (c : OriginalViolenceCaseByCanon1370) : OriginalPenaltyKindByCanon1370 → Prop where
  | pontiffReservedExcommunication : PontiffViolenceReservedExcommunicationByCanon1370p1 c.base .original1983 →
      OriginalPenaltyByCanon1370 c .pontiffExcommunication
  | bishopAutomaticInterdict : EpiscopalCharacterViolenceInterdictByCanon1370p2 c.base .original1983 →
      OriginalPenaltyByCanon1370 c .bishopInterdict
  | bishopClericAutomaticSuspension : EpiscopalCharacterViolenceSuspensionByCanon1370p2 c.base .original1983 →
      OriginalPenaltyByCanon1370 c .bishopClericSuspension
  | otherJustPenalty : ContemptViolenceJustPenaltyByCanon1370p3 c.base c.contemptReview .original1983 →
      OriginalPenaltyByCanon1370 c .otherJustPenalty

theorem canon1370p1_1983_pontiff_violence_triggers_reserved_excommunication
    (c : OriginalViolenceCaseByCanon1370)
    (offense : PontiffViolenceOffenseByCanon1370p1 c.base .original1983)
    (automatic : c.base.reviewedAutomaticPenaltyConditions .original1983 .reservedLataeExcommunication
      c.base.offender c.base.delict c.base.victim) :
    OriginalPenaltyByCanon1370 c .pontiffExcommunication :=
  .pontiffReservedExcommunication ⟨offense, automatic⟩

def OriginalAdditionalPenaltyPermittedByCanon1370p1 (c : OriginalViolenceCaseByCanon1370) : Prop :=
  PontiffViolenceAdditionalPenaltyPermittedByCanon1370p1 c.base c.additional .original1983

theorem canon1370p1_1983_cleric_additional_penalty_depends_on_pontiff_offense
    (c : OriginalViolenceCaseByCanon1370)
    (offense : PontiffViolenceOffenseByCanon1370p1 c.base .original1983)
    (cleric : c.base.actualOffenderIsCleric c.base.offender)
    (suitable : c.additional.reviewedSuitableAccordingToDelictGravity .original1983 c.base.offender c.base.delict c.base.victim
      c.additional.proposedPenalty c.additional.kind) :
    OriginalAdditionalPenaltyPermittedByCanon1370p1 c := ⟨offense, cleric, suitable⟩

theorem canon1370p2_1983_episcopal_character_violence_with_automatic_conditions_triggers_interdict
    (c : OriginalViolenceCaseByCanon1370)
    (offense : EpiscopalCharacterViolenceOffenseByCanon1370p2 c.base .original1983)
    (automatic : c.base.reviewedAutomaticPenaltyConditions .original1983 .lataeInterdict c.base.offender c.base.delict c.base.victim) :
    OriginalPenaltyByCanon1370 c .bishopInterdict :=
  .bishopAutomaticInterdict ⟨offense, automatic⟩

theorem canon1370p2_1983_bishop_violence_triggers_interdict_and_cleric_suspension
    (c : OriginalViolenceCaseByCanon1370)
    (offense : EpiscopalCharacterViolenceOffenseByCanon1370p2 c.base .original1983)
    (cleric : c.base.actualOffenderIsCleric c.base.offender)
    (interdict : c.base.reviewedAutomaticPenaltyConditions .original1983 .lataeInterdict c.base.offender c.base.delict c.base.victim)
    (suspension : c.base.reviewedAutomaticPenaltyConditions .original1983 .lataeSuspension c.base.offender c.base.delict c.base.victim) :
    OriginalPenaltyByCanon1370 c .bishopInterdict ∧
      OriginalPenaltyByCanon1370 c .bishopClericSuspension :=
  ⟨.bishopAutomaticInterdict ⟨offense, interdict⟩, .bishopClericAutomaticSuspension ⟨offense, cleric, suspension⟩⟩

theorem canon1370p3_1983_cleric_or_religious_violence_needs_contempt_ground
    (c : OriginalViolenceCaseByCanon1370)
    (victim : c.contemptReview.actualVictimIsCleric c.base.victim ∨ c.contemptReview.actualVictimIsReligious c.base.victim)
    (violence : c.base.actualPhysicalForceAgainstVictim c.base.offender c.base.delict c.base.victim)
    (contempt : ∃ target, c.contemptReview.actualViolenceOutOfContempt c.base.offender c.base.delict c.base.victim target)
    (reviewed : c.base.reviewedGeneralPenaltyConditions .original1983 c.base.offender c.base.delict c.base.victim) :
    OriginalPenaltyByCanon1370 c .otherJustPenalty :=
  .otherJustPenalty ⟨victim.elim Or.inl (fun religious => Or.inr (Or.inl religious)), violence, contempt, reviewed⟩

inductive OriginalDisobedienceOffenseByCanon1371 where
  | unretractedCondemnedDoctrine | persistentDisobedienceAfterWarning
  deriving DecidableEq

structure OriginalDisobedienceCaseByCanon1371 where
  offender : PhysicalPersonId
  delict : EventId
  reviewedOriginalGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualJustPenaltyImposedForOffense : PhysicalPersonId → EventId → EventId → Prop
  kind : OriginalDisobedienceOffenseByCanon1371
  doctrineReview : TeachingOffenseAssessmentByCanon1365
  disobedienceReview : WarnedDisobedienceCaseByCanon1371

def OriginalDoctrineOffenseByCanon1371i1 (c : OriginalDisobedienceCaseByCanon1371) : Prop :=
  c.doctrineReview.offender = c.offender ∧ c.doctrineReview.delict = c.delict ∧
  c.doctrineReview.category ≠ .doctrineOfCanon750p2 ∧
  c.doctrineReview.outsideNamedFaithOffenseByCanon1364p1 c.offender c.delict ∧
  DoctrineConductByCanon1365 c.doctrineReview ∧ UnretractedAfterAdmonitionByCanon1365 c.doctrineReview

def OriginalWarnedDisobedienceByCanon1371i2 (c : OriginalDisobedienceCaseByCanon1371) : Prop :=
  c.disobedienceReview.offender = c.offender ∧ c.disobedienceReview.delict = c.delict ∧
  HistoricalOtherWarnedDisobedienceByCanon1371i2 c.disobedienceReview .original1983

inductive OriginalJustPenaltyDutyByCanon1371
    (c : OriginalDisobedienceCaseByCanon1371) : Prop where
  | doctrine : c.kind = .unretractedCondemnedDoctrine →
      OriginalDoctrineOffenseByCanon1371i1 c →
      c.reviewedOriginalGeneralPenaltyConditions c.offender c.delict →
      OriginalJustPenaltyDutyByCanon1371 c
  | disobedience : c.kind = .persistentDisobedienceAfterWarning →
      OriginalWarnedDisobedienceByCanon1371i2 c → c.reviewedOriginalGeneralPenaltyConditions c.offender c.delict →
      OriginalJustPenaltyDutyByCanon1371 c

def OriginalJustPenaltyDutyFulfilledByCanon1371 (c : OriginalDisobedienceCaseByCanon1371) : Prop :=
  OriginalJustPenaltyDutyByCanon1371 c ∧ ∃ penalty, c.actualJustPenaltyImposedForOffense c.offender c.delict penalty

theorem canon1371main_1983_each_named_case_has_just_penalty_route
    (c : OriginalDisobedienceCaseByCanon1371)
    (route : (c.kind = .unretractedCondemnedDoctrine ∧ OriginalDoctrineOffenseByCanon1371i1 c) ∨
      (c.kind = .persistentDisobedienceAfterWarning ∧ OriginalWarnedDisobedienceByCanon1371i2 c))
    (reviewed : c.reviewedOriginalGeneralPenaltyConditions c.offender c.delict) :
    OriginalJustPenaltyDutyByCanon1371 c := by
  rcases route with ⟨kind, doctrine⟩ | ⟨kind, disobedience⟩
  · exact .doctrine kind doctrine reviewed
  · exact .disobedience kind disobedience reviewed

theorem canon1371i1_1983_unretracted_admonished_doctrine_requires_just_penalty
    (c : OriginalDisobedienceCaseByCanon1371)
    (kind : c.kind = .unretractedCondemnedDoctrine)
    (doctrine : OriginalDoctrineOffenseByCanon1371i1 c)
    (reviewed : c.reviewedOriginalGeneralPenaltyConditions c.offender c.delict) :
    OriginalJustPenaltyDutyByCanon1371 c :=
  .doctrine kind doctrine reviewed

theorem canon1371i2_1983_persistent_disobedience_requires_just_penalty
    (c : OriginalDisobedienceCaseByCanon1371)
    (kind : c.kind = .persistentDisobedienceAfterWarning)
    (disobedience : OriginalWarnedDisobedienceByCanon1371i2 c)
    (reviewed : c.reviewedOriginalGeneralPenaltyConditions c.offender c.delict) :
    OriginalJustPenaltyDutyByCanon1371 c :=
  .disobedience kind disobedience reviewed

/-! Ad Tuendam Fidem (1998), 4(A), reprints c.1371 with the additional
c.750 §2 doctrine branch. The heading and n.2 source terms are unchanged.
This distinct historical rule supplies its own applicability and penalty
review, and has neither the 1983 restriction to c.752 nor the 2021
c.1365 mandatory censure plus office deprivation. -/
structure AdTuendamFidemDisobedienceCaseByCanon1371 where
  offender : PhysicalPersonId
  delict : EventId
  reviewed1998GeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualJustPenaltyImposedForOffense : PhysicalPersonId → EventId → EventId → Prop
  kind : OriginalDisobedienceOffenseByCanon1371
  doctrineReview : TeachingOffenseAssessmentByCanon1365
  disobedienceReview : WarnedDisobedienceCaseByCanon1371

def AmendedDoctrineOffenseByCanon1371i1 (c : AdTuendamFidemDisobedienceCaseByCanon1371) : Prop :=
  c.doctrineReview.offender = c.offender ∧ c.doctrineReview.delict = c.delict ∧
  c.doctrineReview.outsideNamedFaithOffenseByCanon1364p1 c.offender c.delict ∧
  DoctrineConductByCanon1365 c.doctrineReview ∧ UnretractedAfterAdmonitionByCanon1365 c.doctrineReview

def AmendedWarnedDisobedienceByCanon1371i2 (c : AdTuendamFidemDisobedienceCaseByCanon1371) : Prop :=
  c.disobedienceReview.offender = c.offender ∧ c.disobedienceReview.delict = c.delict ∧
  HistoricalOtherWarnedDisobedienceByCanon1371i2 c.disobedienceReview .amended1998

inductive AmendedJustPenaltyDutyByCanon1371 (c : AdTuendamFidemDisobedienceCaseByCanon1371) : Prop where
  | doctrine : c.kind = .unretractedCondemnedDoctrine →
      AmendedDoctrineOffenseByCanon1371i1 c →
      c.reviewed1998GeneralPenaltyConditions c.offender c.delict → AmendedJustPenaltyDutyByCanon1371 c
  | disobedience : c.kind = .persistentDisobedienceAfterWarning →
      AmendedWarnedDisobedienceByCanon1371i2 c →
      c.reviewed1998GeneralPenaltyConditions c.offender c.delict → AmendedJustPenaltyDutyByCanon1371 c

def AmendedJustPenaltyDutyFulfilledByCanon1371 (c : AdTuendamFidemDisobedienceCaseByCanon1371) : Prop :=
  AmendedJustPenaltyDutyByCanon1371 c ∧ ∃ penalty, c.actualJustPenaltyImposedForOffense c.offender c.delict penalty

theorem canon1371i1_1998_unretracted_admonished_doctrine_requires_just_penalty
    (c : AdTuendamFidemDisobedienceCaseByCanon1371)
    (kind : c.kind = .unretractedCondemnedDoctrine)
    (offense : AmendedDoctrineOffenseByCanon1371i1 c)
    (reviewed : c.reviewed1998GeneralPenaltyConditions c.offender c.delict) :
    AmendedJustPenaltyDutyByCanon1371 c := .doctrine kind offense reviewed

theorem canon1371i2_1998_persistent_disobedience_requires_just_penalty
    (c : AdTuendamFidemDisobedienceCaseByCanon1371)
    (kind : c.kind = .persistentDisobedienceAfterWarning)
    (offense : AmendedWarnedDisobedienceByCanon1371i2 c)
    (reviewed : c.reviewed1998GeneralPenaltyConditions c.offender c.delict) :
    AmendedJustPenaltyDutyByCanon1371 c := .disobedience kind offense reviewed

/-- Historical c.1372 and revised c.1366 have the same clause wording.
They use the same scoped facts, with separate source-version duty gates. -/
abbrev OriginalPontificalAppealByCanon1372 := AppealAgainstPontificalActByCanon1366

def OriginalCensureDutyByCanon1372 (c : OriginalPontificalAppealByCanon1372) : Prop :=
  CensureTriggerByCanon1366 c

def OriginalCensureDutyFulfilledByCanon1372 (c : OriginalPontificalAppealByCanon1372) : Prop :=
  OriginalCensureDutyByCanon1372 c ∧ ∃ penalty, c.actualCensureImposed c.offender c.appeal penalty

theorem canon1372_1983_appeal_against_pontifical_act_requires_censure
    (c : OriginalPontificalAppealByCanon1372)
    (appeal : CensureTriggerByCanon1366 c) :
    OriginalCensureDutyByCanon1372 c := appeal

/-- Historical c.1373: the AAS and 2022 Latin synopsis retain
`publice aut subditorum`. The historical comparative English synopsis
reads public incitement among subjects. A qualified review supplies the
scope used; neither conditional reading is selected as controlling. -/
inductive OriginalIncitementScopeByCanon1373 where
  | publicAmongSubjects
  | publicOrAmongSubjects
  deriving DecidableEq, Repr

structure OriginalProvocationByCanon1373 where
  offender : PhysicalPersonId
  delict : EventId
  target : SubjectId
  audience : SubjectId
  provokingAct : ActId
  reviewedScope : Option OriginalIncitementScopeByCanon1373
  actualApostolicSee : SubjectId → Prop
  actualOrdinary : SubjectId → Prop
  audienceAreSubjectsOf : SubjectId → SubjectId → Prop
  actualPublicIncitement : PhysicalPersonId → EventId → SubjectId → Prop
  actuallyIncitesAnimosities : PhysicalPersonId → EventId → SubjectId → SubjectId → Prop
  actuallyIncitesHatred : PhysicalPersonId → EventId → SubjectId → SubjectId → Prop
  actualActOfEcclesiasticalPower : ActId → Prop
  actualActOfEcclesiasticalMinistry : ActId → Prop
  sameIncitementBecauseOfAct : PhysicalPersonId → EventId → SubjectId → ActId → Prop
  actuallyProvokesSubjectDisobedience : PhysicalPersonId → EventId → SubjectId → SubjectId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualInterdictImposed : PhysicalPersonId → EventId → EventId → Prop
  actualOtherJustPenaltyImposed : PhysicalPersonId → EventId → EventId → Prop

def OriginalTargetByCanon1373 (c : OriginalProvocationByCanon1373) : Prop :=
  c.actualApostolicSee c.target ∨ c.actualOrdinary c.target

def OriginalIncitementAudienceScopeByCanon1373 (c : OriginalProvocationByCanon1373) : Prop :=
  (c.reviewedScope = some .publicAmongSubjects ∧
    c.actualPublicIncitement c.offender c.delict c.audience ∧ c.audienceAreSubjectsOf c.audience c.target) ∨
  (c.reviewedScope = some .publicOrAmongSubjects ∧
    (c.actualPublicIncitement c.offender c.delict c.audience ∨ c.audienceAreSubjectsOf c.audience c.target))

def OriginalHostilityIncitementByCanon1373 (c : OriginalProvocationByCanon1373) : Prop :=
  OriginalTargetByCanon1373 c ∧ OriginalIncitementAudienceScopeByCanon1373 c ∧
  (c.actuallyIncitesAnimosities c.offender c.delict c.audience c.target ∨
   c.actuallyIncitesHatred c.offender c.delict c.audience c.target) ∧
  (c.actualActOfEcclesiasticalPower c.provokingAct ∨
   c.actualActOfEcclesiasticalMinistry c.provokingAct) ∧
  c.sameIncitementBecauseOfAct c.offender c.delict c.target c.provokingAct

/-- Separate source alternative: provocation of subjects to disobey
that See or Ordinary. Publicity and motive of the first alternative
are not imposed on this route; the Guide, section 107, distinguishes
these delicts and discusses publicity as relevant to the sanction. -/
def OriginalSubjectDisobedienceProvocationByCanon1373 (c : OriginalProvocationByCanon1373) : Prop :=
  OriginalTargetByCanon1373 c ∧ c.audienceAreSubjectsOf c.audience c.target ∧
  c.actuallyProvokesSubjectDisobedience c.offender c.delict c.audience c.target

def OriginalInterdictOrJustPenaltyDutyByCanon1373 (c : OriginalProvocationByCanon1373) : Prop :=
  (OriginalHostilityIncitementByCanon1373 c ∨ OriginalSubjectDisobedienceProvocationByCanon1373 c) ∧
  c.reviewedGeneralPenaltyConditions c.offender c.delict

def OriginalInterdictOrJustPenaltyDutyFulfilledByCanon1373 (c : OriginalProvocationByCanon1373) : Prop :=
  OriginalInterdictOrJustPenaltyDutyByCanon1373 c ∧
  (∃ penalty, c.actualInterdictImposed c.offender c.delict penalty ∨
    c.actualOtherJustPenaltyImposed c.offender c.delict penalty)

theorem canon1373_1983_hatred_or_disobedience_creates_interdict_or_just_penalty_duty
    (c : OriginalProvocationByCanon1373)
    (route : OriginalHostilityIncitementByCanon1373 c ∨ OriginalSubjectDisobedienceProvocationByCanon1373 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    OriginalInterdictOrJustPenaltyDutyByCanon1373 c := ⟨route, reviewed⟩

theorem canon1373_1983_unreviewed_scope_does_not_establish_hostility_route
    (c : OriginalProvocationByCanon1373) (unknown : c.reviewedScope = none) :
    ¬ OriginalHostilityIncitementByCanon1373 c := by
  intro h
  rcases h.2.1 with ⟨strict, _, _⟩ | ⟨literal, _⟩
  · rw [unknown] at strict
    contradiction
  · rw [unknown] at literal
    contradiction

/-- Original c.1374: actual membership, promotion, or direction of
an association plotting against the Church. Plot classification and
penal conditions are supplied for the same association and conduct. -/
structure OriginalAntiChurchAssociationByCanon1374 where
  offender : PhysicalPersonId
  delict : EventId
  association : InstitutionId
  actualAssociationPlotsAgainstChurch : InstitutionId → EventId → Prop
  actuallyJoinsAssociation : PhysicalPersonId → EventId → InstitutionId → Prop
  actuallyPromotesAssociation : PhysicalPersonId → EventId → InstitutionId → Prop
  actuallyDirectsAssociation : PhysicalPersonId → EventId → InstitutionId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualJustPenaltyImposed : PhysicalPersonId → EventId → EventId → Prop
  actualInterdictImposed : PhysicalPersonId → EventId → EventId → Prop

inductive OriginalAssociationPenaltyKindByCanon1374 where
  | memberJustPenalty | promoterInterdict
  deriving DecidableEq

def OriginalAssociationMembershipOffenseByCanon1374 (c : OriginalAntiChurchAssociationByCanon1374) : Prop :=
  c.actualAssociationPlotsAgainstChurch c.association c.delict ∧
  c.actuallyJoinsAssociation c.offender c.delict c.association

def OriginalAssociationPromotionOrDirectionOffenseByCanon1374 (c : OriginalAntiChurchAssociationByCanon1374) : Prop :=
  c.actualAssociationPlotsAgainstChurch c.association c.delict ∧
  (c.actuallyPromotesAssociation c.offender c.delict c.association ∨
   c.actuallyDirectsAssociation c.offender c.delict c.association)

def OriginalAssociationPenaltyByCanon1374 (c : OriginalAntiChurchAssociationByCanon1374)
    (kind : OriginalAssociationPenaltyKindByCanon1374) : Prop :=
  (match kind with
  | .memberJustPenalty => OriginalAssociationMembershipOffenseByCanon1374 c
  | .promoterInterdict => OriginalAssociationPromotionOrDirectionOffenseByCanon1374 c) ∧
  c.reviewedGeneralPenaltyConditions c.offender c.delict

/-- Each applicable local penalty route must be met. In particular, a
just penalty alone cannot fulfill the source-specific interdict duty.
The definition does not demand two distinct penalty identities: an
actual interdict may also be reviewed as a just penalty. -/
def OriginalAssociationPenaltyDutiesFulfilledByCanon1374 (c : OriginalAntiChurchAssociationByCanon1374) : Prop :=
  (∃ kind, OriginalAssociationPenaltyByCanon1374 c kind) ∧
  (OriginalAssociationPenaltyByCanon1374 c .memberJustPenalty →
    ∃ penalty, c.actualJustPenaltyImposed c.offender c.delict penalty) ∧
  (OriginalAssociationPenaltyByCanon1374 c .promoterInterdict →
    ∃ penalty, c.actualInterdictImposed c.offender c.delict penalty)

theorem canon1374_1983_member_and_promoter_have_distinct_penalty_routes
    (c : OriginalAntiChurchAssociationByCanon1374)
    (member : OriginalAssociationMembershipOffenseByCanon1374 c)
    (promoter : OriginalAssociationPromotionOrDirectionOffenseByCanon1374 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    OriginalAssociationPenaltyByCanon1374 c .memberJustPenalty ∧
      OriginalAssociationPenaltyByCanon1374 c .promoterInterdict :=
  ⟨⟨member, reviewed⟩, ⟨promoter, reviewed⟩⟩

theorem canon1374_1983_member_just_penalty_route
    (c : OriginalAntiChurchAssociationByCanon1374)
    (member : OriginalAssociationMembershipOffenseByCanon1374 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    OriginalAssociationPenaltyByCanon1374 c .memberJustPenalty := ⟨member, reviewed⟩

theorem canon1374_1983_promoter_interdict_route
    (c : OriginalAntiChurchAssociationByCanon1374)
    (promoter : OriginalAssociationPromotionOrDirectionOffenseByCanon1374 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    OriginalAssociationPenaltyByCanon1374 c .promoterInterdict := ⟨promoter, reviewed⟩

/-- Historical c.1375 uses `bonorum sacrorum aliorumve ecclesiasticorum
bonorum` and `iusta poena puniri possunt`. Keep the original sacred goods,
freedom of ecclesiastical power, and permissive consequence separate
from the revised c.1372 expiatory-penalty duty. -/
structure OriginalLibertyCaseByCanon1375 where
  offender : PhysicalPersonId
  delict : EventId
  ministryOrPowerActivity : EventId
  useActivity : EventId
  sacredOrEcclesiasticalGoods : EventId
  intimidatedPerson : PhysicalPersonId
  priorExercise : EventId
  exerciseAt : Instant
  intimidationAt : Instant
  electionReview : ElectionInterferenceCaseByCanon1372p1i2
  actualImpedimentToMinistryFreedom : PhysicalPersonId → EventId → EventId → Prop
  actualImpedimentToEcclesiasticalPowerFreedom : PhysicalPersonId → EventId → EventId → Prop
  actualLawfulUseOfSacredGoods : EventId → EventId → Prop
  actualLawfulUseOfOtherEcclesiasticalGoods : EventId → EventId → Prop
  actualImpedimentToThatUse : PhysicalPersonId → EventId → EventId → EventId → Prop
  actualPriorExerciseOfEcclesiasticalPower : PhysicalPersonId → EventId → Instant → Prop
  actualPriorExerciseOfEcclesiasticalMinistry : PhysicalPersonId → EventId → Instant → Prop
  actualReviewedIntimidationOfPerson : PhysicalPersonId → EventId → PhysicalPersonId → Instant → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualJustPenaltyImposed : PhysicalPersonId → EventId → EventId → Prop

def OriginalMinistryPowerOrGoodsImpedimentByCanon1375 (c : OriginalLibertyCaseByCanon1375) : Prop :=
  c.actualImpedimentToMinistryFreedom c.offender c.delict c.ministryOrPowerActivity ∨
  c.actualImpedimentToEcclesiasticalPowerFreedom c.offender c.delict c.ministryOrPowerActivity ∨
  ((c.actualLawfulUseOfSacredGoods c.useActivity c.sacredOrEcclesiasticalGoods ∨
    c.actualLawfulUseOfOtherEcclesiasticalGoods c.useActivity c.sacredOrEcclesiasticalGoods) ∧
   c.actualImpedimentToThatUse c.offender c.delict c.useActivity c.sacredOrEcclesiasticalGoods)

def OriginalElectionFreedomImpedimentByCanon1375 (c : OriginalLibertyCaseByCanon1375) : Prop :=
  let e := c.electionReview
  e.actualCanonicalElection e.election ∧ e.actualHindranceOfElectionFreedom c.offender c.delict e.election

def OriginalElectionParticipantIntimidationByCanon1375 (c : OriginalLibertyCaseByCanon1375) : Prop :=
  let e := c.electionReview
  e.actualCanonicalElection e.election ∧
  (e.actualElectorForElection e.intimidatedPerson e.election ∨ e.actualElectedInElection e.intimidatedPerson e.election) ∧
  e.actualIntimidationOfElectionParticipant c.offender c.delict e.election e.intimidatedPerson

/-- `exercuit` requires actual earlier exercise by the person subsequently
intimidated. Perterrent conduct classification, including the severity and
scope of actual intimidation, remains a supplied reviewed fact. -/
def OriginalPriorMinistryOrPowerIntimidationByCanon1375 (c : OriginalLibertyCaseByCanon1375) : Prop :=
  (c.actualPriorExerciseOfEcclesiasticalPower c.intimidatedPerson c.priorExercise c.exerciseAt ∨
   c.actualPriorExerciseOfEcclesiasticalMinistry c.intimidatedPerson c.priorExercise c.exerciseAt) ∧
  c.actualReviewedIntimidationOfPerson c.offender c.delict c.intimidatedPerson c.intimidationAt ∧
  c.exerciseAt.tick < c.intimidationAt.tick

def OriginalLibertyInterferenceByCanon1375 (c : OriginalLibertyCaseByCanon1375) : Prop :=
  OriginalMinistryPowerOrGoodsImpedimentByCanon1375 c ∨ OriginalElectionFreedomImpedimentByCanon1375 c ∨
  OriginalElectionParticipantIntimidationByCanon1375 c ∨ OriginalPriorMinistryOrPowerIntimidationByCanon1375 c

def OriginalJustPenaltyPermittedByCanon1375 (c : OriginalLibertyCaseByCanon1375) : Prop :=
  OriginalLibertyInterferenceByCanon1375 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict

/-- The permissible sanction is distinguished from its actual exercise. -/
def OriginalPermittedJustPenaltyActuallyImposedByCanon1375 (c : OriginalLibertyCaseByCanon1375) : Prop :=
  OriginalJustPenaltyPermittedByCanon1375 c ∧ ∃ penalty, c.actualJustPenaltyImposed c.offender c.delict penalty

theorem canon1375_1983_listed_interference_permits_just_penalty
    (c : OriginalLibertyCaseByCanon1375) (offense : OriginalLibertyInterferenceByCanon1375 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    OriginalJustPenaltyPermittedByCanon1375 c := ⟨offense, reviewed⟩

theorem canon1375_1983_prior_exercise_must_precede_intimidation
    (c : OriginalLibertyCaseByCanon1375) (notEarlier : ¬ c.exerciseAt.tick < c.intimidationAt.tick) :
    ¬ OriginalPriorMinistryOrPowerIntimidationByCanon1375 c :=
  fun h => notEarlier h.2.2

structure OriginalSacredThingProfanationByCanon1376 where
  offender : PhysicalPersonId
  delict : EventId
  object : SacredObjectIdByCanon1369
  kind : SacredObjectKindByCanon1369
  actualSacredObjectOfKind : SacredObjectIdByCanon1369 → SacredObjectKindByCanon1369 → Prop
  actualProfanationOfObject : PhysicalPersonId → EventId → SacredObjectIdByCanon1369 → Prop
  reviewedOriginalPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualJustPenaltyImposedForOffense : PhysicalPersonId → EventId → EventId → Prop

def OriginalSacredObjectProfanationOffenseByCanon1376 (c : OriginalSacredThingProfanationByCanon1376) : Prop :=
  c.actualSacredObjectOfKind c.object c.kind ∧ c.actualProfanationOfObject c.offender c.delict c.object

def OriginalJustPenaltyDutyByCanon1376 (c : OriginalSacredThingProfanationByCanon1376) : Prop :=
  OriginalSacredObjectProfanationOffenseByCanon1376 c ∧ c.reviewedOriginalPenaltyConditions c.offender c.delict

def OriginalJustPenaltyDutyFulfilledByCanon1376 (c : OriginalSacredThingProfanationByCanon1376) : Prop :=
  OriginalJustPenaltyDutyByCanon1376 c ∧ ∃ penalty, c.actualJustPenaltyImposedForOffense c.offender c.delict penalty

theorem canon1376_1983_profanation_of_sacred_thing_requires_just_penalty
    (c : OriginalSacredThingProfanationByCanon1376)
    (sacred : c.actualSacredObjectOfKind c.object c.kind)
    (profaned : c.actualProfanationOfObject c.offender c.delict c.object)
    (reviewed : c.reviewedOriginalPenaltyConditions c.offender c.delict) :
    OriginalJustPenaltyDutyByCanon1376 c := ⟨⟨sacred, profaned⟩, reviewed⟩

theorem canon1376_1983_no_same_object_profanation_no_duty
    (c : OriginalSacredThingProfanationByCanon1376)
    (notProfaned : ¬ c.actualProfanationOfObject c.offender c.delict c.object) :
    ¬ OriginalJustPenaltyDutyByCanon1376 c :=
  fun duty => notProfaned duty.1.2

structure OriginalAlienationByCanon1377 where
  offender : PhysicalPersonId
  delict : EventId
  goods : GoodsIdByCanon1376
  alienation : ActId
  actualEcclesiasticalGoods : GoodsIdByCanon1376 → Prop
  actualAlienationOfGoods : PhysicalPersonId → EventId → ActId → GoodsIdByCanon1376 → Prop
  prescribedLicenceForAlienation : ActId → GoodsIdByCanon1376 → EventId → Prop
  actualMissingLicenceForAlienation : PhysicalPersonId → EventId → ActId → GoodsIdByCanon1376 → EventId → Prop
  reviewedOriginalPenaltyConditions : PhysicalPersonId → EventId → Prop
  actualJustPenaltyImposedForOffense : PhysicalPersonId → EventId → EventId → Prop

/-- Historical c.1377 is narrower than revised c.1376 paragraph 1 n.2.
It expressly names alienation and prescribed licence, rather than any
administrative act or any unmet formality. Actual missing licence is a
supplied fact, not inferred from an unknown licence record. -/
def OriginalMissingPrescribedLicenceByCanon1377 (c : OriginalAlienationByCanon1377) : Prop :=
  ∃ licence, c.prescribedLicenceForAlienation c.alienation c.goods licence ∧
    c.actualMissingLicenceForAlienation c.offender c.delict c.alienation c.goods licence

def OriginalUnlicensedAlienationOffenseByCanon1377 (c : OriginalAlienationByCanon1377) : Prop :=
  c.actualEcclesiasticalGoods c.goods ∧ c.actualAlienationOfGoods c.offender c.delict c.alienation c.goods ∧
  OriginalMissingPrescribedLicenceByCanon1377 c

def OriginalJustPenaltyDutyByCanon1377 (c : OriginalAlienationByCanon1377) : Prop :=
  OriginalUnlicensedAlienationOffenseByCanon1377 c ∧ c.reviewedOriginalPenaltyConditions c.offender c.delict

def OriginalJustPenaltyDutyFulfilledByCanon1377 (c : OriginalAlienationByCanon1377) : Prop :=
  OriginalJustPenaltyDutyByCanon1377 c ∧ ∃ penalty, c.actualJustPenaltyImposedForOffense c.offender c.delict penalty

theorem canon1377_1983_unlicensed_alienation_requires_just_penalty
    (c : OriginalAlienationByCanon1377)
    (offense : OriginalUnlicensedAlienationOffenseByCanon1377 c)
    (reviewed : c.reviewedOriginalPenaltyConditions c.offender c.delict) :
    OriginalJustPenaltyDutyByCanon1377 c := ⟨offense, reviewed⟩

theorem canon1377_1983_no_missing_prescribed_licence_no_duty
    (c : OriginalAlienationByCanon1377) (noMissing : ¬ OriginalMissingPrescribedLicenceByCanon1377 c) :
    ¬ OriginalJustPenaltyDutyByCanon1377 c :=
  fun duty => noMissing duty.1.2.2

-- The historical §1 references c.977's actual accomplice-absolution act.
-- The danger-of-death exception and the review of automatic-incurrence
-- conditions remain separate; this is no determination of sacramental validity.
structure OriginalPriestAbsolutionByCanon1378p1 where
  offender : PhysicalPersonId
  delict : EventId
  absolutionAct : EventId
  penitent : PhysicalPersonId
  actualActorIsPriest : PhysicalPersonId → Prop
  actualActPurportingSacramentalAbsolution : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Prop
  actualAccompliceInSixthCommandmentSin : PhysicalPersonId → PhysicalPersonId → EventId → Prop
  reviewedOutsideDangerOfDeath : PhysicalPersonId → EventId → Prop
  actualDangerOfDeath : PhysicalPersonId → EventId → Prop
  reviewedContraryToCanon977 : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Prop
  reviewedOriginalAutomaticPenaltyConditions : PhysicalPersonId → EventId → Prop
  knownOriginalCanon1323Exemption : PhysicalPersonId → EventId → Prop
  knownOriginalCanon1324p3Exclusion : PhysicalPersonId → EventId → Prop

def OriginalCanon977OffenseByCanon1378p1 (c : OriginalPriestAbsolutionByCanon1378p1) : Prop :=
  c.actualActorIsPriest c.offender ∧
  c.actualActPurportingSacramentalAbsolution c.offender c.delict c.absolutionAct c.penitent ∧
  c.actualAccompliceInSixthCommandmentSin c.offender c.penitent c.absolutionAct ∧
  c.reviewedOutsideDangerOfDeath c.penitent c.absolutionAct ∧ ¬ c.actualDangerOfDeath c.penitent c.absolutionAct ∧
  c.reviewedContraryToCanon977 c.offender c.delict c.absolutionAct c.penitent

def OriginalReservedLataeExcommunicationByCanon1378p1 (c : OriginalPriestAbsolutionByCanon1378p1) : Prop :=
  OriginalCanon977OffenseByCanon1378p1 c ∧
  c.reviewedOriginalAutomaticPenaltyConditions c.offender c.delict ∧
  ¬ c.knownOriginalCanon1323Exemption c.offender c.delict ∧
  ¬ c.knownOriginalCanon1324p3Exclusion c.offender c.delict

theorem canon1378p1_1983_reviewed_c977_violation_triggers_reserved_excommunication
    (c : OriginalPriestAbsolutionByCanon1378p1)
    (offense : OriginalCanon977OffenseByCanon1378p1 c)
    (automatic : c.reviewedOriginalAutomaticPenaltyConditions c.offender c.delict)
    (noExemption : ¬ c.knownOriginalCanon1323Exemption c.offender c.delict)
    (noMitigationExclusion : ¬ c.knownOriginalCanon1324p3Exclusion c.offender c.delict) :
    OriginalReservedLataeExcommunicationByCanon1378p1 c :=
  ⟨offense, automatic, noExemption, noMitigationExclusion⟩

theorem canon1378p1_1983_danger_of_death_excludes_c977_route
    (c : OriginalPriestAbsolutionByCanon1378p1) (danger : c.actualDangerOfDeath c.penitent c.absolutionAct) :
    ¬ OriginalCanon977OffenseByCanon1378p1 c :=
  fun offense => offense.2.2.2.2.1 danger

theorem canon1378p1_1983_known_general_exclusion_blocks_automatic_route
    (c : OriginalPriestAbsolutionByCanon1378p1)
    (exclusion : c.knownOriginalCanon1323Exemption c.offender c.delict ∨
      c.knownOriginalCanon1324p3Exclusion c.offender c.delict) :
    ¬ OriginalReservedLataeExcommunicationByCanon1378p1 c := by
  intro route
  rcases exclusion with exemption | mitigation
  · exact route.2.2.1 exemption
  · exact route.2.2.2 mitigation

inductive OriginalSacramentalActByCanon1378 where
  | nonpriestAttemptsEucharisticSacrifice
  | attemptsSacramentalAbsolution | hearsSacramentalConfession
  deriving DecidableEq

inductive OriginalAbsolutionCapacityGroundByCanon1378p2i2 where
  | ordinaryFacultyAndOrders | dangerOfDeathByCanon976 | suppliedFacultyByCanon144 | otherReviewedGround

structure OriginalSacramentalOffenseByCanon1378 where
  offender : PhysicalPersonId
  delict : EventId
  actIdentity : EventId
  penitent : PhysicalPersonId
  reviewedNotPromotedToPriestlyOrder : PhysicalPersonId → EventId → Prop
  knownPromotedToPriestlyOrder : PhysicalPersonId → EventId → Prop
  actualLiturgicalActOfEucharisticSacrificeAttempt : PhysicalPersonId → EventId → EventId → Prop
  actualAbsolutionOrConfessionConduct : PhysicalPersonId → EventId → EventId → PhysicalPersonId →
    OriginalSacramentalActByCanon1378 → Prop
  reviewedUnableValidlyToAbsolve : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Prop
  reviewedValidCapacityGround : PhysicalPersonId → EventId → EventId → PhysicalPersonId →
    OriginalAbsolutionCapacityGroundByCanon1378p2i2 → Prop
  reviewedOutsideCanon1378p1 : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Prop
  knownCanon1378p1Case : PhysicalPersonId → EventId → EventId → PhysicalPersonId → Prop

def OriginalNonpriestEucharisticAttemptByCanon1378p2i1 (c : OriginalSacramentalOffenseByCanon1378) : Prop :=
  c.reviewedNotPromotedToPriestlyOrder c.offender c.actIdentity ∧
  ¬ c.knownPromotedToPriestlyOrder c.offender c.actIdentity ∧
  c.actualLiturgicalActOfEucharisticSacrificeAttempt c.offender c.delict c.actIdentity

def OriginalActualAbsolutionAttemptByCanon1378p2i2 (c : OriginalSacramentalOffenseByCanon1378) : Prop :=
  c.actualAbsolutionOrConfessionConduct c.offender c.delict c.actIdentity c.penitent .attemptsSacramentalAbsolution

def OriginalActualConfessionHearingByCanon1378p2i2 (c : OriginalSacramentalOffenseByCanon1378) : Prop :=
  c.actualAbsolutionOrConfessionConduct c.offender c.delict c.actIdentity c.penitent .hearsSacramentalConfession

def OriginalOutsideAccompliceCaseByCanon1378p2i2 (c : OriginalSacramentalOffenseByCanon1378) : Prop :=
  c.reviewedOutsideCanon1378p1 c.offender c.delict c.actIdentity c.penitent ∧
  ¬ c.knownCanon1378p1Case c.offender c.delict c.actIdentity c.penitent

def OriginalReviewedIncapacityByCanon1378p2i2 (c : OriginalSacramentalOffenseByCanon1378) : Prop :=
  c.reviewedUnableValidlyToAbsolve c.offender c.delict c.actIdentity c.penitent ∧
  ∀ ground, ¬ c.reviewedValidCapacityGround c.offender c.delict c.actIdentity c.penitent ground

def OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2 (c : OriginalSacramentalOffenseByCanon1378) : Prop :=
  OriginalOutsideAccompliceCaseByCanon1378p2i2 c ∧ OriginalReviewedIncapacityByCanon1378p2i2 c ∧
  (OriginalActualAbsolutionAttemptByCanon1378p2i2 c ∨ OriginalActualConfessionHearingByCanon1378p2i2 c)

inductive OriginalCanon1378PenaltyKind where
  | p2Offense
  deriving DecidableEq

/-- Historical listed conduct. An offense alone does not provide an
automatic penalty or a current status finding. -/
inductive OriginalPenaltyByCanon1378
    (c : OriginalSacramentalOffenseByCanon1378) :
    OriginalCanon1378PenaltyKind → Prop where
  | eucharistCase : OriginalNonpriestEucharisticAttemptByCanon1378p2i1 c →
      OriginalPenaltyByCanon1378 c .p2Offense
  | absolutionCase : OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2 c →
      OriginalPenaltyByCanon1378 c .p2Offense

inductive OriginalAutomaticCensureByCanon1378p2 where
  | interdict | suspension

structure OriginalAutomaticCensureCaseByCanon1378p2 where
  facts : OriginalSacramentalOffenseByCanon1378
  reviewedClericAtConduct : PhysicalPersonId → EventId → Prop
  reviewedNonclericAtConduct : PhysicalPersonId → EventId → Prop
  reviewedOriginalAutomaticIncurrenceConditions : PhysicalPersonId → EventId → EventId →
    OriginalAutomaticCensureByCanon1378p2 → Prop
  knownOriginalCanon1323Exemption : PhysicalPersonId → EventId → Prop
  knownOriginalCanon1324p3Exclusion : PhysicalPersonId → EventId → Prop

def OriginalCensureStatusGroundByCanon1378p2 (c : OriginalAutomaticCensureCaseByCanon1378p2) :
    OriginalAutomaticCensureByCanon1378p2 → Prop
  | .interdict => c.reviewedNonclericAtConduct c.facts.offender c.facts.actIdentity ∧
      ¬ c.reviewedClericAtConduct c.facts.offender c.facts.actIdentity
  | .suspension => c.reviewedClericAtConduct c.facts.offender c.facts.actIdentity ∧
      ¬ c.reviewedNonclericAtConduct c.facts.offender c.facts.actIdentity

def OriginalAutomaticCensureRouteByCanon1378p2 (c : OriginalAutomaticCensureCaseByCanon1378p2)
    (kind : OriginalAutomaticCensureByCanon1378p2) : Prop :=
  OriginalPenaltyByCanon1378 c.facts .p2Offense ∧ OriginalCensureStatusGroundByCanon1378p2 c kind ∧
  c.reviewedOriginalAutomaticIncurrenceConditions c.facts.offender c.facts.delict c.facts.actIdentity kind ∧
  ¬ c.knownOriginalCanon1323Exemption c.facts.offender c.facts.delict ∧
  ¬ c.knownOriginalCanon1324p3Exclusion c.facts.offender c.facts.delict

theorem canon1378p2_1983_listed_attempts_trigger_status_specific_automatic_penalty
    (c : OriginalAutomaticCensureCaseByCanon1378p2) (kind : OriginalAutomaticCensureByCanon1378p2)
    (offense : OriginalPenaltyByCanon1378 c.facts .p2Offense)
    (status : OriginalCensureStatusGroundByCanon1378p2 c kind)
    (reviewed : c.reviewedOriginalAutomaticIncurrenceConditions c.facts.offender c.facts.delict c.facts.actIdentity kind)
    (noExemption : ¬ c.knownOriginalCanon1323Exemption c.facts.offender c.facts.delict)
    (noMitigatingExclusion : ¬ c.knownOriginalCanon1324p3Exclusion c.facts.offender c.facts.delict) :
    OriginalAutomaticCensureRouteByCanon1378p2 c kind :=
  ⟨offense, status, reviewed, noExemption, noMitigatingExclusion⟩

theorem canon1378p2_1983_clerical_status_selects_suspension_over_interdict
    (c : OriginalAutomaticCensureCaseByCanon1378p2)
    (cleric : c.reviewedClericAtConduct c.facts.offender c.facts.actIdentity) :
    ¬ OriginalAutomaticCensureRouteByCanon1378p2 c .interdict :=
  fun route => route.2.1.2 cleric

theorem canon1378p2i1_1983_nonpriest_eucharistic_attempt_is_listed_offense
    (c : OriginalSacramentalOffenseByCanon1378)
    (attempt : OriginalNonpriestEucharisticAttemptByCanon1378p2i1 c) :
    OriginalPenaltyByCanon1378 c .p2Offense :=
  .eucharistCase attempt

theorem canon1378p2i1_1983_actual_priesthood_excludes_nonpriest_attempt_route
    (c : OriginalSacramentalOffenseByCanon1378)
    (priest : c.knownPromotedToPriestlyOrder c.offender c.actIdentity) :
    ¬ OriginalNonpriestEucharisticAttemptByCanon1378p2i1 c :=
  fun offense => offense.2.1 priest

theorem canon1378p2i2_1983_incapacity_and_actual_conduct_outside_p1_is_listed_offense
    (c : OriginalSacramentalOffenseByCanon1378)
    (offense : OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2 c) :
    OriginalPenaltyByCanon1378 c .p2Offense :=
  .absolutionCase offense

theorem canon1378p2i2_1983_known_p1_case_excludes_incapacity_offense
    (c : OriginalSacramentalOffenseByCanon1378)
    (p1 : c.knownCanon1378p1Case c.offender c.delict c.actIdentity c.penitent) :
    ¬ OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2 c :=
  fun offense => offense.1.2 p1

theorem canon1378p2i2_1983_same_case_reviewed_capacity_excludes_offense
    (c : OriginalSacramentalOffenseByCanon1378) (ground : OriginalAbsolutionCapacityGroundByCanon1378p2i2)
    (capacity : c.reviewedValidCapacityGround c.offender c.delict c.actIdentity c.penitent ground) :
    ¬ OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2 c :=
  fun offense => offense.2.1.2 ground capacity

inductive OriginalAdditionalPenaltyKindByCanon1378p3 where
  | censure (kind : CensureKind)
  | expiatory (descriptor : OriginalExpiatoryPenaltyByCanon1336)

def OriginalAdditionalPenaltyClassByCanon1378p3 : OriginalAdditionalPenaltyKindByCanon1378p3 → SanctionKind
  | .censure _ => .censure
  | .expiatory _ => .expiatory

structure OriginalAdditionalPenaltyCaseByCanon1378p3 where
  facts : OriginalSacramentalOffenseByCanon1378
  originalAutomaticPenalty : EventId
  proposedAdditionalPenalty : EventId
  kind : OriginalAdditionalPenaltyKindByCanon1378p3
  selectionReview : OriginalIndeterminateSelectionByCanon1349
  censureReview : Option PassiveBriberyCensureReviewByCanon1377p1
  reviewedOtherLawSelection : PhysicalPersonId → EventId → EventId → OriginalAdditionalPenaltyKindByCanon1378p3 → Prop
  reviewedApplicableAdditionAccordingToDelictGravity : PhysicalPersonId → EventId → EventId → EventId →
    OriginalAdditionalPenaltyKindByCanon1378p3 → Prop
  actualSelectedAdditionalPenaltyImposed : PhysicalPersonId → EventId → EventId → OriginalAdditionalPenaltyKindByCanon1378p3 → Prop

def OriginalAdditionalPenaltyKindConditionByCanon1378p3 (c : OriginalAdditionalPenaltyCaseByCanon1378p3) : Prop :=
  match c.kind with
  | .censure _ => ∃ r, c.censureReview = some r ∧ r.penalty = c.proposedAdditionalPenalty ∧
    r.warning.offender = c.facts.offender ∧ r.warning.delict = c.facts.delict ∧
    CensureValidityRequirementByCanon1347 r.warning ∧
    r.contumacy.offender = c.facts.offender ∧ r.contumacy.delict = c.facts.delict ∧
    r.reviewedContinuedContumacy ∧ ¬ ContumacyDepartedByCanon1347p2 r.contumacy
  | .expiatory descriptor => OriginalExpiatoryPenaltyMayAffectOffenderByCanon1336p1 descriptor ∧
    (c.selectionReview.selectedPerpetualPenalty ↔ descriptor.duration = .perpetual)

def OriginalAdditionalPenaltySelectionByCanon1378p3 (c : OriginalAdditionalPenaltyCaseByCanon1378p3) : Prop :=
  let candidate := c.selectionReview
  candidate.offender = c.facts.offender ∧ candidate.delict = c.facts.delict ∧
  candidate.selectedPenalty = c.proposedAdditionalPenalty ∧
  candidate.selectedKind = OriginalAdditionalPenaltyClassByCanon1378p3 c.kind ∧ candidate.qualifiedCompetentJudge ∧
  (OriginalIndeterminateSelectionScreenByCanon1349 candidate ∨
   (candidate.determination = .otherLawProvidesOtherwise ∧
    c.reviewedOtherLawSelection c.facts.offender c.facts.delict c.proposedAdditionalPenalty c.kind))

def OriginalAdditionalPenaltyPermittedByCanon1378p3 (c : OriginalAdditionalPenaltyCaseByCanon1378p3) : Prop :=
  OriginalPenaltyByCanon1378 c.facts .p2Offense ∧ c.proposedAdditionalPenalty ≠ c.originalAutomaticPenalty ∧
  OriginalAdditionalPenaltySelectionByCanon1378p3 c ∧ OriginalAdditionalPenaltyKindConditionByCanon1378p3 c ∧
  c.reviewedApplicableAdditionAccordingToDelictGravity c.facts.offender c.facts.delict c.facts.actIdentity
    c.proposedAdditionalPenalty c.kind

def OriginalAdditionalPenaltyActuallyImposedByCanon1378p3 (c : OriginalAdditionalPenaltyCaseByCanon1378p3) : Prop :=
  OriginalAdditionalPenaltyPermittedByCanon1378p3 c ∧
  c.actualSelectedAdditionalPenaltyImposed c.facts.offender c.facts.delict c.proposedAdditionalPenalty c.kind

theorem canon1378p3_1983_gravity_permits_additional_penalty_after_p2
    (c : OriginalAdditionalPenaltyCaseByCanon1378p3)
    (offense : OriginalPenaltyByCanon1378 c.facts .p2Offense)
    (distinct : c.proposedAdditionalPenalty ≠ c.originalAutomaticPenalty)
    (selection : OriginalAdditionalPenaltySelectionByCanon1378p3 c)
    (kind : OriginalAdditionalPenaltyKindConditionByCanon1378p3 c)
    (applicable : c.reviewedApplicableAdditionAccordingToDelictGravity c.facts.offender c.facts.delict c.facts.actIdentity
      c.proposedAdditionalPenalty c.kind) :
    OriginalAdditionalPenaltyPermittedByCanon1378p3 c :=
  ⟨offense, distinct, selection, kind, applicable⟩

theorem canon1378p3_1983_excommunication_candidate_included_with_censure_conditions
    (c : OriginalAdditionalPenaltyCaseByCanon1378p3) (excommunication : c.kind = .censure .excommunication)
    (permitted : OriginalAdditionalPenaltyPermittedByCanon1378p3 c) :
    c.kind = .censure .excommunication ∧ OriginalAdditionalPenaltyKindConditionByCanon1378p3 c :=
  ⟨excommunication, permitted.2.2.2.1⟩

inductive OriginalSpecificSacramentalCaseByCanon1378 where
  | accompliceAbsolution | nonpriestEucharisticAttempt | incapableAbsolutionOrConfession

structure OriginalSacramentSimulationByCanon1379 where
  offender : PhysicalPersonId
  delict : EventId
  simulationAct : EventId
  sacrament : Sacrament
  actualSimulationAsPersonAdministering : PhysicalPersonId → EventId → EventId → Sacrament → Prop
  reviewedOutsideOriginalCanon1378 : PhysicalPersonId → EventId → EventId → Prop
  knownOriginalCanon1378Case : PhysicalPersonId → EventId → EventId →
    OriginalSpecificSacramentalCaseByCanon1378 → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  reviewedApplicableJustPenalty : PhysicalPersonId → EventId → EventId → EventId → Prop
  actualSelectedPenaltyImposed : PhysicalPersonId → EventId → EventId → Prop

def OriginalResidualSacramentSimulationByCanon1379 (c : OriginalSacramentSimulationByCanon1379) : Prop :=
  c.actualSimulationAsPersonAdministering c.offender c.delict c.simulationAct c.sacrament ∧
  c.reviewedOutsideOriginalCanon1378 c.offender c.delict c.simulationAct ∧
  ∀ kind, ¬ c.knownOriginalCanon1378Case c.offender c.delict c.simulationAct kind

def OriginalJustPenaltyDutyByCanon1379 (c : OriginalSacramentSimulationByCanon1379) : Prop :=
  OriginalResidualSacramentSimulationByCanon1379 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict

def OriginalJustPenaltyDutyFulfilledByCanon1379 (c : OriginalSacramentSimulationByCanon1379) : Prop :=
  OriginalJustPenaltyDutyByCanon1379 c ∧ ∃ penalty,
    c.reviewedApplicableJustPenalty c.offender c.delict c.simulationAct penalty ∧
    c.actualSelectedPenaltyImposed c.offender c.delict penalty

theorem canon1379_1983_other_sacrament_simulation_requires_just_penalty
    (c : OriginalSacramentSimulationByCanon1379)
    (simulation : OriginalResidualSacramentSimulationByCanon1379 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    OriginalJustPenaltyDutyByCanon1379 c := ⟨simulation, reviewed⟩

theorem canon1379_1983_known_same_canon1378_case_excludes_residual_route
    (c : OriginalSacramentSimulationByCanon1379) (kind : OriginalSpecificSacramentalCaseByCanon1378)
    (specific : c.knownOriginalCanon1378Case c.offender c.delict c.simulationAct kind) :
    ¬ OriginalResidualSacramentSimulationByCanon1379 c :=
  fun residual => residual.2.2 kind specific

inductive SacramentalSimonyRole where
  | celebrant
  | recipient
  deriving DecidableEq, Repr

/-- The classification is attached to a specific actual celebration or reception.
No inference is made from a payment, fee, or offering alone. -/
structure SacramentalSimonyFacts where
  offender : PhysicalPersonId
  delict : EventId
  act : EventId
  sacrament : Sacrament
  role : SacramentalSimonyRole
  actualCelebrationOrReception :
    PhysicalPersonId → EventId → Sacrament → SacramentalSimonyRole → Prop
  reviewedActThroughSimony :
    PhysicalPersonId → EventId → EventId → Sacrament → SacramentalSimonyRole → Prop

def SimoniacalSacramentalConduct (c : SacramentalSimonyFacts) : Prop :=
  c.actualCelebrationOrReception c.offender c.act c.sacrament c.role ∧
  c.reviewedActThroughSimony c.offender c.delict c.act c.sacrament c.role

structure OriginalSimonyByCanon1380 where
  facts : SacramentalSimonyFacts
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  reviewedCleric : PhysicalPersonId → Prop
  reviewedApplicableCensure : PhysicalPersonId → EventId → EventId → CensureKind → Prop
  actualCensureImposed : PhysicalPersonId → EventId → EventId → CensureKind → Prop

def OriginalInterdictOrSuspensionDutyByCanon1380 (c : OriginalSimonyByCanon1380) : Prop :=
  SimoniacalSacramentalConduct c.facts ∧ c.reviewedGeneralPenaltyConditions c.facts.offender c.facts.delict

def OriginalSimonyCensureRouteByCanon1380
    (c : OriginalSimonyByCanon1380) (penalty : EventId) (kind : CensureKind) : Prop :=
  OriginalInterdictOrSuspensionDutyByCanon1380 c ∧
  (kind = .interdict ∨ (kind = .suspension ∧ c.reviewedCleric c.facts.offender)) ∧
  c.reviewedApplicableCensure c.facts.offender c.facts.delict penalty kind

def OriginalSimonyCensureDutyFulfilledByCanon1380 (c : OriginalSimonyByCanon1380) : Prop :=
  ∃ penalty kind, OriginalSimonyCensureRouteByCanon1380 c penalty kind ∧
    c.actualCensureImposed c.facts.offender c.facts.delict penalty kind

theorem canon1380_1983_simony_in_sacrament_requires_interdict_or_suspension
    (c : OriginalSimonyByCanon1380) (conduct : SimoniacalSacramentalConduct c.facts)
    (reviewed : c.reviewedGeneralPenaltyConditions c.facts.offender c.facts.delict) :
    OriginalInterdictOrSuspensionDutyByCanon1380 c := ⟨conduct, reviewed⟩

theorem canon1380_1983_suspension_route_requires_reviewed_cleric
    (c : OriginalSimonyByCanon1380) (penalty : EventId)
    (route : OriginalSimonyCensureRouteByCanon1380 c penalty .suspension) :
    c.reviewedCleric c.facts.offender := by
  rcases route.2.1 with impossible | clerical
  · cases impossible
  · exact clerical.2

inductive SimonyPenaltyChoiceByCanon1380 where
  | interdict
  | suspension
  | expiatory (descriptor : ExpiatoryPenaltyDescriptorByCanon1336)

structure SimonyPenaltyResponseByCanon1380 where
  facts : SacramentalSimonyFacts
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  reviewedApplicablePenalty : PhysicalPersonId → EventId → EventId → SimonyPenaltyChoiceByCanon1380 → Prop
  actualPenaltyImposed : PhysicalPersonId → EventId → EventId → SimonyPenaltyChoiceByCanon1380 → Prop

def RevisedSimonyPenaltyClassByCanon1380 : SimonyPenaltyChoiceByCanon1380 → Prop
  | .interdict | .suspension => True
  | .expiatory descriptor => descriptor.kind ≠ .dismissFromClericalState

def PunishmentRequiredByCanon1380 (c : SimonyPenaltyResponseByCanon1380) : Prop :=
  SimoniacalSacramentalConduct c.facts ∧ c.reviewedGeneralPenaltyConditions c.facts.offender c.facts.delict

def RevisedSimonyPenaltyRouteByCanon1380
    (c : SimonyPenaltyResponseByCanon1380) (penalty : EventId) (kind : SimonyPenaltyChoiceByCanon1380) : Prop :=
  PunishmentRequiredByCanon1380 c ∧ RevisedSimonyPenaltyClassByCanon1380 kind ∧
    c.reviewedApplicablePenalty c.facts.offender c.facts.delict penalty kind

def RevisedSimonyPenaltyDutyFulfilledByCanon1380 (c : SimonyPenaltyResponseByCanon1380) : Prop :=
  ∃ penalty kind, RevisedSimonyPenaltyRouteByCanon1380 c penalty kind ∧
    c.actualPenaltyImposed c.facts.offender c.facts.delict penalty kind

theorem canon1380_simoniacal_sacramental_act_enters_enumerated_penalty_range
    (c : SimonyPenaltyResponseByCanon1380) (offense : SimoniacalSacramentalConduct c.facts)
    (reviewed : c.reviewedGeneralPenaltyConditions c.facts.offender c.facts.delict) :
    PunishmentRequiredByCanon1380 c := ⟨offense, reviewed⟩

theorem canon1380_2021_section_five_excluded_from_simony_penalty_route
    (c : SimonyPenaltyResponseByCanon1380) (penalty : EventId)
    (duration : ExpiatoryPenaltyDurationByCanon1336p1) :
    ¬ RevisedSimonyPenaltyRouteByCanon1380 c penalty (.expiatory ⟨.dismissFromClericalState, duration⟩) :=
  fun route => route.2.1 rfl

/-- The positive classification is restricted to communicatio in sacris.
Canon 844 permissions and canon 908 prohibitions concern the actual act.
A specialized jurisdictional reservation does not decide this offense. -/
structure SacredCommunicationOffenseByCanon1381 where
  offender : PhysicalPersonId
  delict : EventId
  act : EventId
  actualCommunicatioInSacris : PhysicalPersonId → EventId → Prop
  reviewedAsProhibited : PhysicalPersonId → EventId → EventId → Prop
  knownApplicablePermission : PhysicalPersonId → EventId → Prop

def PenalTriggerByCanon1381 (c : SacredCommunicationOffenseByCanon1381) : Prop :=
  c.actualCommunicatioInSacris c.offender c.act ∧
  c.reviewedAsProhibited c.offender c.delict c.act ∧
  ¬ c.knownApplicablePermission c.offender c.act

structure SacredCommunicationPenaltyResponseByCanon1381 where
  facts : SacredCommunicationOffenseByCanon1381
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  reviewedApplicableJustPenalty : PhysicalPersonId → EventId → EventId → Prop
  actualPenaltyImposed : PhysicalPersonId → EventId → EventId → Prop

def JustPenaltyRequiredByCanon1381 (c : SacredCommunicationPenaltyResponseByCanon1381) : Prop :=
  PenalTriggerByCanon1381 c.facts ∧ c.reviewedGeneralPenaltyConditions c.facts.offender c.facts.delict

def JustPenaltyDutyFulfilledByCanon1381 (c : SacredCommunicationPenaltyResponseByCanon1381) : Prop :=
  JustPenaltyRequiredByCanon1381 c ∧ ∃ penalty,
    c.reviewedApplicableJustPenalty c.facts.offender c.facts.delict penalty ∧
    c.actualPenaltyImposed c.facts.offender c.facts.delict penalty

theorem canon1381_established_forbidden_sacred_communication_requires_just_penalty
    (c : SacredCommunicationPenaltyResponseByCanon1381)
    (offense : PenalTriggerByCanon1381 c.facts)
    (reviewed : c.reviewedGeneralPenaltyConditions c.facts.offender c.facts.delict) :
    JustPenaltyRequiredByCanon1381 c := ⟨offense, reviewed⟩

theorem canon1381_2021_known_permission_for_same_participation_excludes_offense
    (c : SacredCommunicationOffenseByCanon1381) (permitted : c.knownApplicablePermission c.offender c.act) :
    ¬ PenalTriggerByCanon1381 c :=
  fun offense => offense.2.2 permitted

structure OriginalOfficeUsurpationCaseByCanon1381p1 where
  offender : PhysicalPersonId
  delict : EventId
  usurpationAct : EventId
  office : OfficeId
  actualEcclesiasticalOffice : OfficeId → Prop
  actualOccupation : PhysicalPersonId → EventId → OfficeId → Prop
  reviewedIllegitimateOccupation : PhysicalPersonId → EventId → EventId → OfficeId → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  reviewedApplicableJustPenalty : PhysicalPersonId → EventId → EventId → Prop
  actualPenaltyImposed : PhysicalPersonId → EventId → EventId → Prop

def OriginalOfficeUsurpationOffenseByCanon1381p1 (c : OriginalOfficeUsurpationCaseByCanon1381p1) : Prop :=
  c.actualEcclesiasticalOffice c.office ∧ c.actualOccupation c.offender c.usurpationAct c.office ∧
  c.reviewedIllegitimateOccupation c.offender c.delict c.usurpationAct c.office

def OriginalJustPenaltyDutyByCanon1381p1 (c : OriginalOfficeUsurpationCaseByCanon1381p1) : Prop :=
  OriginalOfficeUsurpationOffenseByCanon1381p1 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict

def OriginalJustPenaltyDutyFulfilledByCanon1381p1 (c : OriginalOfficeUsurpationCaseByCanon1381p1) : Prop :=
  OriginalJustPenaltyDutyByCanon1381p1 c ∧ ∃ penalty,
    c.reviewedApplicableJustPenalty c.offender c.delict penalty ∧ c.actualPenaltyImposed c.offender c.delict penalty

theorem canon1381p1_1983_office_usurpation_requires_just_penalty
    (c : OriginalOfficeUsurpationCaseByCanon1381p1) (offense : OriginalOfficeUsurpationOffenseByCanon1381p1 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    OriginalJustPenaltyDutyByCanon1381p1 c := ⟨offense, reviewed⟩

theorem canon1381p1_1983_absent_actual_occupation_blocks_usurpation
    (c : OriginalOfficeUsurpationCaseByCanon1381p1)
    (notOccupied : ¬ c.actualOccupation c.offender c.usurpationAct c.office) :
    ¬ OriginalOfficeUsurpationOffenseByCanon1381p1 c :=
  fun offense => notOccupied offense.2.1

structure EcclesiasticalFunctionIdByCanon1381p2 where
  key : String
  deriving DecidableEq

/-- The historical text uses munus here. The reviewed function is the same
one previously held, effectively lost, and actually retained. -/
structure OriginalFunctionRetentionCaseByCanon1381p2 where
  offender : PhysicalPersonId
  delict : EventId
  function : EcclesiasticalFunctionIdByCanon1381p2
  lossEvent : EventId
  lossEffectiveAt : Instant
  retainedAt : Instant
  actualEcclesiasticalFunction : EcclesiasticalFunctionIdByCanon1381p2 → Prop
  actualPriorHolding : PhysicalPersonId → EcclesiasticalFunctionIdByCanon1381p2 → EventId → Prop
  effectiveDeprivation : PhysicalPersonId → EcclesiasticalFunctionIdByCanon1381p2 → EventId → Instant → Prop
  effectiveCessation : PhysicalPersonId → EcclesiasticalFunctionIdByCanon1381p2 → EventId → Instant → Prop
  actualRetention : PhysicalPersonId → EventId → EcclesiasticalFunctionIdByCanon1381p2 → Instant → Prop
  reviewedIllegitimateRetention : PhysicalPersonId → EventId → EcclesiasticalFunctionIdByCanon1381p2 → Instant → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → Prop
  reviewedApplicableJustPenalty : PhysicalPersonId → EventId → EventId → Prop
  actualPenaltyImposed : PhysicalPersonId → EventId → EventId → Prop

def OriginalUsurpationEquivalentByCanon1381p2 (c : OriginalFunctionRetentionCaseByCanon1381p2) : Prop :=
  c.actualEcclesiasticalFunction c.function ∧ c.actualPriorHolding c.offender c.function c.lossEvent ∧
  (c.effectiveDeprivation c.offender c.function c.lossEvent c.lossEffectiveAt ∨
    c.effectiveCessation c.offender c.function c.lossEvent c.lossEffectiveAt) ∧
  c.lossEffectiveAt.tick < c.retainedAt.tick ∧
  c.actualRetention c.offender c.delict c.function c.retainedAt ∧
  c.reviewedIllegitimateRetention c.offender c.delict c.function c.retainedAt

def OriginalJustPenaltyDutyByCanon1381p2 (c : OriginalFunctionRetentionCaseByCanon1381p2) : Prop :=
  OriginalUsurpationEquivalentByCanon1381p2 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict

def OriginalJustPenaltyDutyFulfilledByCanon1381p2 (c : OriginalFunctionRetentionCaseByCanon1381p2) : Prop :=
  OriginalJustPenaltyDutyByCanon1381p2 c ∧ ∃ penalty,
    c.reviewedApplicableJustPenalty c.offender c.delict penalty ∧ c.actualPenaltyImposed c.offender c.delict penalty

theorem canon1381p2_1983_illegitimate_retention_counts_as_usurpation
    (c : OriginalFunctionRetentionCaseByCanon1381p2) (retention : OriginalUsurpationEquivalentByCanon1381p2 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    OriginalJustPenaltyDutyByCanon1381p2 c := ⟨retention, reviewed⟩

theorem canon1381p2_1983_requires_retention_strictly_after_effective_loss
    (c : OriginalFunctionRetentionCaseByCanon1381p2) (retention : OriginalUsurpationEquivalentByCanon1381p2 c) :
    c.lossEffectiveAt.tick < c.retainedAt.tick :=
  retention.2.2.2.1

inductive OriginalEpiscopalConsecrationParticipantByCanon1382 where
  | consecratingBishop
  | consecratedRecipient
  deriving DecidableEq, Repr

structure OriginalEpiscopalConsecrationByCanon1382 where
  bishop : PhysicalPersonId
  recipient : PhysicalPersonId
  consecration : EventId
  bishopDelict : EventId
  recipientDelict : EventId
  reviewedConsecratingBishop : PhysicalPersonId → EventId → Prop
  actualEpiscopalConsecration : PhysicalPersonId → PhysicalPersonId → EventId → Prop
  reviewedAbsenceOfPontificalMandate : PhysicalPersonId → PhysicalPersonId → EventId → Prop
  knownApplicablePontificalMandate : PhysicalPersonId → PhysicalPersonId → EventId → Prop
  reviewedOriginalAutomaticPenaltyConditions :
    PhysicalPersonId → EventId → EventId → OriginalEpiscopalConsecrationParticipantByCanon1382 → Prop

def OriginalUnmandatedEpiscopalConsecrationByCanon1382 (c : OriginalEpiscopalConsecrationByCanon1382) : Prop :=
  c.bishop ≠ c.recipient ∧ c.reviewedConsecratingBishop c.bishop c.consecration ∧
  c.actualEpiscopalConsecration c.bishop c.recipient c.consecration ∧
  c.reviewedAbsenceOfPontificalMandate c.bishop c.recipient c.consecration ∧
  ¬ c.knownApplicablePontificalMandate c.bishop c.recipient c.consecration

def OriginalEpiscopalConsecrationParticipantIdentityByCanon1382
    (c : OriginalEpiscopalConsecrationByCanon1382) :
    OriginalEpiscopalConsecrationParticipantByCanon1382 → PhysicalPersonId × EventId
  | .consecratingBishop => (c.bishop, c.bishopDelict)
  | .consecratedRecipient => (c.recipient, c.recipientDelict)

def OriginalReservedExcommunicationByCanon1382 (c : OriginalEpiscopalConsecrationByCanon1382)
    (role : OriginalEpiscopalConsecrationParticipantByCanon1382) : Prop :=
  let (actor, delict) := OriginalEpiscopalConsecrationParticipantIdentityByCanon1382 c role
  OriginalUnmandatedEpiscopalConsecrationByCanon1382 c ∧
  c.reviewedOriginalAutomaticPenaltyConditions actor delict c.consecration role

theorem canon1382_1983_unmandated_episcopal_consecration_triggers_reserved_excommunication
    (c : OriginalEpiscopalConsecrationByCanon1382) (role : OriginalEpiscopalConsecrationParticipantByCanon1382)
    (offense : OriginalUnmandatedEpiscopalConsecrationByCanon1382 c)
    (reviewed : let (actor, delict) := OriginalEpiscopalConsecrationParticipantIdentityByCanon1382 c role
      c.reviewedOriginalAutomaticPenaltyConditions actor delict c.consecration role) :
    OriginalReservedExcommunicationByCanon1382 c role := by
  cases role <;> exact ⟨offense, reviewed⟩

theorem canon1382_1983_known_same_mandate_excludes_local_automatic_route
    (c : OriginalEpiscopalConsecrationByCanon1382) (role : OriginalEpiscopalConsecrationParticipantByCanon1382)
    (mandate : c.knownApplicablePontificalMandate c.bishop c.recipient c.consecration) :
    ¬ OriginalReservedExcommunicationByCanon1382 c role := by
  cases role <;> exact fun incurrence => incurrence.1.2.2.2.2 mandate

/-- The 1999 decision directly addresses original c.1367. For revised
c.1382 §1, the Guide section 125 applies the same broader reading.
Case-specific application of that construction is independently reviewed. -/
structure RevisedConsecratedSpeciesCaseByCanon1382p1 where
  offender : PhysicalPersonId
  delict : EventId
  act : EventId
  species : ConsecratedSpeciesIdByCanon1367
  actualConsecratedSpecies : ConsecratedSpeciesIdByCanon1367 → Prop
  actualDiscarding : PhysicalPersonId → EventId → ConsecratedSpeciesIdByCanon1367 → Prop
  reviewedBroaderAbicereScope : PhysicalPersonId → EventId → Prop
  actualVoluntaryAndGraveContempt : PhysicalPersonId → EventId → ConsecratedSpeciesIdByCanon1367 → Prop
  actualRemoval : PhysicalPersonId → EventId → ConsecratedSpeciesIdByCanon1367 → Prop
  actualRetention : PhysicalPersonId → EventId → ConsecratedSpeciesIdByCanon1367 → Prop
  actualSacrilegiousPurpose : PhysicalPersonId → EventId → ConsecratedSpeciesIdByCanon1367 → Prop
  reviewedGeneralPenaltyConditions : PhysicalPersonId → EventId → EventId → Prop
  reviewedAutomaticPenaltyConditions : PhysicalPersonId → EventId → EventId → Prop

def RevisedAbicereScopeByCanon1382p1 (c : RevisedConsecratedSpeciesCaseByCanon1382p1) : Prop :=
  c.actualDiscarding c.offender c.act c.species ∨
  (c.reviewedBroaderAbicereScope c.offender c.act ∧ c.actualVoluntaryAndGraveContempt c.offender c.act c.species)

def ReservedSpeciesOffenseByCanon1382p1 (c : RevisedConsecratedSpeciesCaseByCanon1382p1) : Prop :=
  c.actualConsecratedSpecies c.species ∧
  (RevisedAbicereScopeByCanon1382p1 c ∨
    ((c.actualRemoval c.offender c.act c.species ∨ c.actualRetention c.offender c.act c.species) ∧
      c.actualSacrilegiousPurpose c.offender c.act c.species))

def RevisedReservedExcommunicationByCanon1382p1 (c : RevisedConsecratedSpeciesCaseByCanon1382p1) : Prop :=
  ReservedSpeciesOffenseByCanon1382p1 c ∧ c.reviewedGeneralPenaltyConditions c.offender c.delict c.act ∧
  c.reviewedAutomaticPenaltyConditions c.offender c.delict c.act

theorem canon1382p1_sacrilegious_disposition_incur_reserved_excommunication
    (c : RevisedConsecratedSpeciesCaseByCanon1382p1) (offense : ReservedSpeciesOffenseByCanon1382p1 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict c.act)
    (automatic : c.reviewedAutomaticPenaltyConditions c.offender c.delict c.act) :
    RevisedReservedExcommunicationByCanon1382p1 c := ⟨offense, reviewed, automatic⟩

structure RevisedSpeciesAdditionalPenaltyByCanon1382p1 where
  facts : RevisedConsecratedSpeciesCaseByCanon1382p1
  offenderIsCleric : PhysicalPersonId → Prop
  reservedPenalty : EventId
  additionalPenalty : EventId
  additionalKind : SupplementalSpeciesPenaltyKindByCanon1367
  reviewedApplicableAdditionalPenalty :
    PhysicalPersonId → EventId → EventId → SupplementalSpeciesPenaltyKindByCanon1367 → Prop
  actualAdditionalPenaltyImposed :
    PhysicalPersonId → EventId → EventId → SupplementalSpeciesPenaltyKindByCanon1367 → Prop

/-- Actual automatic incurrence is a separate outcome. Conditions for an
additional penalty, including the interaction with an exemption from the
automatic penalty, are covered by the independently reviewed candidate. -/
def RevisedClericAdditionalPenaltyPermittedByCanon1382p1 (c : RevisedSpeciesAdditionalPenaltyByCanon1382p1) : Prop :=
  ReservedSpeciesOffenseByCanon1382p1 c.facts ∧
  c.facts.reviewedGeneralPenaltyConditions c.facts.offender c.facts.delict c.facts.act ∧
  c.offenderIsCleric c.facts.offender ∧ c.additionalPenalty ≠ c.reservedPenalty ∧
  c.reviewedApplicableAdditionalPenalty c.facts.offender c.facts.delict c.additionalPenalty c.additionalKind

def RevisedClericAdditionalPenaltyActuallyImposedByCanon1382p1
    (c : RevisedSpeciesAdditionalPenaltyByCanon1382p1) : Prop :=
  RevisedClericAdditionalPenaltyPermittedByCanon1382p1 c ∧
  c.actualAdditionalPenaltyImposed c.facts.offender c.facts.delict c.additionalPenalty c.additionalKind

theorem canon1382p1_2021_reviewed_distinct_clerical_addition_is_permitted
    (c : RevisedSpeciesAdditionalPenaltyByCanon1382p1) (offense : ReservedSpeciesOffenseByCanon1382p1 c.facts)
    (reviewed : c.facts.reviewedGeneralPenaltyConditions c.facts.offender c.facts.delict c.facts.act)
    (cleric : c.offenderIsCleric c.facts.offender) (distinct : c.additionalPenalty ≠ c.reservedPenalty)
    (candidate : c.reviewedApplicableAdditionalPenalty c.facts.offender c.facts.delict c.additionalPenalty c.additionalKind) :
    RevisedClericAdditionalPenaltyPermittedByCanon1382p1 c :=
  ⟨offense, reviewed, cleric, distinct, candidate⟩

structure OriginalOrdinationByCanon1383 where
  ordainingBishop : Bool
  otherBishopsSubject : Bool
  lawfulDimissorialLettersAbsent : Bool
  canon1015ViolationReviewed : Bool
  receivedOrdination : Bool

inductive OriginalCanon1383Consequence where
  | oneYearOrdinationProhibition | suspensionFromReceivedOrder
  deriving DecidableEq

inductive OriginalPenaltyByCanon1383
    (c : OriginalOrdinationByCanon1383) : OriginalCanon1383Consequence → Prop where
  | bishopProhibition : c.ordainingBishop = true →
      c.otherBishopsSubject = true → c.lawfulDimissorialLettersAbsent = true →
      c.canon1015ViolationReviewed = true →
      OriginalPenaltyByCanon1383 c .oneYearOrdinationProhibition
  | recipientSuspension : c.receivedOrdination = true →
      c.otherBishopsSubject = true →
      c.lawfulDimissorialLettersAbsent = true →
      c.canon1015ViolationReviewed = true →
      OriginalPenaltyByCanon1383 c .suspensionFromReceivedOrder

theorem canon1383_1983_unlettered_ordination_has_distinct_bishop_and_recipient_effects
    (c : OriginalOrdinationByCanon1383)
    (bishop : c.ordainingBishop = true)
    (otherSubject : c.otherBishopsSubject = true)
    (noLetters : c.lawfulDimissorialLettersAbsent = true)
    (reviewed : c.canon1015ViolationReviewed = true)
    (received : c.receivedOrdination = true) :
    OriginalPenaltyByCanon1383 c .oneYearOrdinationProhibition ∧
      OriginalPenaltyByCanon1383 c .suspensionFromReceivedOrder :=
  ⟨.bishopProhibition bishop otherSubject noLetters reviewed,
    .recipientSuspension received otherSubject noLetters reviewed⟩

theorem canon1383_1983_bishop_has_one_year_prohibition
    (c : OriginalOrdinationByCanon1383)
    (bishop : c.ordainingBishop = true)
    (otherSubject : c.otherBishopsSubject = true)
    (noLetters : c.lawfulDimissorialLettersAbsent = true)
    (reviewed : c.canon1015ViolationReviewed = true) :
    OriginalPenaltyByCanon1383 c .oneYearOrdinationProhibition :=
  .bishopProhibition bishop otherSubject noLetters reviewed

theorem canon1383_1983_recipient_has_automatic_received_order_suspension
    (c : OriginalOrdinationByCanon1383)
    (received : c.receivedOrdination = true)
    (otherSubject : c.otherBishopsSubject = true)
    (noLetters : c.lawfulDimissorialLettersAbsent = true)
    (reviewed : c.canon1015ViolationReviewed = true) :
    OriginalPenaltyByCanon1383 c .suspensionFromReceivedOrder :=
  .recipientSuspension received otherSubject noLetters reviewed

structure OriginalIllicitMinistryByCanon1384 where
  outsideCanons1378To1383 : Bool
  priestlyOrSacredMinistryIllicitlyExercised : Bool

inductive OriginalJustPenaltyPermittedByCanon1384
    (c : OriginalIllicitMinistryByCanon1384) : Prop where
  | established : c.outsideCanons1378To1383 = true →
      c.priestlyOrSacredMinistryIllicitlyExercised = true →
      OriginalJustPenaltyPermittedByCanon1384 c

theorem canon1384_1983_other_illicit_sacred_ministry_permits_just_penalty
    (c : OriginalIllicitMinistryByCanon1384)
    (outside : c.outsideCanons1378To1383 = true)
    (illicit : c.priestlyOrSacredMinistryIllicitlyExercised = true) :
    OriginalJustPenaltyPermittedByCanon1384 c := .established outside illicit

structure OriginalMassStipendProfitByCanon1385 where
  illegitimateProfitFromMassStipend : Bool

inductive OriginalCensureOrJustPenaltyDutyByCanon1385
    (c : OriginalMassStipendProfitByCanon1385) : Prop where
  | established : c.illegitimateProfitFromMassStipend = true →
      OriginalCensureOrJustPenaltyDutyByCanon1385 c

theorem canon1385_1983_illegitimate_mass_stipend_profit_requires_censure_or_just_penalty
    (c : OriginalMassStipendProfitByCanon1385)
    (profit : c.illegitimateProfitFromMassStipend = true) :
    OriginalCensureOrJustPenaltyDutyByCanon1385 c := .established profit

/-! Direct historical mathematical content for the original 1983 cc.1390–1395.
These theorems characterize the clause triggers from the stated fact model;
they do not decide whether any facts are established or whether a penalty is
applicable in a particular case. -/
theorem canon1390p1_1983_trigger_exactly_false_confessor_report
    (c : CalumniousReportByCanon1390) :
    ConfessorFalseReportByCanon1390p1 c ↔ c.falselyDenouncesConfessorForCanon1385 = true := Iff.rfl

theorem canon1390p2_1983_other_calumny_exactly_report_or_unlawful_good_name_injury
    (c : CalumniousReportByCanon1390) :
    OtherCalumnyByCanon1390p2 c ↔
      (c.otherCalumniousReportToEcclesialSuperior = true \/ c.unlawfullyInjuresAnotherGoodName = true) := Iff.rfl

theorem canon1390p3_1983_satisfaction_requirement_is_independent_input
    (c : CalumniousReportByCanon1390) :
    SatisfactionRequiredByCanon1390p3 c ↔ c.fittingSatisfactionRequired = true := Iff.rfl

theorem canon1391_1983_public_document_offense_requires_public_document_and_listed_act
    (c : EcclesiasticalDocumentOffenseByCanon1391) :
    DocumentOffenseByCanon1391i1 c ↔
      (c.publicEcclesiasticalDocument = true /\
        (c.falsifiesDocument = true \/ c.altersDocument = true \/
          c.destroysOrConcealsDocument = true \/ c.usesFalseOrAlteredDocument = true)) := Iff.rfl

theorem canon1391i2_1983_false_document_route_requires_ecclesiastical_matter
    (c : EcclesiasticalDocumentOffenseByCanon1391) :
    FalseDocumentInEcclesiasticalMatterByCanon1391i2 c ↔
      (c.usesFalseOrAlteredDocument = true /\ c.matterIsEcclesiastical = true) := Iff.rfl

theorem canon1391i3_1983_false_assertion_route_requires_public_ecclesial_document
    (c : EcclesiasticalDocumentOffenseByCanon1391) :
    FalseAssertionInPublicEcclesialDocumentByCanon1391i3 c ↔
      (c.publicEcclesiasticalDocument = true /\ c.assertsFalsehoodInDocument = true) := Iff.rfl

theorem canon1392_1983_abandonment_trigger_requires_all_status_intent_and_six_month_conditions
    (c : ClericalMinistryAbandonmentByCanon1392) :
    PenalTriggerByCanon1392 c ↔
      (c.actorIsCleric = true /\ c.ministryVoluntarilyAndIllicitlyAbandoned = true /\
        c.continuousMonthsAbandoned >= 6 /\ c.intentToWithdrawFromCompetentAuthority = true) := Iff.rfl

theorem canon1393_1983_economic_offense_routes_preserve_distinct_activity_and_harm_conditions
    (c : EcclesialEconomicOffenseByCanon1393) :
    (CommerceOffenseByCanon1393p1 c /\ EconomicOffenseByCanon1393p2 c) ↔
      (c.actorIsClericOrReligious = true /\ c.prohibitedCommerceOrNegotiation = true /\
        c.economicOffenseOrGraveViolationOfCanon285p4 = true) := by
  constructor
  · rintro ⟨⟨status, commerce⟩, ⟨_, offense⟩⟩
    exact ⟨status, commerce, offense⟩
  · rintro ⟨status, commerce, offense⟩
    exact ⟨⟨status, commerce⟩, ⟨status, offense⟩⟩

theorem canon1394p1_1983_clerical_attempt_requires_status_attempt_and_reviewed_effects
    (c : AttemptedMarriageByCanon1394) :
    ClericalAttemptedMarriageByCanon1394p1 c ↔
      (c.actorIsCleric = true /\ c.attemptsMarriageEvenCivilly = true /\
        c.canon194And694EffectsReviewed = true) := Iff.rfl

theorem canon1394p2_1983_nonclerical_perpetual_religious_route_keeps_status_distinct
    (c : AttemptedMarriageByCanon1394) :
    NonclericalPerpetualReligiousAttemptByCanon1394p2 c ↔
      (c.actorIsReligiousWithPerpetualVowsButNotCleric = true /\
        c.attemptsMarriageEvenCivilly = true /\ c.canon194And694EffectsReviewed = true) := Iff.rfl

theorem canon1395p1_1983_suspension_trigger_requires_clerical_status_and_specified_conduct
    (c : ClericalSexualOffenseByCanon1395) :
    SuspensionRequiredByCanon1395p1 c ↔
      (c.actorIsCleric = true /\
        (c.concubinage = true \/ (c.otherExternalSixthCommandmentOffense = true /\ c.scandal = true))) := Iff.rfl

theorem canon1395p2_1983_public_offense_route_requires_clerical_status
    (c : ClericalSexualOffenseByCanon1395) :
    JustPenaltyRequiredByCanon1395p2 c ↔
      (c.actorIsCleric = true /\ c.otherExternalSixthCommandmentOffense = true /\
        c.offensePubliclyCommitted = true) := Iff.rfl

theorem canon1395p3_1983_coercion_threat_or_abuse_route_requires_clerical_status
    (c : ClericalSexualOffenseByCanon1395) :
    JustPenaltyRequiredByCanon1395p3 c ↔
      (c.actorIsCleric = true /\ c.coercionThreatOrAbuseOfAuthority = true) := Iff.rfl

/-! The final original Book VI provisions state conditional penalty duties.
These obligation propositions are derived from explicit offense/status inputs;
they do not take a supplied response or penalty-selection rule as evidence. -/
inductive OriginalJustPenaltyDutyByCanon1396 (c : ResidenceViolationByCanon1396) : Prop where
  | graveResidenceViolation : c.boundByReasonOfEcclesiasticalOffice ->
      c.graveViolationEstablished -> OriginalJustPenaltyDutyByCanon1396 c

theorem canon1396_1983_grave_official_residence_violation_generates_penalty_duty
    (c : ResidenceViolationByCanon1396)
    (bound : c.boundByReasonOfEcclesiasticalOffice)
    (grave : c.graveViolationEstablished) : OriginalJustPenaltyDutyByCanon1396 c :=
  .graveResidenceViolation bound grave

inductive OriginalViolencePenaltyDutyByCanon1397 (c : Canon1397ViolentOffenseAssessment) : Prop where
  | establishedViolence : c.offenseUnderCanon1397Established -> OriginalViolencePenaltyDutyByCanon1397 c

inductive OriginalProtectedVictimPenaltyDutyByCanon1397 (c : Canon1397ViolentOffenseAssessment) : Prop where
  | graveProtectedVictim : c.offenseUnderCanon1397Established -> c.homicideEstablished ->
      c.victimAmongCanon1370ProtectedPersons -> OriginalProtectedVictimPenaltyDutyByCanon1397 c

inductive OriginalClericalDismissalDutyByCanon1397 (c : Canon1397ViolentOffenseAssessment) : Prop where
  | graveClericalCase : c.offenseUnderCanon1397Established -> c.offenderIsCleric ->
      c.caseGraveEnoughForClericalDismissal -> OriginalClericalDismissalDutyByCanon1397 c

theorem canon1397_1983_established_violence_generates_penalty_duty
    (c : Canon1397ViolentOffenseAssessment) (offense : c.offenseUnderCanon1397Established) :
    OriginalViolencePenaltyDutyByCanon1397 c := .establishedViolence offense

theorem canon1397_1983_homicide_against_protected_person_generates_cross_referenced_penalty_duty
    (c : Canon1397ViolentOffenseAssessment) (offense : c.offenseUnderCanon1397Established)
    (homicide : c.homicideEstablished) (victim : c.victimAmongCanon1370ProtectedPersons) :
    OriginalProtectedVictimPenaltyDutyByCanon1397 c := .graveProtectedVictim offense homicide victim

theorem canon1397_1983_grave_clerical_offense_generates_dismissal_duty
    (c : Canon1397ViolentOffenseAssessment) (offense : c.offenseUnderCanon1397Established)
    (cleric : c.offenderIsCleric) (grave : c.caseGraveEnoughForClericalDismissal) :
    OriginalClericalDismissalDutyByCanon1397 c := .graveClericalCase offense cleric grave

inductive OriginalProtectedPersonPenaltyDutyByCanon1398p1
    (c : ProtectedPersonOffenseByCanon1398) : Prop where
  | establishedOffense : Canon1398p1PenaltyRoute c -> OriginalProtectedPersonPenaltyDutyByCanon1398p1 c

inductive OriginalAdditionalPenaltyDutyByCanon1398p2
    (c : ProtectedPersonOffenseByCanon1398) : Prop where
  | graveExtendedCase : Canon1398p2ExtendedPenaltyRoute c -> OriginalAdditionalPenaltyDutyByCanon1398p2 c

theorem canon1398_1983_protected_person_offense_generates_penalty_duty
    (c : ProtectedPersonOffenseByCanon1398) (route : Canon1398p1PenaltyRoute c) :
    OriginalProtectedPersonPenaltyDutyByCanon1398p1 c := .establishedOffense route

theorem canon1398_1983_grave_extended_case_generates_additional_penalty_duty
    (c : ProtectedPersonOffenseByCanon1398) (route : Canon1398p2ExtendedPenaltyRoute c) :
    OriginalAdditionalPenaltyDutyByCanon1398p2 c := .graveExtendedCase route

/-! Revised cc.1372–1382: exact trigger characterizations for each distinct
offense route. They expose the modeled source conditions without deciding
whether a real act, imputability, or applicable penalty has been established. -/
theorem canon1372_main_revised_trigger_is_either_interference_route
    (c : EcclesialLibertyInterferenceByCanon1372) :
    (MinistryOrSacredUseInterferenceByCanon1372p1i1 c ∨ ElectionInterferenceByCanon1372p1i2 c) ↔
      (MinistryPowerOrLawfulUseImpedimentByCanon1372p1i1 c ∨
       SubsequentMinistryOrPowerIntimidationByCanon1372p1i1 c ∨
       ElectionFreedomImpedimentByCanon1372p1i2 c ∨ ElectionParticipantIntimidationByCanon1372p1i2 c) := by
  simp [MinistryOrSacredUseInterferenceByCanon1372p1i1,
    ElectionInterferenceByCanon1372p1i2, or_assoc]

theorem canon1372p1i1_revised_trigger_is_ministry_impediment_or_intimidation
    (c : EcclesialLibertyInterferenceByCanon1372) :
    MinistryOrSacredUseInterferenceByCanon1372p1i1 c ↔
      (MinistryPowerOrLawfulUseImpedimentByCanon1372p1i1 c ∨
       SubsequentMinistryOrPowerIntimidationByCanon1372p1i1 c) := Iff.rfl

theorem canon1372p1i1_2021_ministry_or_use_interference_requires_listed_penalty
    (c : EcclesialLibertyInterferenceByCanon1372)
    (interference : MinistryOrSacredUseInterferenceByCanon1372p1i1 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    RevisedLibertyInterferencePenaltyDutyByCanon1372 c :=
  canon1372_2021_listed_interference_requires_penalty c (Or.inl interference) reviewed

theorem canon1372p1i1_intimidation_requires_subsequent_actual_exercise
    (c : EcclesialLibertyInterferenceByCanon1372)
    (notSubsequent : ¬ c.ministryOrUseReview.exerciseAt.tick < c.ministryOrUseReview.intimidationAt.tick) :
    ¬ SubsequentMinistryOrPowerIntimidationByCanon1372p1i1 c :=
  fun intimidation => notSubsequent intimidation.2.2

theorem canon1372p1i2_revised_trigger_is_election_impediment_or_intimidation
    (c : EcclesialLibertyInterferenceByCanon1372) :
    ElectionInterferenceByCanon1372p1i2 c ↔
      (ElectionFreedomImpedimentByCanon1372p1i2 c ∨ ElectionParticipantIntimidationByCanon1372p1i2 c) := Iff.rfl

theorem canon1372p1i2_2021_election_interference_requires_listed_penalty
    (c : EcclesialLibertyInterferenceByCanon1372)
    (interference : ElectionInterferenceByCanon1372p1i2 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    RevisedLibertyInterferencePenaltyDutyByCanon1372 c :=
  canon1372_2021_listed_interference_requires_penalty c (Or.inr interference) reviewed

theorem canon1373_revised_trigger_is_public_hostility_or_disobedience
    (c : PublicIncitementByCanon1373) :
    PenalTriggerByCanon1373 c ↔
      RevisedPublicHostilityIncitementByCanon1373 c ∨ RevisedDisobedienceProvocationByCanon1373 c := Iff.rfl

theorem canon1374_revised_trigger_is_joining_or_promotion_or_direction
    (c : AntiChurchAssociationByCanon1374) :
    PenalTriggerByCanon1374 c ↔
      RevisedAssociationMembershipOffenseByCanon1374 c ∨ RevisedAssociationPromotionOrDirectionOffenseByCanon1374 c := Iff.rfl

theorem canon1375p1_revised_trigger_is_illegitimate_office_usurpation
    (c : EcclesiasticalOfficeUsurpationByCanon1375) :
    PenalTriggerByCanon1375p1 c ↔
      c.actualEcclesiasticalOffice c.office ∧ c.actualOccupationOfOffice c.offender c.delict c.office ∧
        c.reviewedIllegitimateOccupation c.offender c.delict c.office := Iff.rfl

theorem canon1375p2_revised_trigger_is_illegal_retention_after_deprivation_or_cessation
    (c : EcclesiasticalOfficeUsurpationByCanon1375) :
    EquivalentUsurpationByCanon1375p2 c ↔
      (c.actualEcclesiasticalOffice c.office ∧
       c.retentionReview.actualPriorHoldingOfSameOffice c.offender c.office c.retentionReview.lossEvent ∧
       (c.retentionReview.effectiveDeprivationOfOffice c.offender c.office c.retentionReview.lossEvent c.retentionReview.lossEffectiveAt ∨
        c.retentionReview.effectiveCessationOfOffice c.offender c.office c.retentionReview.lossEvent c.retentionReview.lossEffectiveAt) ∧
       c.retentionReview.lossEffectiveAt.tick < c.retentionReview.retentionAt.tick ∧
       c.retentionReview.actualRetentionOfOffice c.offender c.delict c.office c.retentionReview.retentionAt ∧
       c.retentionReview.reviewedIllegitimateRetention c.offender c.delict c.office c.retentionReview.retentionAt) := Iff.rfl

theorem canon1376p1_revised_trigger_selects_appropriation_or_unauthorized_administration
    (c : EcclesiasticalGoodsOffenseByCanon1376) :
    (GoodsAppropriationOffenseByCanon1376p1i1 c \/
      UnauthorizedGoodsAdministrationByCanon1376p1i2 c) ↔
      ((GoodsSubtractionOffenseByCanon1376p1i1 c ∨ GoodsProceedsReceiptObstructionByCanon1376p1i1 c) ∨
       (c.actualEcclesiasticalGoods c.goods ∧
        (c.actualAlienationOfGoods c.offender c.delict c.administrationAct c.goods ∨
         c.actualAdministrationActOnGoods c.offender c.delict c.administrationAct c.goods) ∧
        UnmetGoodsAdministrationRequirementByCanon1376p1i2 c)) := Iff.rfl

theorem canon1376p1i1_revised_appropriation_trigger_is_subtraction_or_obstruction
    (c : EcclesiasticalGoodsOffenseByCanon1376) :
    GoodsAppropriationOffenseByCanon1376p1i1 c ↔
      (GoodsSubtractionOffenseByCanon1376p1i1 c ∨ GoodsProceedsReceiptObstructionByCanon1376p1i1 c) := Iff.rfl

theorem canon1376p1i2_revised_administration_trigger_requires_act_and_missing_validity_or_liceity_requirement
    (c : EcclesiasticalGoodsOffenseByCanon1376) :
    UnauthorizedGoodsAdministrationByCanon1376p1i2 c ↔
      (c.actualEcclesiasticalGoods c.goods ∧
       (c.actualAlienationOfGoods c.offender c.delict c.administrationAct c.goods ∨
        c.actualAdministrationActOnGoods c.offender c.delict c.administrationAct c.goods) ∧
       UnmetGoodsAdministrationRequirementByCanon1376p1i2 c) := Iff.rfl

theorem canon1376p2_revised_trigger_is_grave_fault_or_grave_negligence
    (c : EcclesiasticalGoodsOffenseByCanon1376) :
    (GraveFaultGoodsOffenseByCanon1376p2i1 c \/ GraveNegligenceGoodsOffenseByCanon1376p2i2 c) ↔
      ((UnauthorizedGoodsAdministrationByCanon1376p1i2 c ∧ GravePersonalCulpaForActualOmissionByCanon1376p2i1 c ∧
        ¬ c.reviewedDeliberateGoodsOffense c.offender c.delict) ∨ GraveNegligenceGoodsOffenseByCanon1376p2i2 c) := Iff.rfl

theorem canon1376p2i1_revised_grave_fault_requires_unauthorized_act_and_grave_culpability
    (c : EcclesiasticalGoodsOffenseByCanon1376) :
    GraveFaultGoodsOffenseByCanon1376p2i1 c ↔
      (UnauthorizedGoodsAdministrationByCanon1376p1i2 c ∧ GravePersonalCulpaForActualOmissionByCanon1376p2i1 c ∧
       ¬ c.reviewedDeliberateGoodsOffense c.offender c.delict) := Iff.rfl

theorem canon1376p2i2_revised_grave_negligence_is_separate_route
    (c : EcclesiasticalGoodsOffenseByCanon1376) :
    GraveNegligenceGoodsOffenseByCanon1376p2i2 c ↔
      (c.actualEcclesiasticalGoods c.goods ∧ c.actualAdministrativeResponsibilityForGoods c.offender c.delict c.goods ∧
       c.actualNegligentAdministrationConduct c.offender c.delict c.goods ∧
       c.reviewedOtherwiseGraveAdministrationNegligence c.offender c.delict c.goods ∧
       ¬ GraveFaultGoodsOffenseByCanon1376p2i1 c ∧ ¬ c.reviewedDeliberateGoodsOffense c.offender c.delict) := Iff.rfl

theorem canon1377p1_revised_trigger_requires_office_intent_and_offer_or_acceptance
    (c : EcclesialBriberyByCanon1377) :
    (BriberyOfferTriggerByCanon1377p1 c ∨ BriberyAcceptanceTriggerByCanon1377p1 c) ↔
      (BriberyOfferTriggerByCanon1377p1 c ∨ (BriberyOfferTriggerByCanon1377p1 c ∧
       c.actualAcceptanceOfIllicitGiftOrPromise c.recipient c.passiveDelict c.giver c.transaction c.benefit
        c.benefitForm c.requestedAct c.requestedConduct)) := Iff.rfl

theorem canon1377p2_revised_trigger_is_excess_charge_or_personal_benefit
    (c : EcclesialExcessChargeByCanon1377p2) :
    ExcessChargeTriggerByCanon1377p2 c ↔
      (c.actualExerciseOfOfficeOrFunction c.offender c.exerciseActivity c.officeOrFunction ∧
       c.actualIllegitimateDemandWithinExercise c.offender c.delict c.exerciseActivity c.officeOrFunction c.demand c.requestedFrom ∧
       (ExcessOfferingDemandByCanon1377p2 c ∨ AdditionalSumDemandByCanon1377p2 c ∨ PersonalBenefitDemandByCanon1377p2 c)) := Iff.rfl

theorem canon1378p1_revised_abuse_trigger_excludes_cases_already_provided_for
    (c : EcclesiasticalAbuseByCanon1378p1)
    (provided : c.knownCaseAlreadyProvidedFor c.offender c.delict c.conduct) :
    ¬ AbuseTriggerByCanon1378p1 c := fun trigger => trigger.2.2.2 provided

theorem canon1378p2_revised_negligent_route_requires_culpability_illicitness_and_harm_or_scandal
    (c : NegligentEcclesiasticalAbuseByCanon1378p2)
    (trigger : NegligentAbuseTriggerByCanon1378p2 c) :
    c.reviewedConductIllegitimate c.offender c.delict c.conduct ∧
    c.reviewedConductThroughCulpableNegligence c.offender c.delict c.conduct ∧
    (NegligentAbuseHarmToAnotherByCanon1378p2 c ∨ NegligentAbuseScandalByCanon1378p2 c) :=
  trigger.2.2

theorem canon1382p2_revised_route_is_sacrilegious_bread_or_wine_consecration
    (c : SacredSpeciesOffenseByCanon1382) :
    SacrilegiousConsecrationByCanon1382p2 c ↔
      (c.sacrilegiousConsecrationOfBread = true \/
       c.sacrilegiousConsecrationOfWine = true) := Iff.rfl


/-! Revised Book VI: the following directives derive legal consequences from
separate conduct, proof, imputability, and exemption findings.  The historical
`PenaltyResponse` records above remain as uncredited correspondence data; a
field saying that a penalty was imposed is never a premise below. -/
structure RevisedPenalCase where
  assessment : OffenseAssessment
  exemptionEstablished : Prop
  mitigatingGroundEstablished : Prop
  aggravatingGroundEstablished : Prop

def RevisedPunishableCase (c : RevisedPenalCase) : Prop :=
  AdjudicativePunishmentScreenByCanon1321p2 c.assessment ∧ ¬ c.exemptionEstablished

def RevisedAutomaticPenaltyEligible (c : RevisedPenalCase) : Prop :=
  RevisedPunishableCase c ∧ ¬ c.mitigatingGroundEstablished

inductive RevisedPenaltySanction where
  | excommunication | interdict | suspension | censure | prohibition
  | deprivation | dismissal | canon1336 | justPenalty | satisfaction
  deriving DecidableEq, Repr

inductive RevisedPenaltyDisposition where
  | automatic | obligatory | permitted
  deriving DecidableEq, Repr

structure RevisedPenaltyDirective where
  sanction : RevisedPenaltySanction
  disposition : RevisedPenaltyDisposition
  reservedToApostolicSee : Bool := false
  requiresCompetentImposition : Bool := false
  deriving DecidableEq, Repr

def reservedAutomaticExcommunication : RevisedPenaltyDirective :=
  ⟨.excommunication, .automatic, true, false⟩

def ordinaryAutomatic (sanction : RevisedPenaltySanction) : RevisedPenaltyDirective :=
  ⟨sanction, .automatic, false, false⟩

def obligatoryFerendae (sanction : RevisedPenaltySanction) : RevisedPenaltyDirective :=
  ⟨sanction, .obligatory, false, true⟩

def permittedFerendae (sanction : RevisedPenaltySanction) : RevisedPenaltyDirective :=
  ⟨sanction, .permitted, false, true⟩

def Canon1384Directive (f : ReservedAbsolutionOffenseByCanon1384)
    (c : RevisedPenalCase) (d : RevisedPenaltyDirective) : Prop :=
  PenalTriggerByCanon1384 f ∧ RevisedAutomaticPenaltyEligible c ∧
    d = reservedAutomaticExcommunication

theorem canon1384_2021_reviewed_c977_violation_creates_reserved_automatic_route
    (f : ReservedAbsolutionOffenseByCanon1384) (c : RevisedPenalCase)
    (offense : PenalTriggerByCanon1384 f)
    (eligible : RevisedAutomaticPenaltyEligible c) :
    Canon1384Directive f c reservedAutomaticExcommunication :=
  ⟨offense, eligible, rfl⟩

theorem canon1384_2021_mitigation_blocks_automatic_route
    (f : ReservedAbsolutionOffenseByCanon1384) (c : RevisedPenalCase)
    (mitigation : c.mitigatingGroundEstablished) :
    ¬ Canon1384Directive f c reservedAutomaticExcommunication := by
  intro route
  exact route.2.1.2 mitigation

inductive Canon1385PenaltyChoice where
  | suspension | prohibition | deprivation | dismissal
  deriving DecidableEq, Repr

def Canon1385ChoiceAdmissible (choice : Canon1385PenaltyChoice)
    (graveCase : Prop) : Prop :=
  choice ≠ .dismissal ∨ graveCase

def Canon1385Directive (f : ConfessionalSolicitationByCanon1385)
    (c : RevisedPenalCase) (graveCase : Prop)
    (choice : Canon1385PenaltyChoice) : Prop :=
  PenalTriggerByCanon1385 f ∧ RevisedPunishableCase c ∧
    Canon1385ChoiceAdmissible choice graveCase

def Canon1385GraveDismissalDuty (f : ConfessionalSolicitationByCanon1385)
    (c : RevisedPenalCase) (graveCase : Prop) : Prop :=
  PenalTriggerByCanon1385 f ∧ RevisedPunishableCase c ∧ graveCase

theorem canon1385_2021_solicitation_admits_gravity_selected_penalty
    (f : ConfessionalSolicitationByCanon1385) (c : RevisedPenalCase)
    (graveCase : Prop) (choice : Canon1385PenaltyChoice)
    (offense : PenalTriggerByCanon1385 f)
    (punishable : RevisedPunishableCase c)
    (admissible : Canon1385ChoiceAdmissible choice graveCase) :
    Canon1385Directive f c graveCase choice :=
  ⟨offense, punishable, admissible⟩

theorem canon1385_2021_dismissal_requires_grave_case
    (f : ConfessionalSolicitationByCanon1385) (c : RevisedPenalCase)
    (graveCase : Prop)
    (route : Canon1385Directive f c graveCase .dismissal) : graveCase := by
  rcases route.2.2 with h | h
  · exact False.elim (h rfl)
  · exact h

theorem canon1385_2021_graver_case_requires_dismissal
    (f : ConfessionalSolicitationByCanon1385) (c : RevisedPenalCase)
    (offense : PenalTriggerByCanon1385 f)
    (punishable : RevisedPunishableCase c)
    (grave : Prop) (graveEstablished : grave) :
    Canon1385GraveDismissalDuty f c grave :=
  ⟨offense, punishable, graveEstablished⟩

def Canon1386p1DirectDirective (f : ConfessionalSealOffenseByCanon1386)
    (c : RevisedPenalCase) (d : RevisedPenaltyDirective) : Prop :=
  DirectSealViolationByCanon1386p1 f ∧ RevisedAutomaticPenaltyEligible c ∧
    d = reservedAutomaticExcommunication

def Canon1386p1IndirectDirective (f : ConfessionalSealOffenseByCanon1386)
    (c : RevisedPenalCase) (d : RevisedPenaltyDirective) : Prop :=
  IndirectSealViolationByCanon1386p1 f ∧ RevisedPunishableCase c ∧
    d = obligatoryFerendae .justPenalty

theorem canon1386p1_2021_direct_breach_has_reserved_automatic_route
    (f : ConfessionalSealOffenseByCanon1386) (c : RevisedPenalCase)
    (direct : DirectSealViolationByCanon1386p1 f)
    (eligible : RevisedAutomaticPenaltyEligible c) :
    Canon1386p1DirectDirective f c reservedAutomaticExcommunication :=
  ⟨direct, eligible, rfl⟩

theorem canon1386p1_2021_indirect_breach_has_gravity_based_ferendae_route
    (f : ConfessionalSealOffenseByCanon1386) (c : RevisedPenalCase)
    (indirect : IndirectSealViolationByCanon1386p1 f)
    (punishable : RevisedPunishableCase c) :
    Canon1386p1IndirectDirective f c (obligatoryFerendae .justPenalty) :=
  ⟨indirect, punishable, rfl⟩

def Canon1386p2Directive (f : ConfessionalSealOffenseByCanon1386)
    (c : RevisedPenalCase) (d : RevisedPenaltyDirective) : Prop :=
  SecretViolationByCanon1386p2 f ∧ RevisedPunishableCase c ∧
    (d = obligatoryFerendae .justPenalty ∨
      d = permittedFerendae .excommunication)

theorem canon1386p2_2021_secret_breach_has_just_penalty_route
    (f : ConfessionalSealOffenseByCanon1386) (c : RevisedPenalCase)
    (breach : SecretViolationByCanon1386p2 f)
    (punishable : RevisedPunishableCase c) :
    Canon1386p2Directive f c (obligatoryFerendae .justPenalty) :=
  ⟨breach, punishable, Or.inl rfl⟩

theorem canon1386p2_2021_excommunication_is_permitted_not_automatic
    (f : ConfessionalSealOffenseByCanon1386) (c : RevisedPenalCase)
    (breach : SecretViolationByCanon1386p2 f)
    (punishable : RevisedPunishableCase c) :
    Canon1386p2Directive f c (permittedFerendae .excommunication) :=
  ⟨breach, punishable, Or.inr rfl⟩

/- C.1386 §3 distinguishes technical capture from malicious publication. -/
inductive ConfessionalSpeechSpeakerByCanon1386p3 where
  | confessor | penitent | other
  deriving DecidableEq, Repr

structure ConfessionalSpeechDisclosureByCanon1386p3 where
  speechInRealOrSimulatedConfession : Bool
  speaker : ConfessionalSpeechSpeakerByCanon1386p3
  capturedByTechnicalInstrument : Bool
  publishedInSocialCommunication : Bool
  publicationMalicious : Bool
  actorIsCleric : Bool

def Canon1386p3Disclosure (f : ConfessionalSpeechDisclosureByCanon1386p3) : Prop :=
  f.speechInRealOrSimulatedConfession = true ∧
    (f.speaker = .confessor ∨ f.speaker = .penitent) ∧
    (f.capturedByTechnicalInstrument = true ∨
      (f.publishedInSocialCommunication = true ∧ f.publicationMalicious = true))

def Canon1386p3Directive (f : ConfessionalSpeechDisclosureByCanon1386p3)
    (c : RevisedPenalCase) (d : RevisedPenaltyDirective) : Prop :=
  Canon1386p3Disclosure f ∧ RevisedPunishableCase c ∧
    (d = obligatoryFerendae .justPenalty ∨
      (f.actorIsCleric = true ∧ d = permittedFerendae .dismissal))

theorem canon1386p3_2021_capture_or_malicious_publication_creates_penalty_route
    (f : ConfessionalSpeechDisclosureByCanon1386p3) (c : RevisedPenalCase)
    (disclosure : Canon1386p3Disclosure f)
    (punishable : RevisedPunishableCase c) :
    Canon1386p3Directive f c (obligatoryFerendae .justPenalty) :=
  ⟨disclosure, punishable, Or.inl rfl⟩

theorem canon1386p3_2021_maliciousness_is_required_for_publication_alone
    (f : ConfessionalSpeechDisclosureByCanon1386p3)
    (noCapture : f.capturedByTechnicalInstrument = false)
    (noMalice : f.publicationMalicious = false) :
    ¬ Canon1386p3Disclosure f := by
  intro disclosure
  rcases disclosure.2.2 with captured | ⟨_, malicious⟩
  · exact Bool.noConfusion (noCapture.symm.trans captured)
  · exact Bool.noConfusion (noMalice.symm.trans malicious)

/- Both participants are independently assessed for c.1387. -/
structure Canon1387ParticipantCases where
  consecrator : RevisedPenalCase
  recipient : RevisedPenalCase
  recipientReceivedConsecration : Prop

def Canon1387Directive (f : EpiscopalConsecrationOffenseByCanon1387)
    (c : Canon1387ParticipantCases) : Prop :=
  ReservedPenaltyTriggerByCanon1387 f ∧ c.recipientReceivedConsecration ∧
    RevisedAutomaticPenaltyEligible c.consecrator ∧
    RevisedAutomaticPenaltyEligible c.recipient

theorem canon1387_2021_unmandated_consecration_has_two_independent_automatic_routes
    (f : EpiscopalConsecrationOffenseByCanon1387) (c : Canon1387ParticipantCases)
    (unmandated : ReservedPenaltyTriggerByCanon1387 f)
    (received : c.recipientReceivedConsecration)
    (consecratorEligible : RevisedAutomaticPenaltyEligible c.consecrator)
    (recipientEligible : RevisedAutomaticPenaltyEligible c.recipient) :
    Canon1387Directive f c :=
  ⟨unmandated, received, consecratorEligible, recipientEligible⟩

theorem canon1387_2021_recipient_exemption_blocks_joint_penalty_conclusion
    (f : EpiscopalConsecrationOffenseByCanon1387) (c : Canon1387ParticipantCases)
    (exempt : c.recipient.exemptionEstablished) : ¬ Canon1387Directive f c := by
  intro route
  exact route.2.2.2.1.2 exempt

structure Canon1388ParticipantCases where
  bishop : RevisedPenalCase
  recipient : RevisedPenalCase
  concealedCandidate : RevisedPenalCase

def Canon1388p1Directive (f : OrdinationJurisdictionOffenseByCanon1388)
    (c : Canon1388ParticipantCases) : Prop :=
  BishopOrdinationViolationByCanon1388p1 f ∧
    RevisedPunishableCase c.bishop ∧ RevisedAutomaticPenaltyEligible c.recipient

def Canon1388p2Directive (f : OrdinationJurisdictionOffenseByCanon1388)
    (c : Canon1388ParticipantCases) : Prop :=
  CandidateConcealmentViolationByCanon1388p2 f ∧
    RevisedAutomaticPenaltyEligible c.concealedCandidate

theorem canon1388p1_2021_unlicensed_ordination_separates_bishop_and_recipient_modes
    (f : OrdinationJurisdictionOffenseByCanon1388) (c : Canon1388ParticipantCases)
    (violation : BishopOrdinationViolationByCanon1388p1 f)
    (bishop : RevisedPunishableCase c.bishop)
    (recipient : RevisedAutomaticPenaltyEligible c.recipient) :
    Canon1388p1Directive f c ∧
      obligatoryFerendae .prohibition ≠ ordinaryAutomatic .suspension := by
  constructor
  · exact ⟨violation, bishop, recipient⟩
  · decide

theorem canon1388p2_2021_voluntary_concealment_creates_automatic_suspension_route
    (f : OrdinationJurisdictionOffenseByCanon1388) (c : Canon1388ParticipantCases)
    (concealment : CandidateConcealmentViolationByCanon1388p2 f)
    (eligible : RevisedAutomaticPenaltyEligible c.concealedCandidate) :
    Canon1388p2Directive f c := ⟨concealment, eligible⟩

def Canon1389Directive (f : UnlawfulSacredMinistryByCanon1389)
    (c : RevisedPenalCase) (d : RevisedPenaltyDirective) : Prop :=
  PenalTriggerByCanon1389 f ∧ RevisedPunishableCase c ∧
    (d = obligatoryFerendae .justPenalty ∨ d = permittedFerendae .censure)

theorem canon1389_2021_uncovered_illicit_ministry_creates_just_penalty_route
    (f : UnlawfulSacredMinistryByCanon1389) (c : RevisedPenalCase)
    (offense : PenalTriggerByCanon1389 f)
    (punishable : RevisedPunishableCase c) :
    Canon1389Directive f c (obligatoryFerendae .justPenalty) :=
  ⟨offense, punishable, Or.inl rfl⟩

theorem canon1389_2021_censure_option_is_ferendae_and_case_is_residual
    (f : UnlawfulSacredMinistryByCanon1389) (c : RevisedPenalCase)
    (route : Canon1389Directive f c (permittedFerendae .censure)) :
    f.caseWithinCanons1379To1388 = false ∧
      (permittedFerendae .censure).requiresCompetentImposition = true := by
  exact ⟨route.1.2, rfl⟩

/-! Revised cc.1390–1395. Classification findings are evidence inputs; no
penalty result is included in a fact record. -/
structure RevisedCalumnyFactsByCanon1390 where
  reportMadeToEcclesiasticalSuperior : Bool
  reportAccusesConfessorUnderCanon1385 : Bool
  accusationFalse : Bool
  otherCalumniousDelictReport : Bool
  unlawfulInjuryToGoodName : Bool
  actorIsCleric : Bool

def Canon1390p1FalseReport (f : RevisedCalumnyFactsByCanon1390) : Prop :=
  f.reportMadeToEcclesiasticalSuperior = true ∧
    f.reportAccusesConfessorUnderCanon1385 = true ∧ f.accusationFalse = true

def Canon1390p2OtherWrong (f : RevisedCalumnyFactsByCanon1390) : Prop :=
  (f.reportMadeToEcclesiasticalSuperior = true ∧
    f.otherCalumniousDelictReport = true) ∨ f.unlawfulInjuryToGoodName = true

def Canon1390Calumniator (f : RevisedCalumnyFactsByCanon1390) : Prop :=
  Canon1390p1FalseReport f ∨
    (f.reportMadeToEcclesiasticalSuperior = true ∧
      f.otherCalumniousDelictReport = true)

def Canon1390p1Directive (f : RevisedCalumnyFactsByCanon1390)
    (c : RevisedPenalCase) : Prop :=
  Canon1390p1FalseReport f ∧ RevisedAutomaticPenaltyEligible c

inductive Canon1390p1Effect (f : RevisedCalumnyFactsByCanon1390)
    (c : RevisedPenalCase) : RevisedPenaltySanction → Prop where
  | interdict : Canon1390p1Directive f c → Canon1390p1Effect f c .interdict
  | clericalSuspension : Canon1390p1Directive f c → f.actorIsCleric = true →
      Canon1390p1Effect f c .suspension

theorem canon1390p1_2021_false_report_creates_interdict_and_conditional_suspension
    (f : RevisedCalumnyFactsByCanon1390) (c : RevisedPenalCase)
    (report : Canon1390p1FalseReport f)
    (eligible : RevisedAutomaticPenaltyEligible c) :
    Canon1390p1Effect f c .interdict ∧
      (f.actorIsCleric = true → Canon1390p1Effect f c .suspension) := by
  have route : Canon1390p1Directive f c := ⟨report, eligible⟩
  constructor
  · exact .interdict route
  · intro cleric
    exact .clericalSuspension route cleric

def Canon1390p2Directive (f : RevisedCalumnyFactsByCanon1390)
    (c : RevisedPenalCase) (d : RevisedPenaltyDirective) : Prop :=
  Canon1390p2OtherWrong f ∧ RevisedPunishableCase c ∧
    d = obligatoryFerendae .canon1336

def Canon1390p2CensureAddition (f : RevisedCalumnyFactsByCanon1390)
    (c : RevisedPenalCase) (d : RevisedPenaltyDirective) : Prop :=
  Canon1390p2Directive f c (obligatoryFerendae .canon1336) ∧
    d = permittedFerendae .censure

theorem canon1390p2_2021_other_calumny_creates_c1336_route
    (f : RevisedCalumnyFactsByCanon1390) (c : RevisedPenalCase)
    (wrong : Canon1390p2OtherWrong f)
    (punishable : RevisedPunishableCase c) :
    Canon1390p2Directive f c (obligatoryFerendae .canon1336) :=
  ⟨wrong, punishable, rfl⟩

theorem canon1390p2_2021_censure_may_be_added_to_mandatory_penalty
    (f : RevisedCalumnyFactsByCanon1390) (c : RevisedPenalCase)
    (wrong : Canon1390p2OtherWrong f)
    (punishable : RevisedPunishableCase c) :
    Canon1390p2CensureAddition f c (permittedFerendae .censure) :=
  ⟨⟨wrong, punishable, rfl⟩, rfl⟩

def Canon1390p3SatisfactionDuty (f : RevisedCalumnyFactsByCanon1390)
    (c : RevisedPenalCase) : Prop :=
  Canon1390Calumniator f ∧ RevisedPunishableCase c

theorem canon1390p3_2021_calumny_creates_separate_satisfaction_duty
    (f : RevisedCalumnyFactsByCanon1390) (c : RevisedPenalCase)
    (calumny : Canon1390Calumniator f)
    (punishable : RevisedPunishableCase c) :
    Canon1390p3SatisfactionDuty f c := ⟨calumny, punishable⟩

theorem canon1390p3_2021_reputational_injury_alone_does_not_prove_calumny
    (f : RevisedCalumnyFactsByCanon1390)
    (noReport : f.reportMadeToEcclesiasticalSuperior = false) :
    ¬ Canon1390Calumniator f := by
  intro calumny
  rcases calumny with report | report
  · exact Bool.noConfusion (noReport.symm.trans report.1)
  · exact Bool.noConfusion (noReport.symm.trans report.1)

def Canon1391DocumentWrong (f : EcclesiasticalDocumentOffenseByCanon1391) : Prop :=
  DocumentOffenseByCanon1391i1 f ∨
    FalseDocumentInEcclesiasticalMatterByCanon1391i2 f ∨
    FalseAssertionInPublicEcclesialDocumentByCanon1391i3 f

def Canon1391Directive (f : EcclesiasticalDocumentOffenseByCanon1391)
    (c : RevisedPenalCase) (d : RevisedPenaltyDirective) : Prop :=
  Canon1391DocumentWrong f ∧ RevisedPunishableCase c ∧
    d = obligatoryFerendae .canon1336

theorem canon1391_2021_three_document_forms_create_c1336_penalty_route
    (f : EcclesiasticalDocumentOffenseByCanon1391) (c : RevisedPenalCase)
    (form : Canon1391DocumentWrong f) (punishable : RevisedPunishableCase c) :
    Canon1391Directive f c (obligatoryFerendae .canon1336) :=
  ⟨form, punishable, rfl⟩

inductive Canon1392PenaltyChoice where
  | suspension | canon1336 | dismissal
  deriving DecidableEq, Repr

def Canon1392Directive (f : ClericalMinistryAbandonmentByCanon1392)
    (c : RevisedPenalCase) (graveCase : Prop)
    (choice : Canon1392PenaltyChoice) : Prop :=
  PenalTriggerByCanon1392 f ∧ RevisedPunishableCase c ∧
    (choice ≠ .dismissal ∨ graveCase)

theorem canon1392_2021_six_month_intentional_abandonment_creates_penalty_route
    (f : ClericalMinistryAbandonmentByCanon1392) (c : RevisedPenalCase)
    (graveCase : Prop) (choice : Canon1392PenaltyChoice)
    (offense : PenalTriggerByCanon1392 f)
    (punishable : RevisedPunishableCase c)
    (admissible : choice ≠ .dismissal ∨ graveCase) :
    Canon1392Directive f c graveCase choice :=
  ⟨offense, punishable, admissible⟩

theorem canon1392_2021_dismissal_requires_grave_case
    (f : ClericalMinistryAbandonmentByCanon1392) (c : RevisedPenalCase)
    (graveCase : Prop)
    (route : Canon1392Directive f c graveCase .dismissal) : graveCase := by
  rcases route.2.2 with h | h
  · exact False.elim (h rfl)
  · exact h

def Canon1393p1Directive (f : EcclesialEconomicOffenseByCanon1393)
    (c : RevisedPenalCase) (d : RevisedPenaltyDirective) : Prop :=
  CommerceOffenseByCanon1393p1 f ∧ RevisedPunishableCase c ∧
    d = obligatoryFerendae .canon1336

theorem canon1393p1_2021_prohibited_commerce_creates_c1336_route
    (f : EcclesialEconomicOffenseByCanon1393) (c : RevisedPenalCase)
    (commerce : CommerceOffenseByCanon1393p1 f)
    (punishable : RevisedPunishableCase c) :
    Canon1393p1Directive f c (obligatoryFerendae .canon1336) :=
  ⟨commerce, punishable, rfl⟩

structure RevisedEconomicWrongByCanon1393p2 where
  actorIsClericOrReligious : Bool
  otherLawAlreadyProvidesForCase : Bool
  economicDelictEstablished : Bool
  canon285p4GravelyViolated : Bool
  damageEstablished : Prop

def Canon1393p2EconomicWrong (f : RevisedEconomicWrongByCanon1393p2) : Prop :=
  f.actorIsClericOrReligious = true ∧
    f.otherLawAlreadyProvidesForCase = false ∧
    (f.economicDelictEstablished = true ∨ f.canon285p4GravelyViolated = true)

def Canon1393p2PenaltyDuty (f : RevisedEconomicWrongByCanon1393p2)
    (c : RevisedPenalCase) : Prop :=
  Canon1393p2EconomicWrong f ∧ RevisedPunishableCase c

def Canon1393p2RepairDuty (f : RevisedEconomicWrongByCanon1393p2)
    (c : RevisedPenalCase) : Prop :=
  Canon1393p2PenaltyDuty f c ∧ f.damageEstablished

theorem canon1393p2_2021_economic_wrong_creates_penalty_and_conditional_repair
    (f : RevisedEconomicWrongByCanon1393p2) (c : RevisedPenalCase)
    (wrong : Canon1393p2EconomicWrong f)
    (punishable : RevisedPunishableCase c) :
    Canon1393p2PenaltyDuty f c ∧
      (f.damageEstablished → Canon1393p2RepairDuty f c) := by
  constructor
  · exact ⟨wrong, punishable⟩
  · intro damage
    exact ⟨⟨wrong, punishable⟩, damage⟩

def Canon1394p1Attempt (f : AttemptedMarriageByCanon1394) : Prop :=
  f.actorIsCleric = true ∧ f.attemptsMarriageEvenCivilly = true

def Canon1394p2Attempt (f : AttemptedMarriageByCanon1394) : Prop :=
  f.actorIsReligiousWithPerpetualVowsButNotCleric = true ∧
    f.attemptsMarriageEvenCivilly = true

def Canon1394p1AutomaticDirective (f : AttemptedMarriageByCanon1394)
    (c : RevisedPenalCase) : Prop :=
  Canon1394p1Attempt f ∧ RevisedAutomaticPenaltyEligible c

def Canon1394p1EscalationDuty (f : AttemptedMarriageByCanon1394)
    (c : RevisedPenalCase) : Prop :=
  Canon1394p1Attempt f ∧ RevisedPunishableCase c ∧
    f.warnedWithoutReformOrContinuesScandal = true

theorem canon1394p1_2021_clerical_attempt_creates_automatic_suspension_and_conditional_escalation
    (f : AttemptedMarriageByCanon1394) (c : RevisedPenalCase)
    (attempt : Canon1394p1Attempt f)
    (eligible : RevisedAutomaticPenaltyEligible c) :
    Canon1394p1AutomaticDirective f c ∧
      (f.warnedWithoutReformOrContinuesScandal = true →
        Canon1394p1EscalationDuty f c) := by
  constructor
  · exact ⟨attempt, eligible⟩
  · intro warned
    exact ⟨attempt, eligible.1, warned⟩

def Canon1394p2AutomaticDirective (f : AttemptedMarriageByCanon1394)
    (c : RevisedPenalCase) : Prop :=
  Canon1394p2Attempt f ∧ RevisedAutomaticPenaltyEligible c

theorem canon1394p2_2021_nonclerical_religious_attempt_creates_automatic_interdict
    (f : AttemptedMarriageByCanon1394) (c : RevisedPenalCase)
    (attempt : Canon1394p2Attempt f)
    (eligible : RevisedAutomaticPenaltyEligible c) :
    Canon1394p2AutomaticDirective f c := ⟨attempt, eligible⟩

def Canon1395p2Directive (f : ClericalSexualOffenseByCanon1395)
    (c : RevisedPenalCase) (d : RevisedPenaltyDirective) : Prop :=
  JustPenaltyRequiredByCanon1395p2 f ∧ RevisedPunishableCase c ∧
    (d = obligatoryFerendae .justPenalty ∨ d = permittedFerendae .dismissal)

theorem canon1395p2_2021_public_clerical_offense_creates_just_penalty_route
    (f : ClericalSexualOffenseByCanon1395) (c : RevisedPenalCase)
    (offense : JustPenaltyRequiredByCanon1395p2 f)
    (punishable : RevisedPunishableCase c) :
    Canon1395p2Directive f c (obligatoryFerendae .justPenalty) :=
  ⟨offense, punishable, Or.inl rfl⟩

structure RevisedCoerciveSexualOffenseByCanon1395p3 where
  actorIsCleric : Bool
  violenceUsed : Bool
  threatsUsed : Bool
  ecclesialAuthorityAbused : Bool
  sixthCommandmentDelictCommitted : Bool
  personCompelledToPerformOrSubmitToSexualActs : Bool

def Canon1395p3UnderlyingConduct (f : RevisedCoerciveSexualOffenseByCanon1395p3) : Prop :=
  (f.sixthCommandmentDelictCommitted = true ∧
      (f.violenceUsed = true ∨ f.threatsUsed = true ∨
        f.ecclesialAuthorityAbused = true)) ∨
    f.personCompelledToPerformOrSubmitToSexualActs = true

def Canon1395p3CoerciveOffense (f : RevisedCoerciveSexualOffenseByCanon1395p3) : Prop :=
  f.actorIsCleric = true ∧ Canon1395p3UnderlyingConduct f

def Canon1395p3Directive (f : RevisedCoerciveSexualOffenseByCanon1395p3)
    (c : RevisedPenalCase) (d : RevisedPenaltyDirective) : Prop :=
  Canon1395p3CoerciveOffense f ∧ RevisedPunishableCase c ∧
    (d = obligatoryFerendae .justPenalty ∨ d = permittedFerendae .dismissal)

theorem canon1395p3_2021_coercive_sexual_offense_creates_just_penalty_route
    (f : RevisedCoerciveSexualOffenseByCanon1395p3) (c : RevisedPenalCase)
    (offense : Canon1395p3CoerciveOffense f)
    (punishable : RevisedPunishableCase c) :
    Canon1395p3Directive f c (obligatoryFerendae .justPenalty) :=
  ⟨offense, punishable, Or.inl rfl⟩

theorem canon1395p3_2021_clerical_status_is_required
    (f : RevisedCoerciveSexualOffenseByCanon1395p3)
    (noncleric : f.actorIsCleric = false) :
    ¬ Canon1395p3CoerciveOffense f := by
  intro offense
  exact Bool.noConfusion (noncleric.symm.trans offense.1)

/-! Revised cc.1397–1398 distinguish the conduct forms, isProtected status,
the cross-reference to c.1370, and the range of mandatory or possible
penalties. These conditional directives make no finding in an actual case. -/
structure RevisedViolenceFactsByCanon1397p1 where
  homicide : Bool
  abductionByForceOrFraud : Bool
  detentionByForceOrFraud : Bool
  mutilation : Bool
  graveWounding : Bool
  victimProtectedUnderCanon1370 : Bool

def Canon1397p1ViolentOffense (f : RevisedViolenceFactsByCanon1397p1) : Prop :=
  f.homicide = true ∨ f.abductionByForceOrFraud = true ∨
    f.detentionByForceOrFraud = true ∨ f.mutilation = true ∨
    f.graveWounding = true

def Canon1397p1ProtectedHomicide (f : RevisedViolenceFactsByCanon1397p1) : Prop :=
  f.homicide = true ∧ f.victimProtectedUnderCanon1370 = true

def Canon1397p1Directive (f : RevisedViolenceFactsByCanon1397p1)
    (c : RevisedPenalCase) : Prop :=
  Canon1397p1ViolentOffense f ∧ RevisedPunishableCase c

def Canon1397p1CrossReferencedDuty (f : RevisedViolenceFactsByCanon1397p1)
    (c : RevisedPenalCase) : Prop :=
  Canon1397p1Directive f c ∧ Canon1397p1ProtectedHomicide f

inductive Canon1397p1EffectKind where
  | canon1336Penalty | canon1370CrossReference
  deriving DecidableEq, Repr

inductive Canon1397p1Effect (f : RevisedViolenceFactsByCanon1397p1)
    (c : RevisedPenalCase) : Canon1397p1EffectKind → Prop where
  | canon1336Penalty : Canon1397p1Directive f c →
      Canon1397p1Effect f c .canon1336Penalty
  | canon1370CrossReference : Canon1397p1CrossReferencedDuty f c →
      Canon1397p1Effect f c .canon1370CrossReference

theorem canon1397p1_2021_violence_creates_c1336_penalty_and_protected_homicide_cross_reference
    (f : RevisedViolenceFactsByCanon1397p1) (c : RevisedPenalCase)
    (offense : Canon1397p1ViolentOffense f)
    (punishable : RevisedPunishableCase c) :
    Canon1397p1Effect f c .canon1336Penalty ∧
      (Canon1397p1ProtectedHomicide f →
        Canon1397p1Effect f c .canon1370CrossReference) := by
  constructor
  · exact .canon1336Penalty ⟨offense, punishable⟩
  · intro isProtected
    exact .canon1370CrossReference ⟨⟨offense, punishable⟩, isProtected⟩

theorem canon1397p1_2021_nonhomicide_cannot_use_protected_homicide_route
    (f : RevisedViolenceFactsByCanon1397p1)
    (notHomicide : f.homicide = false) :
    ¬ Canon1397p1ProtectedHomicide f := by
  intro isProtected
  exact Bool.noConfusion (notHomicide.symm.trans isProtected.1)

structure RevisedAbortionFactsByCanon1397p2 where
  abortionProcured : Bool
  effectSecured : Bool

def Canon1397p2ProcuredAbortion (f : RevisedAbortionFactsByCanon1397p2) : Prop :=
  f.abortionProcured = true ∧ f.effectSecured = true

def Canon1397p2AutomaticDirective (f : RevisedAbortionFactsByCanon1397p2)
    (c : RevisedPenalCase) : Prop :=
  Canon1397p2ProcuredAbortion f ∧ RevisedAutomaticPenaltyEligible c

inductive Canon1397p2Effect (f : RevisedAbortionFactsByCanon1397p2)
    (c : RevisedPenalCase) : Prop where
  | automaticExcommunication : Canon1397p2AutomaticDirective f c →
      Canon1397p2Effect f c

theorem canon1397p2_2021_effective_abortion_creates_automatic_excommunication_route
    (f : RevisedAbortionFactsByCanon1397p2) (c : RevisedPenalCase)
    (procured : f.abortionProcured = true) (effect : f.effectSecured = true)
    (eligible : RevisedAutomaticPenaltyEligible c) :
    Canon1397p2Effect f c :=
  .automaticExcommunication ⟨⟨procured, effect⟩, eligible⟩

theorem canon1397p2_2021_effect_failure_blocks_automatic_route
    (f : RevisedAbortionFactsByCanon1397p2) (c : RevisedPenalCase)
    (noEffect : f.effectSecured = false) :
    ¬ Canon1397p2AutomaticDirective f c := by
  intro route
  exact Bool.noConfusion (noEffect.symm.trans route.1.2)

structure RevisedGraveCaseByCanon1397p3 where
  violence : RevisedViolenceFactsByCanon1397p1
  abortion : RevisedAbortionFactsByCanon1397p2
  actorIsCleric : Bool
  caseEspeciallyGrave : Prop
  guiltEstablished : Prop

def Canon1397p3UnderlyingOffense (f : RevisedGraveCaseByCanon1397p3) : Prop :=
  Canon1397p1ViolentOffense f.violence ∨
    Canon1397p2ProcuredAbortion f.abortion

def Canon1397p3DismissalDuty (f : RevisedGraveCaseByCanon1397p3)
    (c : RevisedPenalCase) : Prop :=
  Canon1397p3UnderlyingOffense f ∧ f.actorIsCleric = true ∧
    f.caseEspeciallyGrave ∧ f.guiltEstablished ∧ RevisedPunishableCase c

inductive Canon1397p3Effect (f : RevisedGraveCaseByCanon1397p3)
    (c : RevisedPenalCase) : Prop where
  | mandatoryDismissal : Canon1397p3DismissalDuty f c → Canon1397p3Effect f c

theorem canon1397p3_2021_grave_guilty_cleric_in_either_offense_route_faces_dismissal
    (f : RevisedGraveCaseByCanon1397p3) (c : RevisedPenalCase)
    (offense : Canon1397p3UnderlyingOffense f)
    (cleric : f.actorIsCleric = true)
    (grave : f.caseEspeciallyGrave) (guilty : f.guiltEstablished)
    (punishable : RevisedPunishableCase c) :
    Canon1397p3Effect f c :=
  .mandatoryDismissal ⟨offense, cleric, grave, guilty, punishable⟩

theorem canon1397p3_2021_noncleric_has_no_dismissal_duty_under_this_rule
    (f : RevisedGraveCaseByCanon1397p3) (c : RevisedPenalCase)
    (noncleric : f.actorIsCleric = false) :
    ¬ Canon1397p3DismissalDuty f c := by
  intro duty
  exact Bool.noConfusion (noncleric.symm.trans duty.2.1)

structure RevisedProtectedOffenseFactsByCanon1398 where
  person : ProtectedPersonByCanon1398p1
  equalProtectionRecognizedByApplicableLaw : Bool
  actorIsCleric : Bool
  actorIsInstituteOrSocietyMember : Bool
  actorHoldsEcclesialDignityOfficeOrFunction : Bool
  sixthCommandmentDelictWithPerson : Bool
  boundProtectedPersonToPornographicDisplay : Bool
  inducedToPornographicExhibitionOrPerformance : Bool
  pornographicImageContraryToGoodMorals : Bool
  acquiredImage : Bool
  possessedImage : Bool
  exhibitedImage : Bool
  distributedImage : Bool
  coerciveFacts : RevisedCoerciveSexualOffenseByCanon1395p3
  gravityWarrantsAdditionalPenalty : Prop
  caseWarrantsClericalDismissal : Prop

def Canon1398GenerallyProtected (f : RevisedProtectedOffenseFactsByCanon1398) : Prop :=
  f.person = .minor ∨ f.person = .habitualImperfectUseOfReason ∨
    (f.person = .equivalentLegalProtection ∧
      f.equalProtectionRecognizedByApplicableLaw = true)

def Canon1398ImageProtected (f : RevisedProtectedOffenseFactsByCanon1398) : Prop :=
  f.person = .minor ∨ f.person = .habitualImperfectUseOfReason

def Canon1398p1i1Offense (f : RevisedProtectedOffenseFactsByCanon1398) : Prop :=
  Canon1398GenerallyProtected f ∧ f.sixthCommandmentDelictWithPerson = true

def Canon1398p1i2Offense (f : RevisedProtectedOffenseFactsByCanon1398) : Prop :=
  Canon1398GenerallyProtected f ∧
    (f.boundProtectedPersonToPornographicDisplay = true ∨
      f.inducedToPornographicExhibitionOrPerformance = true)

def Canon1398p1i3Offense (f : RevisedProtectedOffenseFactsByCanon1398) : Prop :=
  Canon1398ImageProtected f ∧ f.pornographicImageContraryToGoodMorals = true ∧
    (f.acquiredImage = true ∨ f.possessedImage = true ∨
      f.exhibitedImage = true ∨ f.distributedImage = true)

def Canon1398p1ListedOffense (f : RevisedProtectedOffenseFactsByCanon1398) : Prop :=
  Canon1398p1i1Offense f ∨ Canon1398p1i2Offense f ∨
    Canon1398p1i3Offense f

def Canon1398p1Directive (f : RevisedProtectedOffenseFactsByCanon1398)
    (c : RevisedPenalCase) : Prop :=
  f.actorIsCleric = true ∧ Canon1398p1ListedOffense f ∧
    RevisedPunishableCase c

def Canon1398p1DismissalOption (f : RevisedProtectedOffenseFactsByCanon1398)
    (c : RevisedPenalCase) : Prop :=
  Canon1398p1Directive f c ∧ f.caseWarrantsClericalDismissal

inductive Canon1398p1Effect (f : RevisedProtectedOffenseFactsByCanon1398)
    (c : RevisedPenalCase) : RevisedPenaltySanction → Prop where
  | officeDeprivation : Canon1398p1Directive f c → Canon1398p1Effect f c .deprivation
  | otherJustPenalty : Canon1398p1Directive f c → Canon1398p1Effect f c .justPenalty
  | possibleDismissal : Canon1398p1DismissalOption f c → Canon1398p1Effect f c .dismissal

theorem canon1398p1_2021_clerical_listed_offense_creates_office_deprivation_and_just_penalty_duties
    (f : RevisedProtectedOffenseFactsByCanon1398) (c : RevisedPenalCase)
    (cleric : f.actorIsCleric = true)
    (offense : Canon1398p1ListedOffense f)
    (punishable : RevisedPunishableCase c) :
    Canon1398p1Effect f c .deprivation ∧
      Canon1398p1Effect f c .justPenalty ∧
      (f.caseWarrantsClericalDismissal → Canon1398p1Effect f c .dismissal) := by
  have route : Canon1398p1Directive f c := ⟨cleric, offense, punishable⟩
  constructor
  · exact .officeDeprivation route
  constructor
  · exact .otherJustPenalty route
  · intro grave
    exact .possibleDismissal ⟨route, grave⟩

theorem canon1398p1i1_2021_sexual_delict_with_protected_person_enters_clause
    (f : RevisedProtectedOffenseFactsByCanon1398) (c : RevisedPenalCase)
    (cleric : f.actorIsCleric = true)
    (isProtected : Canon1398GenerallyProtected f)
    (delict : f.sixthCommandmentDelictWithPerson = true)
    (punishable : RevisedPunishableCase c) :
    Canon1398p1Effect f c .deprivation ∧
      Canon1398p1Effect f c .justPenalty := by
  have route : Canon1398p1Directive f c :=
    ⟨cleric, Or.inl ⟨isProtected, delict⟩, punishable⟩
  exact ⟨.officeDeprivation route, .otherJustPenalty route⟩

theorem canon1398p1i2_2021_inducement_of_protected_person_enters_clause
    (f : RevisedProtectedOffenseFactsByCanon1398) (c : RevisedPenalCase)
    (cleric : f.actorIsCleric = true)
    (isProtected : Canon1398GenerallyProtected f)
    (induced : f.boundProtectedPersonToPornographicDisplay = true ∨
      f.inducedToPornographicExhibitionOrPerformance = true)
    (punishable : RevisedPunishableCase c) :
    Canon1398p1Effect f c .deprivation ∧
      Canon1398p1Effect f c .justPenalty := by
  have route : Canon1398p1Directive f c :=
    ⟨cleric, Or.inr (Or.inl ⟨isProtected, induced⟩), punishable⟩
  exact ⟨.officeDeprivation route, .otherJustPenalty route⟩

theorem canon1398p1i3_2021_protected_image_wrong_enters_clause
    (f : RevisedProtectedOffenseFactsByCanon1398) (c : RevisedPenalCase)
    (cleric : f.actorIsCleric = true)
    (isProtected : Canon1398ImageProtected f)
    (image : f.pornographicImageContraryToGoodMorals = true)
    (act : f.acquiredImage = true ∨ f.possessedImage = true ∨
      f.exhibitedImage = true ∨ f.distributedImage = true)
    (punishable : RevisedPunishableCase c) :
    Canon1398p1Effect f c .deprivation ∧
      Canon1398p1Effect f c .justPenalty := by
  have route : Canon1398p1Directive f c :=
    ⟨cleric, Or.inr (Or.inr ⟨isProtected, image, act⟩), punishable⟩
  exact ⟨.officeDeprivation route, .otherJustPenalty route⟩

theorem canon1398p1i3_2021_equivalent_legal_protection_alone_does_not_meet_image_item
    (f : RevisedProtectedOffenseFactsByCanon1398)
    (equivalent : f.person = .equivalentLegalProtection) :
    ¬ Canon1398ImageProtected f := by
  intro isProtected
  rcases isProtected with minor | impaired
  · exact ProtectedPersonByCanon1398p1.noConfusion (equivalent.symm.trans minor)
  · exact ProtectedPersonByCanon1398p1.noConfusion (equivalent.symm.trans impaired)

def Canon1398p2Status (f : RevisedProtectedOffenseFactsByCanon1398) : Prop :=
  f.actorIsInstituteOrSocietyMember = true ∨
    f.actorHoldsEcclesialDignityOfficeOrFunction = true

def Canon1398p2ReferencedOffense (f : RevisedProtectedOffenseFactsByCanon1398) : Prop :=
  Canon1398p1ListedOffense f ∨ Canon1395p3UnderlyingConduct f.coerciveFacts

def Canon1398p2Directive (f : RevisedProtectedOffenseFactsByCanon1398)
    (c : RevisedPenalCase) : Prop :=
  Canon1398p2Status f ∧ Canon1398p2ReferencedOffense f ∧
    RevisedPunishableCase c

def Canon1398p2AdditionalPenaltyOption (f : RevisedProtectedOffenseFactsByCanon1398)
    (c : RevisedPenalCase) : Prop :=
  Canon1398p2Directive f c ∧ f.gravityWarrantsAdditionalPenalty

inductive Canon1398p2Effect (f : RevisedProtectedOffenseFactsByCanon1398)
    (c : RevisedPenalCase) : RevisedPenaltySanction → Prop where
  | canon1336Penalty : Canon1398p2Directive f c → Canon1398p2Effect f c .canon1336
  | additionalPenalty : Canon1398p2AdditionalPenaltyOption f c →
      Canon1398p2Effect f c .justPenalty

theorem canon1398p2_2021_member_or_officeholder_enters_c1336_route
    (f : RevisedProtectedOffenseFactsByCanon1398) (c : RevisedPenalCase)
    (status : Canon1398p2Status f)
    (offense : Canon1398p2ReferencedOffense f)
    (punishable : RevisedPunishableCase c) :
    Canon1398p2Effect f c .canon1336 ∧
      (f.gravityWarrantsAdditionalPenalty →
        Canon1398p2Effect f c .justPenalty) := by
  constructor
  · exact .canon1336Penalty ⟨status, offense, punishable⟩
  · intro gravity
    exact .additionalPenalty ⟨⟨status, offense, punishable⟩, gravity⟩

theorem canon1398p2_2021_clerical_status_alone_does_not_prove_extended_status
    (f : RevisedProtectedOffenseFactsByCanon1398)
    (notMember : f.actorIsInstituteOrSocietyMember = false)
    (noOffice : f.actorHoldsEcclesialDignityOfficeOrFunction = false) :
    ¬ Canon1398p2Status f := by
  intro status
  rcases status with member | office
  · exact Bool.noConfusion (notMember.symm.trans member)
  · exact Bool.noConfusion (noOffice.symm.trans office)

/-! Outcome witnesses for clauses whose first route theorem records the
independent liability premises. The indexed constructors state distinct legal
effects; they cannot be obtained by supplying a proposition that a penalty
was already incurred or imposed. -/
inductive Canon1387Actor where
  | consecrator | recipient
  deriving DecidableEq, Repr

inductive Canon1387Effect (f : EpiscopalConsecrationOffenseByCanon1387)
    (c : Canon1387ParticipantCases) : Canon1387Actor → Prop where
  | consecratorExcommunication : ReservedPenaltyTriggerByCanon1387 f →
      RevisedAutomaticPenaltyEligible c.consecrator →
      Canon1387Effect f c .consecrator
  | recipientExcommunication : ReservedPenaltyTriggerByCanon1387 f →
      c.recipientReceivedConsecration → RevisedAutomaticPenaltyEligible c.recipient →
      Canon1387Effect f c .recipient

theorem canon1387_2021_each_participant_has_separate_reserved_effect
    (f : EpiscopalConsecrationOffenseByCanon1387) (c : Canon1387ParticipantCases)
    (mandateAbsent : ReservedPenaltyTriggerByCanon1387 f)
    (received : c.recipientReceivedConsecration)
    (consecratorEligible : RevisedAutomaticPenaltyEligible c.consecrator)
    (recipientEligible : RevisedAutomaticPenaltyEligible c.recipient) :
    Canon1387Effect f c .consecrator ∧ Canon1387Effect f c .recipient :=
  ⟨.consecratorExcommunication mandateAbsent consecratorEligible,
    .recipientExcommunication mandateAbsent received recipientEligible⟩

inductive Canon1388p1Effect (f : OrdinationJurisdictionOffenseByCanon1388)
    (c : Canon1388ParticipantCases) : RevisedPenaltySanction → Prop where
  | bishopOneYearProhibition : BishopOrdinationViolationByCanon1388p1 f →
      RevisedPunishableCase c.bishop → Canon1388p1Effect f c .prohibition
  | recipientAutomaticSuspension : BishopOrdinationViolationByCanon1388p1 f →
      RevisedAutomaticPenaltyEligible c.recipient → Canon1388p1Effect f c .suspension

theorem canon1388p1_2021_bishop_and_recipient_have_distinct_effects
    (f : OrdinationJurisdictionOffenseByCanon1388) (c : Canon1388ParticipantCases)
    (violation : BishopOrdinationViolationByCanon1388p1 f)
    (bishop : RevisedPunishableCase c.bishop)
    (recipient : RevisedAutomaticPenaltyEligible c.recipient) :
    Canon1388p1Effect f c .prohibition ∧
      Canon1388p1Effect f c .suspension :=
  ⟨.bishopOneYearProhibition violation bishop,
    .recipientAutomaticSuspension violation recipient⟩

inductive Canon1388p2Effect (f : OrdinationJurisdictionOffenseByCanon1388)
    (c : Canon1388ParticipantCases) : Prop where
  | automaticSuspension : CandidateConcealmentViolationByCanon1388p2 f →
      RevisedAutomaticPenaltyEligible c.concealedCandidate → Canon1388p2Effect f c

theorem canon1388p2_2021_concealed_censure_has_automatic_suspension_effect
    (f : OrdinationJurisdictionOffenseByCanon1388) (c : Canon1388ParticipantCases)
    (concealment : CandidateConcealmentViolationByCanon1388p2 f)
    (eligible : RevisedAutomaticPenaltyEligible c.concealedCandidate) :
    Canon1388p2Effect f c := .automaticSuspension concealment eligible

inductive Canon1390p3Effect (f : RevisedCalumnyFactsByCanon1390)
    (c : RevisedPenalCase) : Prop where
  | congruousSatisfaction : Canon1390p3SatisfactionDuty f c → Canon1390p3Effect f c

theorem canon1390p3_2021_satisfaction_is_independent_of_penalty_choice
    (f : RevisedCalumnyFactsByCanon1390) (c : RevisedPenalCase)
    (calumny : Canon1390Calumniator f)
    (punishable : RevisedPunishableCase c) :
    Canon1390p3Effect f c := .congruousSatisfaction ⟨calumny, punishable⟩

inductive Canon1393p2EffectKind where
  | canon1336Penalty | damageRepair
  deriving DecidableEq, Repr

inductive Canon1393p2Effect (f : RevisedEconomicWrongByCanon1393p2)
    (c : RevisedPenalCase) : Canon1393p2EffectKind → Prop where
  | penalty : Canon1393p2PenaltyDuty f c → Canon1393p2Effect f c .canon1336Penalty
  | repair : Canon1393p2RepairDuty f c → Canon1393p2Effect f c .damageRepair

theorem canon1393p2_2021_penalty_and_damage_repair_are_separate_effects
    (f : RevisedEconomicWrongByCanon1393p2) (c : RevisedPenalCase)
    (wrong : Canon1393p2EconomicWrong f)
    (punishable : RevisedPunishableCase c) :
    Canon1393p2Effect f c .canon1336Penalty ∧
      (f.damageEstablished → Canon1393p2Effect f c .damageRepair) := by
  have penalty : Canon1393p2PenaltyDuty f c := ⟨wrong, punishable⟩
  constructor
  · exact .penalty penalty
  · intro damage
    exact .repair ⟨penalty, damage⟩

inductive Canon1394p1EffectKind where
  | automaticSuspension | graduatedDeprivationOrDismissal
  deriving DecidableEq, Repr

inductive Canon1394p1Effect (f : AttemptedMarriageByCanon1394)
    (c : RevisedPenalCase) : Canon1394p1EffectKind → Prop where
  | suspension : Canon1394p1AutomaticDirective f c →
      Canon1394p1Effect f c .automaticSuspension
  | escalation : Canon1394p1EscalationDuty f c →
      Canon1394p1Effect f c .graduatedDeprivationOrDismissal

theorem canon1394p1_2021_automatic_penalty_and_postwarning_escalation_are_distinct
    (f : AttemptedMarriageByCanon1394) (c : RevisedPenalCase)
    (attempt : Canon1394p1Attempt f)
    (eligible : RevisedAutomaticPenaltyEligible c) :
    Canon1394p1Effect f c .automaticSuspension ∧
      (f.warnedWithoutReformOrContinuesScandal = true →
        Canon1394p1Effect f c .graduatedDeprivationOrDismissal) := by
  constructor
  · exact .suspension ⟨attempt, eligible⟩
  · intro persistence
    exact .escalation ⟨attempt, eligible.1, persistence⟩

inductive Canon1394p2Effect (f : AttemptedMarriageByCanon1394)
    (c : RevisedPenalCase) : Prop where
  | automaticInterdict : Canon1394p2AutomaticDirective f c → Canon1394p2Effect f c

theorem canon1394p2_2021_attempt_creates_interdict_effect_without_clerical_status
    (f : AttemptedMarriageByCanon1394) (c : RevisedPenalCase)
    (attempt : Canon1394p2Attempt f)
    (eligible : RevisedAutomaticPenaltyEligible c) :
    Canon1394p2Effect f c := .automaticInterdict ⟨attempt, eligible⟩

end CanonLaw.Stage4.PenalLaw
