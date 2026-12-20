import CanonLaw.Stage4.PenalLaw

namespace ComprehensiveSemantic.Worker3
open CanonLaw.Stage4.PenalLaw

-- Supplemental c.1335 cross-reference verification. The identified censure
-- and act must be the ones reviewed; base clause grounds alone do not
-- suffice for the combined review.

def emergencyGovernance : IdentifiedCensureExceptionByCanon1335 :=
  ⟨⟨10, 20⟩, ⟨.placeGovernanceAct, true, true, true, false, true,
    false, false, false, False⟩⟩

theorem emergencyGovernanceSuspended :
    ProhibitionSuspendedByCanon1335p2 emergencyGovernance.facts :=
  canon1335p2_danger_of_death_suspends_censure_prohibition_when_act_is_necessary
    emergencyGovernance.facts (Or.inr (Or.inr rfl)) rfl rfl rfl

example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (base : OriginalPublicEffectTriggeredByCanon1331p2 c .governanceActInvalid) :
    ¬ OriginalGovernanceInvalidityReviewedByCanon1331p2i2And1335 c
      ⟨10, 20⟩ ⟨10, 20⟩ emergencyGovernance :=
  canon1331p2i2_1983_suspended_prohibition_blocks_reviewed_invalidity_ground
    c ⟨10, 20⟩ ⟨10, 20⟩ emergencyGovernance emergencyGovernanceSuspended

example (c : GovernanceActCaseByCanon1331p2i2)
    (base : GovernanceActInvalidByCanon1331p2i2 c) :
    ¬ RevisedGovernanceInvalidityReviewedByCanon1331p2i2And1335 c
      ⟨10, 20⟩ ⟨10, 20⟩ emergencyGovernance :=
  canon1331p2i2_2021_suspended_prohibition_blocks_reviewed_invalidity_ground
    c ⟨10, 20⟩ ⟨10, 20⟩ emergencyGovernance emergencyGovernanceSuspended

def noExceptionGovernance : IdentifiedCensureExceptionByCanon1335 :=
  ⟨⟨10, 20⟩, ⟨.placeGovernanceAct, true, false, false, false, true,
    false, false, false, False⟩⟩

theorem noExceptionGovernanceNotSuspended :
    ¬ ProhibitionSuspendedByCanon1335p2 noExceptionGovernance.facts := by
  intro suspended
  rcases suspended.2.2 with emergency | request
  · exact Bool.noConfusion emergency.1
  · exact Bool.noConfusion request.1

example (c : GovernanceActCaseByCanon1331p2i2)
    (base : GovernanceActInvalidByCanon1331p2i2 c)
    (mode : c.disposition.mode ≠ .lataeSententiae)
    (declared : c.disposition.declared) :
    RevisedGovernanceInvalidityReviewedByCanon1331p2i2And1335 c
      ⟨10, 20⟩ ⟨10, 20⟩ noExceptionGovernance := by
  refine ⟨base, rfl, ?_, ?_, rfl, rfl, rfl, noExceptionGovernanceNotSuspended⟩
  · constructor
    · intro h
      exact Bool.noConfusion h
    · intro h
      exact False.elim (mode h)
  · exact ⟨fun _ => declared, fun _ => rfl⟩

example (c : GovernanceActCaseByCanon1331p2i2) :
    ¬ RevisedGovernanceInvalidityReviewedByCanon1331p2i2And1335 c
      ⟨10, 21⟩ ⟨10, 20⟩ noExceptionGovernance := by
  intro h
  have mismatch : (⟨10, 21⟩ : CensureRestrictionIdentityByCanon1335) ≠
      (⟨10, 20⟩ : CensureRestrictionIdentityByCanon1335) := by decide
  exact mismatch h.2.2.2.2.1

def emergencyCelebration : IdentifiedCensureExceptionByCanon1335 :=
  ⟨⟨10, 30⟩, ⟨.celebrateSacrament, true, true, true, false, true,
    false, false, false, False⟩⟩

theorem emergencyCelebrationSuspended :
    ProhibitionSuspendedByCanon1335p2 emergencyCelebration.facts :=
  canon1335_1983_danger_of_death_suspends_prohibition
    emergencyCelebration.facts (Or.inl rfl) rfl rfl rfl

example (c : OriginalInterdictCaseByCanon1332) :
    ¬ OriginalInterdictProhibitionReviewedByCanon1332And1335 c
      (.sacramentalAct .celebrateSacrament) ⟨10, 30⟩ ⟨10, 30⟩ emergencyCelebration :=
  canon1332_1983_exception_blocks_reviewed_interdict_prohibition c
    (.sacramentalAct .celebrateSacrament) ⟨10, 30⟩ ⟨10, 30⟩ emergencyCelebration emergencyCelebrationSuspended

example (c : InterdictCaseByCanon1332) :
    ¬ RevisedInterdictDefaultProhibitionReviewedByCanon1332p1And1335 c
      .celebrateEucharisticSacrifice ⟨10, 30⟩ ⟨10, 30⟩ emergencyCelebration :=
  canon1332p1_2021_exception_blocks_reviewed_interdict_prohibition c
    .celebrateEucharisticSacrifice ⟨10, 30⟩ ⟨10, 30⟩ emergencyCelebration emergencyCelebrationSuspended

example (c : OriginalInterdictCaseByCanon1332) :
    ¬ OriginalInterdictRestraintReviewedByCanon1332And1335 c ⟨10, 30⟩ ⟨10, 30⟩ emergencyCelebration :=
  canon1332_1983_exception_blocks_reviewed_interdict_restraint
    c ⟨10, 30⟩ ⟨10, 30⟩ emergencyCelebration emergencyCelebrationSuspended

example (c : InterdictLiturgicalActionByCanon1332p3) :
    ¬ RevisedInterdictRestraintReviewedByCanon1332p3And1335 c ⟨10, 30⟩ ⟨10, 30⟩ emergencyCelebration :=
  canon1332p3_2021_exception_blocks_reviewed_interdict_restraint
    c ⟨10, 30⟩ ⟨10, 30⟩ emergencyCelebration emergencyCelebrationSuspended

example : ¬ RevisedInterdictActMatchesCanon1335Classification
    .receiveSacraments .celebrateSacrament := by
  unfold RevisedInterdictActMatchesCanon1335Classification
  decide

-- Supplemental c.1311 §2: whole-charge means vs distinct penal incidents.
def reviewedCharge : Canon1311p2Charge :=
  ⟨True, fun _ => False, fun incident => incident = 1 ∨ incident = 2, fun incident => incident = 1⟩

def reviewedChargeResponse : Canon1311p2Response :=
  ⟨True, True, fun _ => True, fun _ => True, fun _ => True,
    fun incident => ⟨incident = 1, False, True, True, True, True, True⟩⟩

example : RequiredByCanon1311p2 reviewedCharge (.applyNecessaryPenalty 1) :=
  canon1311p2_necessity_adds_penalty_requirement reviewedCharge 1 trivial (Or.inl rfl) rfl

example : ¬ RequiredByCanon1311p2 reviewedCharge (.applyNecessaryPenalty 2) :=
  canon1311p2_no_necessity_gives_no_penalty_requirement reviewedCharge 2 (by unfold reviewedCharge; decide)

example : ConformsToCanon1311p2 reviewedCharge reviewedChargeResponse := by
  constructor
  · intro requirement required
    cases required with
    | safeguardCommunity _ | promoteCommunity _ => trivial
    | safeguardFaithful _ _ _ | promoteFaithful _ _ _ => trivial
    | useMeans _ _ => trivial
    | applyNecessaryPenalty incident _ _ necessary =>
      exact ⟨Or.inl necessary, trivial, trivial, trivial, trivial, trivial⟩
  · intro _ incident _
    dsimp [reviewedChargeResponse]
    intro _
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩

example (r : Canon1311p2Response) :
    ConformsToCanon1311p2 ⟨False, fun _ => False, fun _ => True, fun _ => True⟩ r :=
  canon1311p2_nonleader_has_no_local_requirements
    ⟨False, fun _ => False, fun _ => True, fun _ => True⟩ r id

example (c : Canon1311p2Charge) (incident : Nat)
    (outside : ¬ c.penalIncidentWithinCharge incident) :
    ¬ RequiredByCanon1311p2 c (.applyNecessaryPenalty incident) :=
  canon1311p2_outside_charge_incident_no_this_penalty_requirement c incident outside

-- Supplemental c.1315 §2 n.3: distinct source/target axes.
example : LowerLegislatorActAllowedByCanon1315p2
    ⟨.determineUniversalPenalty, true, true, true, false, false, true, false, true,
      true, true, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]

example : LowerLegislatorActAllowedByCanon1315p2
    ⟨.makeUniversalPenaltyObligatory, true, true, true, false, false, true, true, false,
      true, true, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]

example : ¬ LowerLegislatorActAllowedByCanon1315p2
    ⟨.makeUniversalPenaltyObligatory, true, true, true, false, false, true, true, false,
      false, true, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]

example : ¬ LowerLegislatorActAllowedByCanon1315p2
    ⟨.determineUniversalPenalty, true, true, true, false, false, false, false, true,
      true, true, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]

example : ¬ LowerLegislatorActAllowedByCanon1315p2
    ⟨.makeUniversalPenaltyObligatory, true, true, true, false, false, true, true, false,
      true, true, true⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]

example : ¬ LowerLegislatorActAllowedByCanon1315p2
    ⟨.addPenaltyToUniversalLaw, true, true, true, false, false, true, true, false,
      true, false, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]

-- Historical source disjunction and explicitly reviewed cross-axis replacement.
example : MayReplacePenaltyByOriginalCanon1315p3
    ⟨true, true, true, false, false, true, false, false, true, true⟩ := by
  simp [MayReplacePenaltyByOriginalCanon1315p3]

example : ¬ MayReplacePenaltyByOriginalCanon1315p3
    ⟨true, true, true, false, false, true, false, false, true, false⟩ := by
  simp [MayReplacePenaltyByOriginalCanon1315p3]

example : ¬ MayReplacePenaltyByOriginalCanon1315p3
    ⟨true, true, false, false, false, true, false, false, true, true⟩ := by
  simp [MayReplacePenaltyByOriginalCanon1315p3]

-- Supplemental c.1316: feasible uniformity in one matter and impossibility
-- in another may coexist; impossibility of the latter does not erase the former.
example : UniformityCareRequiredByCanon1316
    ⟨.original1983, True, True, fun matter => matter = 1, fun _ => True⟩ 1 :=
  canon1316_original_bishop_with_possible_planned_laws_has_uniformity_duty
    ⟨.original1983, True, True, fun matter => matter = 1, fun _ => True⟩ 1
    rfl trivial trivial rfl trivial

example : ¬ UniformityCareRequiredByCanon1316
    ⟨.original1983, True, True, fun matter => matter = 1, fun _ => True⟩ 2 :=
  canon1316_impossibility_blocks_this_uniformity_duty
    ⟨.original1983, True, True, fun matter => matter = 1, fun _ => True⟩ 2 (by decide)

example : UniformityCareRequiredByCanon1316
    ⟨.revised2021, True, True, fun matter => matter = 1, fun _ => False⟩ 1 :=
  canon1316_revised_bishop_with_possible_local_uniformity_has_duty
    ⟨.revised2021, True, True, fun matter => matter = 1, fun _ => False⟩ 1
    rfl trivial trivial rfl

example : ¬ UniformityCareRequiredByCanon1316
    ⟨.revised2021, True, True, fun matter => matter = 1, fun _ => False⟩ 2 :=
  canon1316_impossibility_blocks_this_uniformity_duty
    ⟨.revised2021, True, True, fun matter => matter = 1, fun _ => False⟩ 2 (by decide)

-- Supplemental c.1319 §2: reviewed limits must concern the actual proposal.
example (c : Canon1319OriginalPreceptCase)
    (mismatch : c.referenceReview.assessedUnder1317 ≠ c.referenceReview.proposed) :
    ¬ OriginalPreceptIssueConditionsByCanon1319p2 c :=
  canon1319p2_1983_mismatched_reference_proposal_blocks_precept c
    (fun matched => mismatch matched.1)

example (c : PenalPreceptByCanon1319)
    (mismatch : c.referenceReview.assessedUnder1318 ≠ c.referenceReview.proposed) :
    ¬ PenalPreceptAllowedByCanon1319p2 c :=
  canon1319p2_2021_mismatched_reference_proposal_blocks_precept c
    (fun matched => mismatch matched.2)

example : ¬ PreceptReferenceReviewMatchesByCanon1319
    ⟨⟨1, 2, 3⟩, ⟨1, 4, 3⟩, ⟨1, 2, 3⟩⟩ := by
  unfold PreceptReferenceReviewMatchesByCanon1319
  decide

example : PreceptReferenceReviewMatchesByCanon1319
    ⟨⟨1, 2, 3⟩, ⟨1, 2, 3⟩, ⟨1, 2, 3⟩⟩ := ⟨rfl, rfl⟩

end ComprehensiveSemantic.Worker3
