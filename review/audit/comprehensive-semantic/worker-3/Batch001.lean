import CanonLaw.Stage4.PenalLaw

namespace ComprehensiveSemantic.Worker3
open CanonLaw.Stage4.PenalLaw

-- The original right concerns Christian faithful who have committed offenses.
example : OriginalPenalCoercionRightByCanon1311 ⟨true, true⟩ :=
  .forFaithfulOffender rfl rfl
example : ¬ OriginalPenalCoercionRightByCanon1311 ⟨true, false⟩ :=
  canon1311_1983_no_offense_blocks_this_penal_coercion_right _ rfl
example : ¬ OriginalPenalCoercionRightByCanon1311 ⟨false, true⟩ :=
  canon1311_1983_nonfaithful_actor_is_outside_this_right _ rfl

-- c.1311 §1 (2021): offender and faithful status are both essential.
example : ChurchMayCoerceByPenalSanctionByCanon1311p1 ⟨true, true⟩ := by
  simp [ChurchMayCoerceByPenalSanctionByCanon1311p1]
example : ¬ ChurchMayCoerceByPenalSanctionByCanon1311p1 ⟨false, true⟩ := by
  simp [ChurchMayCoerceByPenalSanctionByCanon1311p1]
example : ¬ ChurchMayCoerceByPenalSanctionByCanon1311p1 ⟨true, false⟩ := by
  simp [ChurchMayCoerceByPenalSanctionByCanon1311p1]

-- c.1311 §2: no necessity for an incident gives no penalty requirement.
example (c : Canon1311p2Charge) (incident : Nat) (h : ¬ c.penaltyNecessaryForIncident incident) :
    ¬ RequiredByCanon1311p2 c (.applyNecessaryPenalty incident) :=
  canon1311p2_no_necessity_gives_no_penalty_requirement c incident h
example (c : Canon1311p2Charge) (incident : Nat)
    (h : c.leadsChurch) (within : c.penalIncidentWithinCharge incident)
    (n : c.penaltyNecessaryForIncident incident) :
    RequiredByCanon1311p2 c (.applyNecessaryPenalty incident) :=
  .applyNecessaryPenalty incident h within n
example (r : Canon1311p2PenaltyResponse) (h : ¬ r.canonicalEquity) :
    ¬ Canon1311p2PenaltyObserved r := by
  intro observed
  exact h observed.2.2.1

-- c.1312 §1 (1983): principal classes and separate measures.
example : OriginalSanctionClassByCanon1312 .censure = some .medicinalCensure ∧
    OriginalSanctionClassByCanon1312 .expiatory = some .expiatoryPenalty ∧
    OriginalSanctionClassByCanon1312 .penalRemedy = none ∧
    OriginalSanctionClassByCanon1312 .penance = none := by decide

-- c.1312 §1 (2021): distinguish the two classes from other measures.
example : PrincipalClassOfSanctionByCanon1312p1 .censure = some .medicinalCensure ∧
    PrincipalClassOfSanctionByCanon1312p1 .expiatory = some .expiatoryPenalty ∧
    PrincipalClassOfSanctionByCanon1312p1 .penalRemedy = none ∧
    PrincipalClassOfSanctionByCanon1312p1 .penance = none := by decide

-- c.1312 §1 item 1 (1983): exact reference endpoints.
example : OriginalCensureReferenceByCanon1312 1331 ∧
    OriginalCensureReferenceByCanon1312 1332 ∧
    OriginalCensureReferenceByCanon1312 1333 ∧
    ¬ OriginalCensureReferenceByCanon1312 1330 ∧
    ¬ OriginalCensureReferenceByCanon1312 1334 := by
  simp [OriginalCensureReferenceByCanon1312]

-- c.1312 §1 item 1 (2021): revised explicit reference endpoints.
example : PrincipalClassOfSanctionByCanon1312p1 .censure = some .medicinalCensure := rfl
example : CensureReferenceByCanon1312p1i1 1331 ∧
    CensureReferenceByCanon1312p1i1 1332 ∧
    CensureReferenceByCanon1312p1i1 1333 ∧
    ¬ CensureReferenceByCanon1312p1i1 1330 ∧
    ¬ CensureReferenceByCanon1312p1i1 1334 := by
  simp [CensureReferenceByCanon1312p1i1]

-- c.1312 §1 item 2 (1983): exact explicit citation.
example : OriginalSanctionClassByCanon1312 .expiatory = some .expiatoryPenalty := rfl
example : OriginalExpiatoryReferenceByCanon1312 1336 ∧
    ¬ OriginalExpiatoryReferenceByCanon1312 1335 ∧
    ¬ OriginalExpiatoryReferenceByCanon1312 1337 := by
  simp [OriginalExpiatoryReferenceByCanon1312]

-- c.1312 §1 item 2 (2021): revised explicit reference.
example : PrincipalClassOfSanctionByCanon1312p1 .expiatory = some .expiatoryPenalty := rfl
example : ExpiatoryReferenceByCanon1312p1i2 1336 ∧
    ¬ ExpiatoryReferenceByCanon1312p1i2 1335 ∧
    ¬ ExpiatoryReferenceByCanon1312p1i2 1337 := by
  simp [ExpiatoryReferenceByCanon1312p1i2]

-- c.1312 §2 (1983): prospective conditions and operative gate differ.
example : OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2
    ⟨false, true, true, true⟩ := by
  simp [OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2]
example : ¬ OtherExpiatoryPenaltyPermittedByCanon1312p2
    ⟨false, true, true, true⟩ := by
  simp [OtherExpiatoryPenaltyPermittedByCanon1312p2]
example : ¬ OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2
    ⟨true, false, true, true⟩ := by
  simp [OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2]
example : ¬ OtherExpiatoryPenaltyPermittedByCanon1312p2
    ⟨true, false, true, true⟩ := by
  simp [OtherExpiatoryPenaltyPermittedByCanon1312p2,
    OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2]
example : ¬ OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2
    ⟨false, true, true, false⟩ := by
  simp [OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2]

-- c.1312 §2 (2021): positive candidate with no law, operative case and missing condition.
example : OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2
    ⟨false, true, true, true⟩ ∧
    ¬ OtherExpiatoryPenaltyPermittedByCanon1312p2 ⟨false, true, true, true⟩ :=
  canon1312p2_constitution_conditions_do_not_require_prior_enactment _ rfl rfl rfl rfl
example : OtherExpiatoryPenaltyPermittedByCanon1312p2 ⟨true, true, true, true⟩ := by
  simp [OtherExpiatoryPenaltyPermittedByCanon1312p2,
    OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2]
example : ¬ OtherExpiatoryPenaltyPermittedByCanon1312p2 ⟨true, true, false, true⟩ := by
  simp [OtherExpiatoryPenaltyPermittedByCanon1312p2,
    OtherExpiatoryPenaltySatisfiesConstitutionConditionsByCanon1312p2]

-- c.1312 §3 (1983): compare the emphasized purposes, without a permission predicate.
example : PurposeEmphasizedForPenalRemedyByCanon1312p3 = .preventOffenses ∧
    PurposeEmphasizedForPenanceByCanon1312p3 .substituteForPenalty ∧
    PurposeEmphasizedForPenanceByCanon1312p3 .increasePenalty ∧
    ¬ PurposeEmphasizedForPenanceByCanon1312p3 .preventOffenses := by
  simp [PurposeEmphasizedForPenalRemedyByCanon1312p3,
    PurposeEmphasizedForPenanceByCanon1312p3]

-- c.1312 §3 (2021): emphasis and revised explicit citations.
example : PurposeEmphasizedForPenalRemedyByCanon1312p3 = .preventOffenses := rfl
example : PurposeEmphasizedForPenanceByCanon1312p3 .substituteForPenalty ∧
    PurposeEmphasizedForPenanceByCanon1312p3 .increasePenalty := by
  simp [PurposeEmphasizedForPenanceByCanon1312p3]
example : RemedyAndPenanceReferenceByCanon1312p3 1339 ∧
    RemedyAndPenanceReferenceByCanon1312p3 1340 ∧
    ¬ RemedyAndPenanceReferenceByCanon1312p3 1338 ∧
    ¬ RemedyAndPenanceReferenceByCanon1312p3 1341 := by
  simp [RemedyAndPenanceReferenceByCanon1312p3]

-- c.1313 §1 (1983): temporal and comparison boundaries, arbitrary version IDs.
example (a b : CanonLaw.Ontology.VersionId) :
    ApplicablePenalLawByCanon1313p1 ⟨a, b, true, .earlierMoreFavorable⟩ = some a := rfl
example (a b : CanonLaw.Ontology.VersionId) :
    ApplicablePenalLawByCanon1313p1 ⟨a, b, true, .laterMoreFavorable⟩ = some b := rfl
example (a b : CanonLaw.Ontology.VersionId) :
    ApplicablePenalLawByCanon1313p1 ⟨a, b, true, .equallyFavorable⟩ = none := rfl
example (a b : CanonLaw.Ontology.VersionId) :
    ApplicablePenalLawByCanon1313p1 ⟨a, b, true, .unreviewed⟩ = none := rfl
example (a b : CanonLaw.Ontology.VersionId) :
    ApplicablePenalLawByCanon1313p1 ⟨a, b, false, .laterMoreFavorable⟩ = none := rfl

-- c.1313 §1 (2021): strict comparison only after change following commission.
example (a b : CanonLaw.Ontology.VersionId) :
    ApplicablePenalLawByCanon1313p1 ⟨a, b, true, .laterMoreFavorable⟩ = some b := rfl
example (a b : CanonLaw.Ontology.VersionId) :
    ApplicablePenalLawByCanon1313p1 ⟨a, b, true, .earlierMoreFavorable⟩ = some a := rfl
example (a b : CanonLaw.Ontology.VersionId) :
    ApplicablePenalLawByCanon1313p1 ⟨a, b, false, .earlierMoreFavorable⟩ = none := rfl
example (a b : CanonLaw.Ontology.VersionId) :
    ApplicablePenalLawByCanon1313p1 ⟨a, b, true, .unreviewed⟩ = none ∧
    ApplicablePenalLawByCanon1313p1 ⟨a, b, true, .equallyFavorable⟩ = none :=
  ⟨rfl, rfl⟩

-- c.1313 §2 (1983): each abolition route works at the effective instant.
example : PenaltyCessationGroundByCanon1313p2 ⟨true, false, 10, 10⟩ := by
  simp [PenaltyCessationGroundByCanon1313p2]
example : PenaltyCessationGroundByCanon1313p2 ⟨false, true, 10, 10⟩ := by
  simp [PenaltyCessationGroundByCanon1313p2]
example : ¬ PenaltyCessationGroundByCanon1313p2 ⟨true, true, 10, 9⟩ := by
  simp [PenaltyCessationGroundByCanon1313p2]
example : ¬ PenaltyCessationGroundByCanon1313p2 ⟨false, false, 10, 11⟩ := by
  simp [PenaltyCessationGroundByCanon1313p2]

-- c.1313 §2 (2021): separate repeal routes at/after effective instant.
example : PenaltyCessationGroundByCanon1313p2 ⟨true, false, 7, 7⟩ := by
  simp [PenaltyCessationGroundByCanon1313p2]
example : PenaltyCessationGroundByCanon1313p2 ⟨false, true, 7, 8⟩ := by
  simp [PenaltyCessationGroundByCanon1313p2]
example : ¬ PenaltyCessationGroundByCanon1313p2 ⟨false, true, 7, 6⟩ := by
  simp [PenaltyCessationGroundByCanon1313p2]
example : ¬ PenaltyCessationGroundByCanon1313p2 ⟨false, false, 7, 7⟩ := by
  simp [PenaltyCessationGroundByCanon1313p2]

-- c.1314 (1983): automatic route does not require a declared or assumed incurrence.
example : PenaltyIncurredByCanon1314
    ⟨.lataeSententiae, False, True, True, False, False, False⟩ :=
  Or.inl ⟨rfl, Or.inr True.intro, True.intro⟩
example : ¬ PenaltyIncurredByCanon1314
    ⟨.ferendaeSententiae, False, False, True, False, False, False⟩ := by
  intro h
  rcases h with auto | imposed
  · cases auto.1
  · exact imposed.2.2.2
example : ¬ AutomaticPenaltyRouteByCanon1314
    ⟨.lataeSententiae, False, False, True, False, False, False⟩ := by
  intro h
  exact h.2.1.elim id id
example : ¬ AutomaticPenaltyRouteByCanon1314
    ⟨.lataeSententiae, True, False, False, False, False, False⟩ := by
  intro h
  exact h.2.2

-- c.1314 (2021): express law or precept is enough text, when offense conditions hold.
example : PenaltyIncurredByCanon1314
    ⟨.lataeSententiae, True, False, True, False, False, False⟩ :=
  Or.inl ⟨rfl, Or.inl True.intro, True.intro⟩
example : PenaltyIncurredByCanon1314
    ⟨.lataeSententiae, False, True, True, False, False, False⟩ :=
  Or.inl ⟨rfl, Or.inr True.intro, True.intro⟩
example : ¬ ImposedPenaltyRouteByCanon1314
    ⟨.ferendaeSententiae, True, False, True, True, False, False⟩ := by
  intro route
  exact route.2.1 (Or.inl True.intro)
example : PenaltyIncurredByCanon1314
    ⟨.ferendaeSententiae, False, False, True, True, False, False⟩ :=
  Or.inr ⟨rfl, by intro h; exact h.elim id id, True.intro, True.intro⟩

-- c.1315 §1 (1983): own laws are a route, not a named second-clause target.
example : MayEnactOriginalPenalLawByCanon1315p1 ⟨true, .ownLaw, true, true, true⟩ := by
  simp [MayEnactOriginalPenalLawByCanon1315p1]
example : ¬ MayReinforceOriginalNormByCanon1315p1 ⟨true, .ownLaw, true, true, true⟩ := by
  simp [MayReinforceOriginalNormByCanon1315p1]
example : MayReinforceOriginalNormByCanon1315p1 ⟨true, .divineLaw, true, true, true⟩ := by
  simp [MayReinforceOriginalNormByCanon1315p1, MayEnactOriginalPenalLawByCanon1315p1]
example : MayReinforceOriginalNormByCanon1315p1 ⟨true, .superiorEcclesiasticalLaw, true, true, true⟩ := by
  simp [MayReinforceOriginalNormByCanon1315p1, MayEnactOriginalPenalLawByCanon1315p1]
example : ¬ MayReinforceOriginalNormByCanon1315p1 ⟨true, .divineLaw, false, true, true⟩ := by
  simp [MayReinforceOriginalNormByCanon1315p1]

-- c.1315 §1 (2021): the local proposed divine-law route, no enacted act.
example : MayAttachPenaltyToDivineLawByCanon1315p1 ⟨True, True, True⟩ :=
  .withFittingPenalty True.intro True.intro True.intro
example : ¬ MayAttachPenaltyToDivineLawByCanon1315p1 ⟨True, False, True⟩ := by
  intro h
  cases h with
  | withFittingPenalty _ divine _ => exact divine
example : ¬ MayAttachPenaltyToDivineLawByCanon1315p1 ⟨True, True, False⟩ := by
  intro h
  cases h with
  | withFittingPenalty _ _ fitting => exact fitting

-- c.1315 §2 (1983): delegated specification choice is not completed determination.
example : LawSelectedModeByCanon1315
    ⟨.original1983, .leftToPrudentJudge, False, True, True, False, True⟩ :=
  ⟨.originalJudicial, True.intro⟩
example : ¬ PenaltyDeterminedByCanon1315
    ⟨.original1983, .leftToPrudentJudge, False, True, True, False, True⟩ := by
  intro h
  exact h.2.2.1
example : PenaltyDeterminedByCanon1315
    ⟨.original1983, .fixedByLaw, True, False, False, False, False⟩ := True.intro

-- c.1315 §2 heading (2021): each branch retains the stated common gates.
example (c : LowerPenalLegislatorByCanon1315p2)
    (noConsideration : c.canon1317TakenIntoAccount = false) :
    ¬ LowerLegislatorActAllowedByCanon1315p2 c := by
  simp [LowerLegislatorActAllowedByCanon1315p2, noConsideration]
example (c : LowerPenalLegislatorByCanon1315p2)
    (notLower : c.isLowerLegislator = false) :
    ¬ LowerLegislatorActAllowedByCanon1315p2 c := by
  simp [LowerLegislatorActAllowedByCanon1315p2, notLower]

-- c.1315 §2 item 1 (2021): reinforce higher-issued law, not only penalized law.
example : LowerLegislatorActAllowedByCanon1315p2
    ⟨.penalizeSuperiorLawWithinCompetence, true, true, true, true, true, false, false, false, false, true, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]
example : ¬ LowerLegislatorActAllowedByCanon1315p2
    ⟨.penalizeSuperiorLawWithinCompetence, true, true, true, true, false, false, false, false, false, true, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]
example : ¬ LowerLegislatorActAllowedByCanon1315p2
    ⟨.penalizeSuperiorLawWithinCompetence, true, true, true, false, true, false, false, false, false, true, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]
example : ¬ LowerLegislatorActAllowedByCanon1315p2
    ⟨.penalizeSuperiorLawWithinCompetence, true, true, false, true, true, false, false, false, false, true, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]

-- c.1315 §2 item 2 (2021): existing universal-law penalty for the offense.
example (c : LowerPenalLegislatorByCanon1315p2)
    (act : c.act = .addPenaltyToUniversalLaw)
    (actor : c.isLowerLegislator = true)
    (considered : c.canon1317TakenIntoAccount = true)
    (necessary : c.proposedPenaltyNecessaryForDiscipline = true)
    (notDismissal : c.proposedPenaltyEstablishesClericalDismissal = false)
    (existing : c.universalLawHasPenaltyForOffense = true) :
    LowerLegislatorActAllowedByCanon1315p2 c := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317, act, actor, considered, necessary, notDismissal, existing]
example (c : LowerPenalLegislatorByCanon1315p2)
    (act : c.act = .addPenaltyToUniversalLaw)
    (absent : c.universalLawHasPenaltyForOffense = false) :
    ¬ LowerLegislatorActAllowedByCanon1315p2 c := by
  simp [LowerLegislatorActAllowedByCanon1315p2, act, absent]

-- c.1315 §2 item 3 (2021): both distinct modification routes.
example : LowerLegislatorActAllowedByCanon1315p2
    ⟨.determineUniversalPenalty, true, true, true, false, false, true, true, false, false, true, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]
example : LowerLegislatorActAllowedByCanon1315p2
    ⟨.makeUniversalPenaltyObligatory, true, true, true, false, false, true, false, true, false, true, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]
example : ¬ LowerLegislatorActAllowedByCanon1315p2
    ⟨.makeUniversalPenaltyObligatory, true, true, true, false, false, false, false, true, false, true, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]
example : ¬ LowerLegislatorActAllowedByCanon1315p2
    ⟨.determineUniversalPenalty, true, true, true, false, false, true, false, false, false, true, false⟩ := by
  simp [LowerLegislatorActAllowedByCanon1315p2, PenalLegislationPermittedByCanon1317]

-- c.1315 §3 (1983): gravest necessity distinguishes addition from replacement.
example : ¬ MayAddPenaltyByOriginalCanon1315p3
    ⟨true, true, true, true, false, false, true, false, true, false⟩ := by
  simp [MayAddPenaltyByOriginalCanon1315p3]
example : MayAddPenaltyByOriginalCanon1315p3
    ⟨true, true, true, true, true, false, false, false, false, false⟩ := by
  simp [MayAddPenaltyByOriginalCanon1315p3]
example : MayReplacePenaltyByOriginalCanon1315p3
    ⟨true, true, true, false, false, false, true, false, true, false⟩ := by
  simp [MayReplacePenaltyByOriginalCanon1315p3]
example : ¬ MayReplacePenaltyByOriginalCanon1315p3
    ⟨true, true, true, false, true, false, false, true, true, false⟩ := by
  simp [MayReplacePenaltyByOriginalCanon1315p3]

-- c.1315 §3 (2021): both routes, prudence separate from actual determination.
example : LawSelectedModeByCanon1315
    ⟨.revised2021, .leftToPrudentJudge, False, True, True, False, True⟩ :=
  ⟨.revisedJudicial, True.intro⟩
example : ¬ PenaltyDeterminedByCanon1315
    ⟨.revised2021, .leftToPrudentJudge, False, True, True, True, False⟩ := by
  intro h
  exact h.2.2.2
example : PenaltyDeterminedByCanon1315
    ⟨.revised2021, .leftToPrudentJudge, False, True, True, True, True⟩ :=
  ⟨True.intro, True.intro, True.intro, True.intro⟩
example : PenaltyDeterminedByCanon1315
    ⟨.revised2021, .fixedByLaw, True, False, False, False, False⟩ := True.intro

-- c.1316 (1983): feasible planned local laws versus missing plan for the matter.
example : UniformityCareRequiredByCanon1316
    ⟨.original1983, True, True, fun _ => True, fun _ => True⟩ 1 :=
  .original rfl True.intro True.intro True.intro True.intro
example : ¬ UniformityCareRequiredByCanon1316
    ⟨.original1983, True, True, fun _ => True, fun _ => False⟩ 1 := by
  intro req
  exact canon1316_original_requires_planned_penal_legislation _ 1 rfl req

-- c.1316 (2021): no original planned-legislation prerequisite.
example : UniformityCareRequiredByCanon1316
    ⟨.revised2021, True, True, fun _ => True, fun _ => False⟩ 1 :=
  .revised rfl True.intro True.intro True.intro
example : ¬ UniformityCareRequiredByCanon1316
    ⟨.revised2021, True, True, fun _ => False, fun _ => True⟩ 1 :=
  canon1316_impossibility_blocks_this_uniformity_duty _ 1 id

-- c.1317 (1983): particular-law bar cannot be displaced by necessity.
example : OriginalPenaltyLegislationPermittedByCanon1317 ⟨true, true, false⟩ :=
  .necessaryWithoutForbiddenDismissal rfl (Or.inr rfl)
example : ¬ OriginalPenaltyLegislationPermittedByCanon1317 ⟨true, true, true⟩ :=
  canon1317_1983_particular_law_cannot_establish_clerical_dismissal _ rfl rfl
example : ¬ OriginalPenaltyLegislationPermittedByCanon1317 ⟨false, false, false⟩ :=
  canon1317_1983_unnecessary_penalty_cannot_be_established _ rfl

-- c.1317 (2021): actor bar and independent necessity.
example : ¬ PenalLegislationPermittedByCanon1317 ⟨true, true, true⟩ := by
  simp [PenalLegislationPermittedByCanon1317]
example : PenalLegislationPermittedByCanon1317 ⟨true, true, false⟩ := by
  simp [PenalLegislationPermittedByCanon1317]
example : ¬ PenalLegislationPermittedByCanon1317 ⟨false, false, false⟩ := by
  simp [PenalLegislationPermittedByCanon1317]

-- c.1318 (1983): alternative grounds, cumulative censure filter.
example : PassesOriginalCanon1318Filters ⟨true, true, true, false, false, false, false⟩ := by
  simp [PassesOriginalCanon1318Filters, PassesOriginalCanon1318AutomaticFilter, PassesOriginalCanon1318CensureFilter]
example : PassesOriginalCanon1318Filters ⟨true, true, false, true, false, false, false⟩ := by
  simp [PassesOriginalCanon1318Filters, PassesOriginalCanon1318AutomaticFilter, PassesOriginalCanon1318CensureFilter]
example : ¬ PassesOriginalCanon1318Filters ⟨true, true, true, false, true, false, true⟩ := by
  simp [PassesOriginalCanon1318Filters, PassesOriginalCanon1318AutomaticFilter, PassesOriginalCanon1318CensureFilter]
example : ¬ PassesOriginalCanon1318Filters ⟨true, true, false, false, false, true, true⟩ := by
  simp [PassesOriginalCanon1318Filters, PassesOriginalCanon1318AutomaticFilter, PassesOriginalCanon1318CensureFilter]

-- c.1318 (2021): exceptional intentional offense and cumulative censure restriction.
example : PassesRevisedCanon1318Filters
    ⟨true, true, true, false, true, false, false, false⟩ := by
  simp [PassesRevisedCanon1318Filters, PassesRevisedCanon1318AutomaticFilter, PassesRevisedCanon1318CensureFilter]
example : ¬ PassesRevisedCanon1318Filters
    ⟨true, false, true, true, true, false, true, true⟩ := by
  simp [PassesRevisedCanon1318Filters, PassesRevisedCanon1318AutomaticFilter, PassesRevisedCanon1318CensureFilter]
example : ¬ PassesRevisedCanon1318Filters
    ⟨true, true, true, true, false, true, true, false⟩ := by
  simp [PassesRevisedCanon1318Filters, PassesRevisedCanon1318AutomaticFilter, PassesRevisedCanon1318CensureFilter]
example : PassesRevisedCanon1318Filters
    ⟨true, true, true, true, false, true, true, true⟩ := by
  simp [PassesRevisedCanon1318Filters, PassesRevisedCanon1318AutomaticFilter, PassesRevisedCanon1318CensureFilter]

-- c.1319 §1 (1983): all three authority/penalty gates for proposed threat.
example (c : Canon1319OriginalPreceptCase)
    (competence : c.externalForumPreceptCompetence = true)
    (determinate : c.penaltyDeterminate = true)
    (notPerpetual : c.penaltyPerpetualExpiatory = false) :
    OriginalPreceptThreatPermittedByCanon1319p1 c :=
  ⟨competence, determinate, notPerpetual⟩
example (c : Canon1319OriginalPreceptCase)
    (outside : c.externalForumPreceptCompetence = false) :
    ¬ OriginalPreceptThreatPermittedByCanon1319p1 c := by
  simp [OriginalPreceptThreatPermittedByCanon1319p1, outside]

-- c.1319 §1 (2021): explicit conformity and inclusive cited range.
example (c : PenalPreceptByCanon1319)
    (nonconforming : c.preceptConformsToCanons48Through58 = false) :
    ¬ PenalPreceptAllowedByCanon1319p1 c := by
  simp [PenalPreceptAllowedByCanon1319p1, nonconforming]
example : PreceptGovernanceReferenceByCanon1319p1 48 ∧
    PreceptGovernanceReferenceByCanon1319p1 58 ∧
    ¬ PreceptGovernanceReferenceByCanon1319p1 47 ∧
    ¬ PreceptGovernanceReferenceByCanon1319p1 59 := by
  simp [PreceptGovernanceReferenceByCanon1319p1]

-- c.1319 §2 (1983): mature consideration necessary and particular-law restriction retained.
example (c : Canon1319OriginalPreceptCase) (notConsidered : c.matureConsideration = false) :
    ¬ OriginalPreceptIssueConditionsByCanon1319p2 c := by
  simp [OriginalPreceptIssueConditionsByCanon1319p2, notConsidered]
example (c : Canon1319OriginalPreceptCase) (h : OriginalPreceptIssueConditionsByCanon1319p2 c) :
    PassesOriginalCanon1318Filters c.proposedPenalty := h.2.2.2.2.1

-- c.1319 §2 (2021): mature consideration required, referenced local filters conditional.
example : PenalPreceptAllowedByCanon1319p2
    ⟨true, true, true, false, true, ⟨true, true, false⟩,
      ⟨false, false, false, false, false, false, false, false⟩, ⟨⟨1, 2, 3⟩, ⟨1, 2, 3⟩, ⟨1, 2, 3⟩⟩⟩ := by
  simp [PenalPreceptAllowedByCanon1319p2, PenalPreceptAllowedByCanon1319p1,
    PenalLegislationPermittedByCanon1317, PassesRevisedCanon1318Filters,
    PassesRevisedCanon1318AutomaticFilter, PassesRevisedCanon1318CensureFilter,
    PreceptReferenceReviewMatchesByCanon1319]
example : ¬ PenalPreceptAllowedByCanon1319p2
    ⟨true, true, true, false, false, ⟨true, true, false⟩,
      ⟨false, false, false, false, false, false, false, false⟩, ⟨⟨1, 2, 3⟩, ⟨1, 2, 3⟩, ⟨1, 2, 3⟩⟩⟩ := by
  simp [PenalPreceptAllowedByCanon1319p2]
example : ¬ PenalPreceptAllowedByCanon1319p2
    ⟨true, true, true, false, true, ⟨true, true, true⟩,
      ⟨false, false, false, false, false, false, false, false⟩, ⟨⟨1, 2, 3⟩, ⟨1, 2, 3⟩, ⟨1, 2, 3⟩⟩⟩ := by
  simp [PenalPreceptAllowedByCanon1319p2, PenalLegislationPermittedByCanon1317]
example : ¬ PenalPreceptAllowedByCanon1319p2
    ⟨true, true, true, false, true, ⟨true, true, false⟩,
      ⟨false, false, false, false, false, true, false, true⟩, ⟨⟨1, 2, 3⟩, ⟨1, 2, 3⟩, ⟨1, 2, 3⟩⟩⟩ := by
  simp [PenalPreceptAllowedByCanon1319p2, PassesRevisedCanon1318Filters,
    PassesRevisedCanon1318CensureFilter]

-- c.1320 (1983): this matter's subjection, no actual sanction premise.
example : LocalOrdinaryMayImposePenaltyByCanon1320 ⟨true⟩ := rfl
example : ¬ LocalOrdinaryMayImposePenaltyByCanon1320 ⟨false⟩ := by
  simp [LocalOrdinaryMayImposePenaltyByCanon1320]

-- c.1320 (2021): authority follows matter-specific subjection only.
example (c : ReligiousPenalCompetenceByCanon1320)
    (subject : c.religiousPersonSubjectToLocalOrdinaryInThisMatter = true) :
    LocalOrdinaryMayImposePenaltyByCanon1320 c := subject
example (c : ReligiousPenalCompetenceByCanon1320)
    (notSubject : c.religiousPersonSubjectToLocalOrdinaryInThisMatter = false) :
    ¬ LocalOrdinaryMayImposePenaltyByCanon1320 c :=
  canon1320_no_subjection_no_local_ordinary_penal_competence c notSubject

-- c.1321 §1 (1983): proof blocks adjudication; absent grave imputability blocks substantive threshold.
example (c : OffenseAssessment) (noProof : ¬ c.evidenceEstablishesExternalViolation) :
    ¬ AdjudicativePunishmentScreenByOriginalCanon1321p1 c := by
  intro h
  exact noProof h.2
example (c : OffenseAssessment) (noGrave : ¬ c.gravelyImputable) :
    ¬ SubstantivePunishmentThresholdByOriginalCanon1321p1 c := by
  intro h
  exact noGrave h.2.1

-- c.1321 §1 (2021): proof threshold changes presumption, not penalty.
example : InnocenceStatusByCanon1321p1 false = .presumedInnocent := rfl
example : InnocenceStatusByCanon1321p1 true = .presumptionRebuttedByProof := rfl

-- c.1321 §2 (1983): distinct deliberate and special omission routes.
example : BoundByOriginalCanon1321p2 ⟨true, true, false, false⟩ := by
  simp [BoundByOriginalCanon1321p2, BoundByPenaltyByCanon1321p3]
example : ¬ BoundByOriginalCanon1321p2 ⟨true, false, true, false⟩ := by
  simp [BoundByOriginalCanon1321p2, BoundByPenaltyByCanon1321p3]
example : BoundByOriginalCanon1321p2 ⟨true, false, true, true⟩ := by
  simp [BoundByOriginalCanon1321p2, BoundByPenaltyByCanon1321p3]
example : ¬ BoundByOriginalCanon1321p2 ⟨false, true, false, false⟩ := by
  simp [BoundByOriginalCanon1321p2, BoundByPenaltyByCanon1321p3]

-- c.1321 §2 (2021): distinct adjudicative proof and substantive grave imputability.
example (c : OffenseAssessment) (noProof : ¬ c.evidenceEstablishesExternalViolation) :
    ¬ AdjudicativePunishmentScreenByCanon1321p2 c := by
  intro h
  exact noProof h.2
example (c : OffenseAssessment) (noGrave : ¬ c.gravelyImputable) :
    ¬ SubstantivePunishmentThresholdByCanon1321p2 c := by
  intro h
  exact noGrave h.2.1

-- c.1321 §3 (1983): presumption requires established violation, can be rebutted.
example (c : OffenseAssessment) (v : ExternalViolationEstablishedByCanon1321 c)
    (noContrary : ¬ c.contraryEvidenceRebuttingImputability) :
    OriginalCanon1321p3Presumption c := ⟨v, noContrary⟩
example (c : OffenseAssessment) (contrary : c.contraryEvidenceRebuttingImputability) :
    ¬ OriginalCanon1321p3Presumption c := by
  intro h
  exact h.2 contrary
example (c : OffenseAssessment) (notViolation : ¬ ExternalViolationEstablishedByCanon1321 c) :
    ¬ OriginalCanon1321p3Presumption c := by
  intro h
  exact notViolation h.1

-- c.1321 §3 (2021): special exception does not create liability alone.
example : ¬ BoundByPenaltyByCanon1321p3 ⟨true, false, false, true⟩ := by
  simp [BoundByPenaltyByCanon1321p3]
example : BoundByPenaltyByCanon1321p3 ⟨true, true, false, false⟩ := by
  simp [BoundByPenaltyByCanon1321p3]
example : BoundByPenaltyByCanon1321p3 ⟨true, false, true, true⟩ := by
  simp [BoundByPenaltyByCanon1321p3]
example : ¬ BoundByPenaltyByCanon1321p3 ⟨true, false, true, false⟩ := by
  simp [BoundByPenaltyByCanon1321p3]

-- c.1321 §4 (2021): status boundary independent of actual guilt.
example : ImputabilityStatusByCanon1321p4 false false = .notPresumed := rfl
example : ImputabilityStatusByCanon1321p4 true true = .presumptionRebutted := rfl
example : ImputabilityStatusByCanon1321p4 true false = .presumedFromExternalViolation := rfl
example (c : OffenseAssessment) (contrary : c.contraryEvidenceRebuttingImputability) :
    ¬ ImputabilityPresumedByCanon1321p4 c := by
  intro h
  exact h.2 contrary

-- c.1322 (1983): apparent sanity cannot negate habitual lack of reason.
example : HabitualIncapacityGroundByCanon1322 ⟨true, true⟩ := rfl
example : HabitualIncapacityGroundByCanon1322 ⟨true, false⟩ := rfl
example : ¬ PassesHabitualCapacityGateByCanon1322 ⟨true, true⟩ := by
  simp [PassesHabitualCapacityGateByCanon1322, HabitualIncapacityGroundByCanon1322]
example : PassesHabitualCapacityGateByCanon1322 ⟨false, true⟩ := by
  simp [PassesHabitualCapacityGateByCanon1322, HabitualIncapacityGroundByCanon1322]

-- c.1322 (2021): both appearances preserve the ground, absence only passes this gate.
example : HabitualIncapacityGroundByCanon1322 ⟨true, true⟩ := rfl
example : ¬ PassesHabitualCapacityGateByCanon1322 ⟨true, false⟩ := by
  simp [PassesHabitualCapacityGateByCanon1322, HabitualIncapacityGroundByCanon1322]
example : PassesHabitualCapacityGateByCanon1322 ⟨false, false⟩ := by
  simp [PassesHabitualCapacityGateByCanon1322, HabitualIncapacityGroundByCanon1322]

-- c.1323 heading (1983): any individual ground is enough to exclude local gate.
example (a : OffenseAssessment) (g : Canon1323OriginalExemptionGrounds)
    (age : ExemptFromPenaltyByCanon1323 g.age) :
    ¬ PunishableAfterOriginalCanon1323Review a g := by
  intro h
  exact h.2 (Or.inl age)
example (a : OffenseAssessment) (g : Canon1323OriginalExemptionGrounds)
    (ignorance : IgnoranceExemptionByCanon1323i2 g.ignorance) :
    ¬ PunishableAfterOriginalCanon1323Review a g := by
  intro h
  exact h.2 (Or.inr (Or.inl ignorance))

end ComprehensiveSemantic.Worker3
