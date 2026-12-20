import CanonLaw.Stage4.PenalLaw

namespace ComprehensiveSemantic.Worker3
open CanonLaw.Stage4.PenalLaw

-- c.1326 §1 item3 (2021): foreseen event and omitted diligent precautions.
example (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (prescribed : c.penaltyEstablishedForCulpableOffense = true)
    (foreseen : c.eventForeseen = true)
    (omitted : c.omittedAvoidancePrecautionsAnyDiligentPersonWouldTake = true) :
    RevisedMustIncreasePenaltyByCanon1326p1 c :=
  canon1326p1i3_2021_foreseen_culpable_result_requires_aggravation
    c context prescribed foreseen omitted
example (c : AggravatingFactsByCanon1326p1)
    (noOmission : c.omittedAvoidancePrecautionsAnyDiligentPersonWouldTake = false) :
    ¬ ForeseenCulpableOffenseGroundByCanon1326p1i3 c := by
  simp [ForeseenCulpableOffenseGroundByCanon1326p1i3, noOmission]
example (c : AggravatingFactsByCanon1326p1)
    (noPenalty : c.penaltyEstablishedForCulpableOffense = false) :
    ¬ ForeseenCulpableOffenseGroundByCanon1326p1i3 c := by
  simp [ForeseenCulpableOffenseGroundByCanon1326p1i3, noPenalty]
example (c : AggravatingFactsByCanon1326p1) (noForesight : c.eventForeseen = false) :
    ¬ ForeseenCulpableOffenseGroundByCanon1326p1i3 c := by
  simp [ForeseenCulpableOffenseGroundByCanon1326p1i3, noForesight]

-- c.1326 §1 item4 (2021): actual offense state or passion causation.
example (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (state : c.offendedInIntoxication = true)
    (intent : c.intoxicationDeliberatelySoughtToExcuseOffense = true) :
    RevisedMustIncreasePenaltyByCanon1326p1 c :=
  canon1326p1i4_2021_sought_disturbance_or_voluntary_passion_requires_aggravation
    c context (Or.inl ⟨state, Or.inr intent⟩)
example (c : AggravatingFactsByCanon1326p1)
    (state : c.offendedInOtherMentalDisturbance = true)
    (intent : c.otherDisturbanceDeliberatelySoughtToCommitOffense = true) :
    DeliberateDisturbanceOrPassionGroundByCanon1326p1i4 c :=
  Or.inr (Or.inl ⟨state, Or.inl intent⟩)
example (c : AggravatingFactsByCanon1326p1)
    (cause : c.offendedBecauseOfPassion = true)
    (voluntary : c.thatPassionVoluntarilyNourished = true) :
    DeliberateDisturbanceOrPassionGroundByCanon1326p1i4 c :=
  Or.inr (Or.inr ⟨cause, Or.inr voluntary⟩)
example (c : AggravatingFactsByCanon1326p1)
    (noIntoxication : c.offendedInIntoxication = false)
    (noDisturbance : c.offendedInOtherMentalDisturbance = false)
    (noPassionCause : c.offendedBecauseOfPassion = false) :
    ¬ DeliberateDisturbanceOrPassionGroundByCanon1326p1i4 c :=
  canon1326p1i4_2021_absent_offense_state_or_causal_passion_no_fourth_ground
    c noIntoxication noDisturbance noPassionCause
example (c : AggravatingFactsByCanon1326p1)
    (noIntoxicationIntent : c.intoxicationDeliberatelySoughtToCommitOffense = false)
    (noExcuseIntent : c.intoxicationDeliberatelySoughtToExcuseOffense = false)
    (noOtherDisturbance : c.offendedInOtherMentalDisturbance = false)
    (noPassionCause : c.offendedBecauseOfPassion = false) :
    ¬ DeliberateDisturbanceOrPassionGroundByCanon1326p1i4 c := by
  simp [DeliberateDisturbanceOrPassionGroundByCanon1326p1i4,
    noIntoxicationIntent, noExcuseIntent, noOtherDisturbance, noPassionCause]

-- c.1326 §2 (1983): permission of either extra measure under the actual original case.
example (c : AggravatingFactsByCanon1326p1)
    (offense : c.delictEstablished) (prescribed : c.prescribedPenaltyEstablished)
    (ground : OriginalAggravatingGroundByCanon1326p1 c) :
    OriginalAdditionalMeasurePermittedByCanon1326p2 c .lataeSententiae .addPenalty ∧
      OriginalAdditionalMeasurePermittedByCanon1326p2 c .lataeSententiae .addPenance :=
  canon1326p2_1983_automatic_penalty_with_original_ground_allows_addition
    c .lataeSententiae offense prescribed ground rfl
example (c : AggravatingFactsByCanon1326p1)
    (noPenalty : ¬ c.prescribedPenaltyEstablished) :
    ¬ OriginalAdditionalPenaltyOrPenanceByCanon1326p2 c .lataeSententiae :=
  canon1326p2_1983_no_established_prescribed_penalty_no_addition_ground
    c .lataeSententiae noPenalty
example (c : AggravatingFactsByCanon1326p1)
    (noOffense : ¬ c.delictEstablished) :
    ¬ OriginalAdditionalPenaltyOrPenanceByCanon1326p2 c .lataeSententiae := by
  intro allowed
  exact noOffense allowed.1
example (c : AggravatingFactsByCanon1326p1) :
    ¬ OriginalAdditionalPenaltyOrPenanceByCanon1326p2 c .ferendaeSententiae := by
  intro allowed
  cases allowed.2.2.2

-- c.1326 §2 (2021): all revised listed grounds, including the fourth.
example (c : AggravatedPenaltyByCanon1326)
    (offense : c.facts.delictEstablished) (prescribed : c.facts.prescribedPenaltyEstablished)
    (fourth : DeliberateDisturbanceOrPassionGroundByCanon1326p1i4 c.facts)
    (automatic : c.prescribedMode = .lataeSententiae) :
    RevisedAdditionalMeasurePermittedByCanon1326p2 c .addPenalty ∧
      RevisedAdditionalMeasurePermittedByCanon1326p2 c .addPenance :=
  canon1326p2_listed_aggravation_allows_additional_penalty_or_penance c offense prescribed
    (Or.inr (Or.inr (Or.inr fourth))) automatic
example (c : AggravatedPenaltyByCanon1326)
    (notAutomatic : ¬ (c.prescribedMode = .lataeSententiae)) :
    ¬ AdditionalPenaltyOrPenancePermittedByCanon1326p2 c :=
  canon1326p2_nonautomatic_penalty_is_outside_this_additive_rule c notAutomatic
example (c : AggravatedPenaltyByCanon1326) (noPenalty : ¬ c.facts.prescribedPenaltyEstablished) :
    ¬ AdditionalPenaltyOrPenancePermittedByCanon1326p2 c :=
  canon1326p2_2021_no_prescribed_penalty_no_addition_rule c noPenalty
example (c : AggravatedPenaltyByCanon1326) (noOffense : ¬ c.facts.delictEstablished) :
    ¬ AdditionalPenaltyOrPenancePermittedByCanon1326p2 c := by
  intro h
  exact noOffense h.1.1

-- c.1326 §3 (2021): source-relative conversion from prescribed facultative status.
example (c : AggravatedPenaltyByCanon1326)
    (sameCase : RevisedAggravatedCaseByCanon1326 c)
    (facultative : c.prescribedPenaltyFacultative = true) :
    FacultativePenaltyBecomesMandatoryByCanon1326p3 c :=
  canon1326p3_listed_aggravation_converts_facultative_penalty_to_mandatory
    c sameCase facultative
example (c : AggravatedPenaltyByCanon1326)
    (noPenalty : ¬ c.facts.prescribedPenaltyEstablished) :
    ¬ FacultativePenaltyBecomesMandatoryByCanon1326p3 c :=
  canon1326p3_no_prescribed_penalty_no_facultative_conversion c noPenalty
example (c : AggravatedPenaltyByCanon1326)
    (notFacultative : c.prescribedPenaltyFacultative = false) :
    ¬ FacultativePenaltyBecomesMandatoryByCanon1326p3 c :=
  canon1326p3_nonfacultative_penalty_no_conversion_under_this_rule c notFacultative
example (c : AggravatedPenaltyByCanon1326)
    (noGround : ¬ AggravatingCircumstanceByCanon1326p1 c.facts) :
    ¬ FacultativePenaltyBecomesMandatoryByCanon1326p3 c :=
  canon1326p3_no_listed_aggravation_does_not_make_optional_penalty_mandatory c noGround

-- c.1327 (1983): first sentence beyond-cases filter does not migrate to precepts.
example : OriginalCircumstanceRuleAuthorizedByCanon1327
    ⟨⟨.penalPrecept, .mitigating, true⟩, .individualOffense, false⟩ :=
  canon1327_1983_precept_own_penalty_route _ rfl rfl
example : ¬ OriginalCircumstanceRuleAuthorizedByCanon1327
    ⟨⟨.penalPrecept, .aggravating, false⟩, .generalNorm, true⟩ := by
  simp [OriginalCircumstanceRuleAuthorizedByCanon1327, CircumstanceRuleAuthorizedByCanon1327]
example : ¬ OriginalCircumstanceRuleAuthorizedByCanon1327
    ⟨⟨.particularLaw, .exempting, true⟩, .individualOffense, false⟩ := by
  simp [OriginalCircumstanceRuleAuthorizedByCanon1327, CircumstanceRuleAuthorizedByCanon1327]
example : OriginalCircumstanceRuleAuthorizedByCanon1327
    ⟨⟨.particularLaw, .aggravating, false⟩, .generalNorm, true⟩ :=
  canon1327_1983_particular_law_may_add_each_effect_in_either_form _ rfl rfl

-- c.1327 (2021): only law route requires additional cases; both law forms.
example : CircumstanceRuleAuthorizedByCanon1327
    ⟨⟨.particularLaw, .exempting, false⟩, .generalNorm, true⟩ :=
  canon1327_2021_particular_law_may_add_each_effect_in_either_form _ rfl rfl
example : CircumstanceRuleAuthorizedByCanon1327
    ⟨⟨.particularLaw, .mitigating, false⟩, .individualOffense, true⟩ :=
  canon1327_2021_particular_law_may_add_each_effect_in_either_form _ rfl rfl
example : ¬ CircumstanceRuleAuthorizedByCanon1327
    ⟨⟨.particularLaw, .aggravating, true⟩, .generalNorm, false⟩ := by
  simp [CircumstanceRuleAuthorizedByCanon1327]
example : CircumstanceRuleAuthorizedByCanon1327
    ⟨⟨.penalPrecept, .aggravating, true⟩, .individualOffense, false⟩ :=
  canon1327_2021_precept_own_penalty_route _ rfl rfl
example : ¬ CircumstanceRuleAuthorizedByCanon1327
    ⟨⟨.penalPrecept, .mitigating, false⟩, .generalNorm, true⟩ := by
  simp [CircumstanceRuleAuthorizedByCanon1327]

-- c.1328 §1 (1983): exclusion from prescribed completed-offense penalty only.
example (c : AttemptedOffenseByCanon1328)
    (act : c.actDirectedToCommittingOffense = true)
    (notCompleted : c.offenseCompleted = false)
    (againstWill : c.failureToCompleteWasAgainstActorWill = true)
    (prescribed : c.completedOffensePenaltyPrescribed = true)
    (noLaw : c.applicableLawProvidesOtherwiseForThisAttempt = false)
    (noPrecept : c.applicablePreceptProvidesOtherwiseForThisAttempt = false) :
    FailedAttemptProtectedByCanon1328p1 c :=
  canon1328p1_uncompleted_attempt_not_penalized_as_completed_without_exception
    c (Or.inl act) notCompleted againstWill prescribed noLaw noPrecept
example (c : AttemptedOffenseByCanon1328)
    (law : c.applicableLawProvidesOtherwiseForThisAttempt = true) :
    ¬ FailedAttemptProtectedByCanon1328p1 c :=
  canon1328p1_applicable_contrary_law_or_precept_blocks_this_exclusion c (Or.inl law)
example (c : AttemptedOffenseByCanon1328)
    (precept : c.applicablePreceptProvidesOtherwiseForThisAttempt = true) :
    ¬ FailedAttemptProtectedByCanon1328p1 c :=
  canon1328p1_applicable_contrary_law_or_precept_blocks_this_exclusion c (Or.inr precept)
example (c : AttemptedOffenseByCanon1328)
    (noAct : c.actDirectedToCommittingOffense = false)
    (noOmission : c.omissionDirectedToCommittingOffense = false) :
    ¬ FailedAttemptProtectedByCanon1328p1 c := by
  simp [FailedAttemptProtectedByCanon1328p1, ActOrOmissionDirectedToOffenseByCanon1328,
    noAct, noOmission]

-- c.1328 §1 (2021): directed omission and involuntary noncompletion.
example (c : AttemptedOffenseByCanon1328)
    (omission : c.omissionDirectedToCommittingOffense = true)
    (notCompleted : c.offenseCompleted = false)
    (againstWill : c.failureToCompleteWasAgainstActorWill = true)
    (prescribed : c.completedOffensePenaltyPrescribed = true)
    (noLaw : c.applicableLawProvidesOtherwiseForThisAttempt = false)
    (noPrecept : c.applicablePreceptProvidesOtherwiseForThisAttempt = false) :
    FailedAttemptProtectedByCanon1328p1 c :=
  canon1328p1_uncompleted_attempt_not_penalized_as_completed_without_exception
    c (Or.inr omission) notCompleted againstWill prescribed noLaw noPrecept
example (c : AttemptedOffenseByCanon1328)
    (voluntary : c.failureToCompleteWasAgainstActorWill = false) :
    ¬ FailedAttemptProtectedByCanon1328p1 c :=
  canon1328p1_voluntary_failure_does_not_meet_involuntary_attempt_protection c voluntary
example (c : AttemptedOffenseByCanon1328) (completed : c.offenseCompleted = true) :
    ¬ FailedAttemptProtectedByCanon1328p1 c := by
  simp [FailedAttemptProtectedByCanon1328p1, completed]
example (c : AttemptedOffenseByCanon1328)
    (noPrescription : c.completedOffensePenaltyPrescribed = false) :
    ¬ FailedAttemptProtectedByCanon1328p1 c := by
  simp [FailedAttemptProtectedByCanon1328p1, noPrescription]

-- c.1328 §2 (1983): actual attempt and natural tendency refer to the same act or omission.
example (c : AttemptedOffenseByCanon1328)
    (notCompleted : c.offenseCompleted = false)
    (act : c.actDirectedToCommittingOffense = true)
    (natural : c.directedActNaturallyLeadsToExecution = true)
    (notDesisted : c.spontaneouslyDesistedFromStartedExecution = false) :
    AttemptResponsePermittedByCanon1328p2 c .penalRemedy ∧
      AttemptResponsePermittedByCanon1328p2 c .penance :=
  canon1328p2_attempt_permits_either_remedy_or_penance c
    ⟨notCompleted, Or.inl ⟨act, natural⟩⟩ notDesisted
example (c : AttemptedOffenseByCanon1328)
    (completed : c.offenseCompleted = true) :
    ¬ PenalRemedyOrPenancePossibleByCanon1328p2 c ∧
      ¬ LesserPenaltyPossibleOnHarmByCanon1328p2 c :=
  canon1328p2_completed_offense_is_outside_attempt_response_routes c completed
example (c : AttemptedOffenseByCanon1328)
    (noActNature : c.directedActNaturallyLeadsToExecution = false)
    (noOmission : c.omissionDirectedToCommittingOffense = false) :
    ¬ AttemptExecutionGroundByCanon1328p2 c := by
  simp [AttemptExecutionGroundByCanon1328p2, noActNature, noOmission]
example (c : AttemptedOffenseByCanon1328)
    (directed : AttemptExecutionGroundByCanon1328p2 c)
    (desisted : c.spontaneouslyDesistedFromStartedExecution = true)
    (scandal : c.scandalResultedFromThisAttempt = true)
    (prescribed : c.completedOffensePenaltyPrescribed = true) :
    LesserPenaltyPossibleOnHarmByCanon1328p2 c ∧
      ¬ PenalRemedyOrPenancePossibleByCanon1328p2 c :=
  canon1328p2_harm_after_desistance_allows_lesser_route_and_blocks_remedy_or_penance
    c directed desisted (Or.inl scandal) prescribed
example (c : LesserPenaltyChoiceByCanon1328p2)
    (notLighter : c.selectedPenaltyLighterThanCompletedPenalty = false) :
    ¬ LesserPenaltyChoicePermittedByCanon1328p2 c :=
  canon1328p2_non_lighter_penalty_is_outside_the_harm_route c notLighter

-- c.1328 §2 (2021): independently verify omission route and qualifying danger.
example (c : AttemptedOffenseByCanon1328)
    (notCompleted : c.offenseCompleted = false)
    (omission : c.omissionDirectedToCommittingOffense = true)
    (natural : c.directedOmissionNaturallyLeadsToExecution = true) :
    AttemptExecutionGroundByCanon1328p2 c :=
  ⟨notCompleted, Or.inr ⟨omission, natural⟩⟩
example (c : AttemptedOffenseByCanon1328)
    (directed : AttemptExecutionGroundByCanon1328p2 c)
    (danger : c.qualifyingDangerResultedFromThisAttempt = true)
    (prescribed : c.completedOffensePenaltyPrescribed = true) :
    LesserPenaltyPossibleOnHarmByCanon1328p2
      {c with spontaneouslyDesistedFromStartedExecution := true} ∧
      LesserPenaltyPossibleOnHarmByCanon1328p2
      {c with spontaneouslyDesistedFromStartedExecution := false} :=
  canon1328p2_harm_route_is_available_with_either_desistance_status
    c directed (Or.inr (Or.inr danger)) prescribed
example (c : AttemptedOffenseByCanon1328)
    (desisted : c.spontaneouslyDesistedFromStartedExecution = true)
    (noHarm : ¬ ResultingHarmGroundByCanon1328p2 c) :
    ¬ PenalRemedyOrPenancePossibleByCanon1328p2 c ∧
      ¬ LesserPenaltyPossibleOnHarmByCanon1328p2 c :=
  canon1328p2_voluntary_desistance_without_harm_blocks_this_penal_remedy_route c desisted noHarm
example (c : LesserPenaltyChoiceByCanon1328p2) (notJust : c.justPenaltySelected = false) :
    ¬ LesserPenaltyChoicePermittedByCanon1328p2 c := by
  simp [LesserPenaltyChoicePermittedByCanon1328p2, notJust]

-- c.1329 §1 (1983): real participation and actual constituted penalty.
example (c : AccompliceAssessmentByCanon1329)
    (participant : c.participatesInOffense = true)
    (plan : c.commonPlanToCommitOffense = true)
    (unlisted : c.expresslyNamedInLawOrPrecept = false)
    (prescribed : c.principalPenaltyConstitutedForOffense = true)
    (mode : c.principalPenaltyMode = .ferendaeSententiae) :
    FerendaeAccomplicePenaltyRequiredByCanon1329p1 c :=
  canon1329p1_1983_established_case_requires_ferendae_penalty
    c participant plan unlisted prescribed mode
example (c : AccompliceAssessmentByCanon1329) (noParticipant : c.participatesInOffense = false) :
    ¬ FerendaeAccomplicePenaltyRequiredByCanon1329p1 c :=
  canon1329p1_1983_participation_and_constituted_principal_penalty_required c (Or.inl noParticipant)
example (c : AccompliceAssessmentByCanon1329) (noPenalty : c.principalPenaltyConstitutedForOffense = false) :
    ¬ FerendaeAccomplicePenaltyRequiredByCanon1329p1 c :=
  canon1329p1_1983_participation_and_constituted_principal_penalty_required c (Or.inr noPenalty)
example : AccomplicePenaltySelectionWithinScopeByCanon1329p1 .samePrincipalPenalty :=
  Or.inl rfl
example : AccomplicePenaltySelectionWithinScopeByCanon1329p1 .otherPenaltyEqualGravity :=
  Or.inr (Or.inl rfl)
example : AccomplicePenaltySelectionWithinScopeByCanon1329p1 .otherPenaltyLesserGravity :=
  Or.inr (Or.inr rfl)
example : ¬ AccomplicePenaltySelectionWithinScopeByCanon1329p1 .comparisonNotEstablished := by
  simp [AccomplicePenaltySelectionWithinScopeByCanon1329p1]
example (c : OriginalCanon1329Outcome) (graver : c.reviewedSelection = .otherPenaltyGreaterGravity) :
    ¬ OriginalFerendaeAccomplicePenaltyByCanon1329p1 c :=
  canon1329p1_1983_graver_accomplice_penalty_is_outside_this_route c graver

-- c.1329 §1 (2021): explicit subjection and same/equal/lower selection.
example (c : AccompliceAssessmentByCanon1329)
    (participant : c.participatesInOffense = true)
    (plan : c.commonPlanToCommitOffense = true)
    (unlisted : c.expresslyNamedInLawOrPrecept = false)
    (prescribed : c.principalPenaltyConstitutedForOffense = true)
    (mode : c.principalPenaltyMode = .ferendaeSententiae) :
    FerendaeAccomplicePenaltyRequiredByCanon1329p1 c :=
  canon1329p1_2021_established_case_requires_ferendae_penalty
    c participant plan unlisted prescribed mode
example (c : AccompliceAssessmentByCanon1329)
    (named : c.expresslyNamedInLawOrPrecept = true) :
    ¬ FerendaeAccomplicePenaltyRequiredByCanon1329p1 c := by
  simp [FerendaeAccomplicePenaltyRequiredByCanon1329p1, named]
example (c : AccompliceOutcomeByCanon1329p1)
    (required : FerendaeAccomplicePenaltyRequiredByCanon1329p1 c.facts)
    (lesser : c.reviewedSelection = .otherPenaltyLesserGravity) :
    FerendaeAccompliceSelectionCompliesByCanon1329p1 c :=
  canon1329p1_2021_established_case_and_within_scope_selection_complies
    c required (Or.inr (Or.inr lesser))
example (c : AccompliceOutcomeByCanon1329p1)
    (graver : c.reviewedSelection = .otherPenaltyGreaterGravity) :
    ¬ FerendaeAccompliceSelectionCompliesByCanon1329p1 c :=
  canon1329p1_2021_graver_selection_outside_route c graver

-- c.1329 §2 (1983): established actual case and distinct optional fallback.
example (c : AccompliceAssessmentByCanon1329)
    (sourceCase : UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c)
    (indispensable : c.offenseWouldHaveOccurredWithoutAccomplice = false)
    (suitable : c.penaltyByNatureCanAffectAccomplice = true) :
    OriginalLataeAccomplicePenaltyByCanon1329p2 c :=
  canon1329p2_1983_indispensable_suitable_cooperator_incurs_automatic_penalty
    c sourceCase indispensable suitable
example (c : AccompliceAssessmentByCanon1329)
    (sourceCase : UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c)
    (unsuitable : c.penaltyByNatureCanAffectAccomplice = false) :
    OriginalFerendaeFallbackPermittedByCanon1329p2 c :=
  canon1329p2_1983_unsuitable_automatic_penalty_has_imposed_fallback c sourceCase unsuitable
example (c : AccompliceAssessmentByCanon1329)
    (sourceCase : UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c)
    (nonessential : c.offenseWouldHaveOccurredWithoutAccomplice = true) :
    OriginalFerendaeFallbackPermittedByCanon1329p2 c :=
  canon1329p2_1983_nonessential_cooperator_has_imposed_fallback c sourceCase nonessential
example (c : AccompliceAssessmentByCanon1329) (none : c.penaltyAttachedToOffense = false) :
    ¬ OriginalLataeAccomplicePenaltyByCanon1329p2 c ∧
      ¬ OriginalFerendaeFallbackPermittedByCanon1329p2 c :=
  canon1329p2_1983_no_attached_penalty_no_incurrence_or_fallback c none
example (c : AccompliceAssessmentByCanon1329) (notCommitted : c.offenseWasCommitted = false) :
    ¬ UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c := by
  simp [UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2, notCommitted]

-- c.1329 §2 (2021): explicit attached automatic penalty and optional fallback.
example (c : AccompliceAssessmentByCanon1329)
    (sourceCase : UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c)
    (essential : c.offenseWouldHaveOccurredWithoutAccomplice = false)
    (suitable : c.penaltyByNatureCanAffectAccomplice = true) :
    UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2 c :=
  canon1329p2_2021_indispensable_suitable_cooperator_has_automatic_incurrence_ground
    c sourceCase essential suitable
example (c : AccompliceAssessmentByCanon1329)
    (sourceCase : UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c)
    (nonessential : c.offenseWouldHaveOccurredWithoutAccomplice = true) :
    FerendaeFallbackPermittedByCanon1329p2 c ∧
      ¬ UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2 c :=
  ⟨canon1329p2_2021_nonessential_or_unsuitable_cooperator_has_permissive_fallback
      c sourceCase (Or.inl nonessential),
    canon1329p2_nonessential_cooperation_excludes_this_automatic_ground c nonessential⟩
example (c : AccompliceAssessmentByCanon1329)
    (sourceCase : UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c)
    (unsuitable : c.penaltyByNatureCanAffectAccomplice = false) :
    FerendaeFallbackPermittedByCanon1329p2 c :=
  canon1329p2_2021_nonessential_or_unsuitable_cooperator_has_permissive_fallback
    c sourceCase (Or.inr unsuitable)
example (c : AccompliceAssessmentByCanon1329) (notCommitted : c.offenseWasCommitted = false) :
    ¬ UnlistedAccompliceAutomaticIncurrenceGroundByCanon1329p2 c ∧
      ¬ FerendaeFallbackPermittedByCanon1329p2 c :=
  canon1329p2_2021_missing_committed_offense_blocks_both_local_routes c notCommitted
example (c : AccompliceAssessmentByCanon1329)
    (named : c.accompliceNamedInLawOrPrecept = true) :
    ¬ UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2 c := by
  simp [UnlistedAccompliceAutomaticPenaltyCaseByCanon1329p2, named]

-- c.1330 (1983): mandatory deeming of nonconsummation, scoped to listed forms.
example (c : ManifestationOffenseByCanon1330)
    (declaration : c.offenseConsistsInDeclaration = true)
    (unperceived : c.perceptionOfSameDeclarationOrManifestation = .noOnePerceived) :
    MustDeemNonConsummatedByCanon1330 c :=
  canon1330_unperceived_manifestation_must_be_deemed_not_consummated
    c (Or.inl declaration) unperceived
example (c : ManifestationOffenseByCanon1330)
    (willManifestation : c.offenseConsistsInOtherManifestationOfWill = true)
    (unperceived : c.perceptionOfSameDeclarationOrManifestation = .noOnePerceived) :
    MustDeemNonConsummatedByCanon1330 c :=
  canon1330_unperceived_manifestation_must_be_deemed_not_consummated
    c (Or.inr (Or.inl willManifestation)) unperceived
example (c : ManifestationOffenseByCanon1330)
    (none : c.offenseConsistsInDeclaration = false)
    (noWill : c.offenseConsistsInOtherManifestationOfWill = false)
    (noDoctrine : c.offenseConsistsInOtherManifestationOfDoctrine = false)
    (noKnowledge : c.offenseConsistsInOtherManifestationOfKnowledge = false) :
    ¬ MustDeemNonConsummatedByCanon1330 c := by
  simp [MustDeemNonConsummatedByCanon1330, ListedManifestationOffenseFormByCanon1330,
    none, noWill, noDoctrine, noKnowledge]
example (c : ManifestationOffenseByCanon1330)
    (notReviewed : c.perceptionOfSameDeclarationOrManifestation = .notReviewed) :
    ¬ MustDeemNonConsummatedByCanon1330 c := by
  simp [MustDeemNonConsummatedByCanon1330, notReviewed]

-- c.1330 (2021): doctrine and knowledge each within the listed forms.
example (c : ManifestationOffenseByCanon1330)
    (doctrine : c.offenseConsistsInOtherManifestationOfDoctrine = true)
    (unperceived : c.perceptionOfSameDeclarationOrManifestation = .noOnePerceived) :
    MustDeemNonConsummatedByCanon1330 c :=
  canon1330_unperceived_manifestation_must_be_deemed_not_consummated
    c (Or.inr (Or.inr (Or.inl doctrine))) unperceived
example (c : ManifestationOffenseByCanon1330)
    (knowledge : c.offenseConsistsInOtherManifestationOfKnowledge = true)
    (unperceived : c.perceptionOfSameDeclarationOrManifestation = .noOnePerceived) :
    MustDeemNonConsummatedByCanon1330 c :=
  canon1330_unperceived_manifestation_must_be_deemed_not_consummated
    c (Or.inr (Or.inr (Or.inr knowledge))) unperceived
example (c : ManifestationOffenseByCanon1330)
    (perceived : c.perceptionOfSameDeclarationOrManifestation = .someonePerceived) :
    ¬ MustDeemNonConsummatedByCanon1330 c := by
  apply canon1330_perceived_or_unreviewed_has_no_classification_under_this_rule
  simp [perceived]
example (c : ManifestationOffenseByCanon1330)
    (unknown : c.perceptionOfSameDeclarationOrManifestation = .notReviewed) :
    ¬ MustDeemNonConsummatedByCanon1330 c := by
  apply canon1330_perceived_or_unreviewed_has_no_classification_under_this_rule
  simp [unknown]

-- c.1331 §1 (1983): current excommunication, irrespective of public stage.
example (a : OriginalExcommunicationProhibitionByCanon1331p1) :
    OriginalExcommunicationProhibitsByCanon1331p1
      ⟨.lataeSententiae, True, False, False⟩ a :=
  canon1331p1_1983_all_three_catalogue_groups_follow_excommunication ⟨.lataeSententiae, True, False, False⟩ True.intro a
example (a : OriginalExcommunicationProhibitionByCanon1331p1) :
    OriginalExcommunicationProhibitsByCanon1331p1
      ⟨.ferendaeSententiae, True, True, False⟩ a :=
  canon1331p1_1983_all_three_catalogue_groups_follow_excommunication ⟨.ferendaeSententiae, True, True, False⟩ True.intro a
example (a : OriginalExcommunicationProhibitionByCanon1331p1) :
    ¬ OriginalExcommunicationProhibitsByCanon1331p1
      ⟨.ferendaeSententiae, False, True, False⟩ a :=
  canon1331p1_1983_without_current_excommunication_no_catalogue_prohibition
    _ a (fun h => h)

-- c.1331 §1 (2021): all six group prohibitions use current status.
example (a : ExcommunicationForbiddenActByCanon1331p1) :
    ProhibitedActByCanon1331p1 ⟨.lataeSententiae, True, False, False⟩ a :=
  canon1331p1_excommunication_prohibits_each_enumerated_act
    ⟨.lataeSententiae, True, False, False⟩ a True.intro
example (a : ExcommunicationForbiddenActByCanon1331p1) :
    ¬ ProhibitedActByCanon1331p1 ⟨.lataeSententiae, False, False, True⟩ a :=
  canon1331p1_without_current_excommunication_no_enumerated_act_prohibition
    ⟨.lataeSententiae, False, False, True⟩ a (fun h => h)

-- c.1331 §1 item1 (1983): ministerial role in either source celebration type.
example (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    OriginalMinisterialParticipationProhibitedByCanon1331p1i1 c
      ⟨.eucharisticSacrifice, True⟩ :=
  canon1331p1i1_1983_ministerial_participation_in_worship_prohibited c
    ⟨.eucharisticSacrifice, True⟩ bound True.intro (Or.inl rfl)
example (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    OriginalMinisterialParticipationProhibitedByCanon1331p1i1 c
      ⟨.otherWorshipCeremony, True⟩ :=
  canon1331p1i1_1983_ministerial_participation_in_worship_prohibited c
    ⟨.otherWorshipCeremony, True⟩ bound True.intro (Or.inr rfl)
example (c : ExcommunicationDispositionByCanon1331) :
    ¬ OriginalMinisterialParticipationProhibitedByCanon1331p1i1 c
      ⟨.eucharisticSacrifice, False⟩ :=
  canon1331p1i1_1983_nonministerial_participation_outside_this_prohibition
    c ⟨.eucharisticSacrifice, False⟩ (fun h => h)
example (c : ExcommunicationDispositionByCanon1331) :
    ¬ OriginalMinisterialParticipationProhibitedByCanon1331p1i1 c
      ⟨.unrelatedActivity, True⟩ := by
  simp [OriginalMinisterialParticipationProhibitedByCanon1331p1i1, OriginalMinisterialParticipationWithinSourceScopeByCanon1331p1i1]

-- c.1331 §1 item1 (2021): separate prohibition of Eucharist and other sacraments.
example (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    ProhibitedActByCanon1331p1 c .celebrateEucharisticSacrifice ∧
      ProhibitedActByCanon1331p1 c .celebrateOtherSacrament :=
  canon1331p1i1_2021_eucharist_and_other_sacraments_prohibited c bound
example : ¬ ProhibitedActByCanon1331p1
      ⟨.ferendaeSententiae, False, False, False⟩ .celebrateEucharisticSacrifice :=
  canon1331p1_without_current_excommunication_no_enumerated_act_prohibition
    ⟨.ferendaeSententiae, False, False, False⟩ .celebrateEucharisticSacrifice (fun h => h)

-- c.1331 §1 item2 (1983): celebrate sacraments/sacramentals, receive sacraments.
example (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    OriginalSacramentalActProhibitedByCanon1331p1i2 c .celebrateSacrament ∧
      OriginalSacramentalActProhibitedByCanon1331p1i2 c .celebrateSacramental ∧
      OriginalSacramentalActProhibitedByCanon1331p1i2 c .receiveSacrament :=
  canon1331p1i2_1983_sacramental_celebration_and_reception_prohibited c bound
example (c : ExcommunicationDispositionByCanon1331) :
    ¬ OriginalSacramentalActProhibitedByCanon1331p1i2 c .receiveSacramental :=
  canon1331p1i2_1983_receiving_sacramentals_outside_this_item c
example : ¬ OriginalSacramentalActProhibitedByCanon1331p1i2
    ⟨.lataeSententiae, False, False, False⟩ .receiveSacrament := by
  simp [OriginalSacramentalActProhibitedByCanon1331p1i2, OriginalSacramentalActWithinSourceScopeByCanon1331p1i2, ExcommunicatedByCanon1331p1]

-- c.1331 §1 item2 (2021): the exact receiving-sacraments constructor.
example (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    ProhibitedActByCanon1331p1 c .receiveSacraments :=
  canon1331p1i2_2021_receiving_sacraments_prohibited c bound
example : ¬ ProhibitedActByCanon1331p1
    ⟨.lataeSententiae, False, False, True⟩ .receiveSacraments :=
  canon1331p1_without_current_excommunication_no_enumerated_act_prohibition
    ⟨.lataeSententiae, False, False, True⟩ .receiveSacraments (fun h => h)

-- c.1331 §1 item3 (1983): all four act types.
example (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3 c .exerciseEcclesiasticalOffice ∧
      OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3 c .exerciseEcclesiasticalMinistry ∧
      OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3 c .exerciseEcclesiasticalFunction ∧
      OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3 c .performGovernanceAct :=
  canon1331p1i3_1983_office_ministry_and_governance_prohibited c bound
example (c : ExcommunicationDispositionByCanon1331) :
    ¬ OriginalOfficeOrGovernanceActProhibitedByCanon1331p1i3 c .unrelatedAct :=
  canon1331p1i3_1983_unrelated_act_outside_this_prohibition c

-- c.1331 §1 item3 (2021): distinct administration and celebration.
example (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    ProhibitedActByCanon1331p1 c .administerSacramental ∧
      ProhibitedActByCanon1331p1 c .celebrateOtherLiturgicalWorshipCeremony :=
  canon1331p1i3_2021_sacramental_administration_and_other_worship_celebration_prohibited c bound
example : ¬ ProhibitedActByCanon1331p1
    ⟨.lataeSententiae, False, False, False⟩ .celebrateOtherLiturgicalWorshipCeremony :=
  canon1331p1_without_current_excommunication_no_enumerated_act_prohibition
    ⟨.lataeSententiae, False, False, False⟩ .celebrateOtherLiturgicalWorshipCeremony (fun h => h)

-- c.1331 §1 item4 (2021): active participation in a previously listed celebration.
example (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    ActiveParticipationProhibitedByCanon1331p1i4 c ⟨True, True⟩ :=
  canon1331p1i4_2021_active_participation_in_listed_celebration_prohibited
    c ⟨True, True⟩ bound True.intro True.intro
example (c : ExcommunicationDispositionByCanon1331) :
    ¬ ActiveParticipationProhibitedByCanon1331p1i4 c ⟨False, True⟩ :=
  canon1331p1i4_2021_nonlisted_or_nonactive_outside_this_prohibition
    c ⟨False, True⟩ (Or.inl (fun h => h))
example (c : ExcommunicationDispositionByCanon1331) :
    ¬ ActiveParticipationProhibitedByCanon1331p1i4 c ⟨True, False⟩ :=
  canon1331p1i4_2021_nonlisted_or_nonactive_outside_this_prohibition
    c ⟨True, False⟩ (Or.inr (fun h => h))

-- c.1331 §1 item5 (2021): four ecclesiastical kinds distinctly prohibited.
example (c : ExcommunicationDispositionByCanon1331)
    (bound : ExcommunicatedByCanon1331p1 c) :
    ProhibitedActByCanon1331p1 c .exerciseEcclesiasticalOffice ∧
      ProhibitedActByCanon1331p1 c .exerciseEcclesiasticalDuty ∧
      ProhibitedActByCanon1331p1 c .exerciseEcclesiasticalMinistry ∧
      ProhibitedActByCanon1331p1 c .exerciseEcclesiasticalFunction :=
  canon1331p1i5_2021_ecclesiastical_offices_duties_ministries_functions_prohibited c bound
example : ¬ ProhibitedActByCanon1331p1
    ⟨.ferendaeSententiae, False, False, False⟩ .exerciseEcclesiasticalDuty :=
  canon1331p1_without_current_excommunication_no_enumerated_act_prohibition
    ⟨.ferendaeSententiae, False, False, False⟩ .exerciseEcclesiasticalDuty (fun h => h)

-- c.1331 §1 item6 (2021): governance prohibition before public stage.
example : ProhibitedActByCanon1331p1
    ⟨.lataeSententiae, True, False, False⟩ .performGovernanceAct :=
  canon1331p1i6_2021_governance_acts_prohibited
    ⟨.lataeSententiae, True, False, False⟩ True.intro
example : ¬ ProhibitedActByCanon1331p1
    ⟨.lataeSententiae, False, False, False⟩ .performGovernanceAct :=
  canon1331p1_without_current_excommunication_no_enumerated_act_prohibition
    ⟨.lataeSententiae, False, False, False⟩ .performGovernanceAct (fun h => h)

-- c.1331 §2 (1983): current binding and either legally supplied public-stage fact.
example : OriginalAdditionalEffectsByCanon1331p2
    ⟨.ferendaeSententiae, True, True, False⟩ :=
  canon1331p2_1983_current_excommunication_and_either_public_route
    ⟨.ferendaeSententiae, True, True, False⟩ True.intro (Or.inl True.intro)
example : OriginalAdditionalEffectsByCanon1331p2
    ⟨.lataeSententiae, True, False, True⟩ :=
  canon1331p2_1983_current_excommunication_and_either_public_route
    ⟨.lataeSententiae, True, False, True⟩ True.intro (Or.inr True.intro)
example : ¬ OriginalAdditionalEffectsByCanon1331p2
    ⟨.ferendaeSententiae, False, True, False⟩ :=
  canon1331p2_1983_no_current_excommunication_no_public_stage_effect
    ⟨.ferendaeSententiae, False, True, False⟩ (fun h => h)
example : ¬ OriginalAdditionalEffectsByCanon1331p2
    ⟨.lataeSententiae, True, False, False⟩ := by
  simp [OriginalAdditionalEffectsByCanon1331p2, ExcommunicatedByCanon1331p1]

-- c.1331 §2 (2021): correct mode pairing and current censure as actor condition.
example : AdditionalEffectsByCanon1331p2
    ⟨.ferendaeSententiae, True, True, False⟩ :=
  canon1331p2_2021_current_excommunication_and_paired_public_route
    ⟨.ferendaeSententiae, True, True, False⟩ True.intro (Or.inl ⟨rfl, True.intro⟩)
example : AdditionalEffectsByCanon1331p2
    ⟨.lataeSententiae, True, False, True⟩ :=
  canon1331p2_2021_current_excommunication_and_paired_public_route
    ⟨.lataeSententiae, True, False, True⟩ True.intro (Or.inr ⟨rfl, True.intro⟩)
example : ¬ AdditionalEffectsByCanon1331p2
    ⟨.lataeSententiae, False, False, True⟩ :=
  canon1331p2_2021_no_current_excommunication_no_public_stage_effect
    ⟨.lataeSententiae, False, False, True⟩ (fun h => h)
example : ¬ AdditionalEffectsByCanon1331p2
    ⟨.ferendaeSententiae, True, False, True⟩ := by
  simp [AdditionalEffectsByCanon1331p2, ExcommunicatedByCanon1331p1]

-- c.1331 §2 item1 (1983): intention, source-referenced prohibition, alternatives.
example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (stage : OriginalAdditionalEffectsByCanon1331p2 c.disposition)
    (contrary : OriginalMinisterialParticipationProhibitedByCanon1331p1i1
      c.disposition c.proposedMinisterialParticipation)
    (wishes : c.wishesToEngageInThisParticipation)
    (noGrave : ¬ c.graveCauseObstructsRequiredResponse) :
    OriginalPublicEffectTriggeredByCanon1331p2 c .liturgicalRestraintOrCessation :=
  canon1331p2i1_1983_wishes_to_contravene_first_item_triggers_required_response
    c stage contrary wishes noGrave
example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (grave : c.graveCauseObstructsRequiredResponse) :
    ¬ OriginalPublicEffectTriggeredByCanon1331p2 c .liturgicalRestraintOrCessation :=
  canon1331p2i1_1983_grave_cause_blocks_this_response_duty c grave
example : LiturgicalRestraintOrCessationResponseSatisfiesAlternativeByCanon1331p2i1
    ⟨True, False⟩ :=
  canon1331p2i1_either_exclusion_or_cessation_satisfies_response_alternative
    ⟨True, False⟩ (Or.inl True.intro)
example : LiturgicalRestraintOrCessationResponseSatisfiesAlternativeByCanon1331p2i1
    ⟨False, True⟩ :=
  canon1331p2i1_either_exclusion_or_cessation_satisfies_response_alternative
    ⟨False, True⟩ (Or.inr True.intro)
example : ¬ LiturgicalRestraintOrCessationResponseSatisfiesAlternativeByCanon1331p2i1
    ⟨False, False⟩ := by
  simp [LiturgicalRestraintOrCessationResponseSatisfiesAlternativeByCanon1331p2i1]

-- c.1331 §2 item1 (2021): proposed act against exact first four groups.
example (c : ExcommunicationPublicEffectsByCanon1331p2)
    (stage : AdditionalEffectsByCanon1331p2 c.disposition)
    (listed : ExcommunicationActUnderFirstFourItemsByCanon1331 c.proposedAct)
    (prohibited : ProhibitedActByCanon1331p1 c.disposition c.proposedAct)
    (wishes : c.wishesToPerformThisAct)
    (noGrave : ¬ c.graveCauseObstructsRequiredResponse) :
    MustBeRestrainedOrCeaseLiturgicalActByCanon1331p2i1 c :=
  canon1331p2i1_2021_wishes_to_contravene_first_four_items_requires_response
    c stage listed prohibited wishes noGrave
example : ExcommunicationActUnderFirstFourItemsByCanon1331 .receiveSacraments := True.intro
example : ExcommunicationActUnderFirstFourItemsByCanon1331
    .activeParticipationInPreviouslyListedCelebration := True.intro
example : ¬ ExcommunicationActUnderFirstFourItemsByCanon1331 .performGovernanceAct :=
  fun h => h
example : ¬ ExcommunicationActUnderFirstFourItemsByCanon1331 .exerciseEcclesiasticalMinistry :=
  fun h => h
example (c : ExcommunicationPublicEffectsByCanon1331p2)
    (grave : c.graveCauseObstructsRequiredResponse) :
    ¬ MustBeRestrainedOrCeaseLiturgicalActByCanon1331p2i1 c :=
  canon1331p2i1_grave_cause_limits_liturgical_restraint_duty c grave
example : ¬ MustBeRestrainedOrCeaseLiturgicalActByCanon1331p2i1
    ⟨⟨.ferendaeSententiae, True, True, False⟩, .performGovernanceAct, True, False⟩ :=
  canon1331p2i1_2021_act_outside_first_four_items_no_response_duty
    ⟨⟨.ferendaeSententiae, True, True, False⟩, .performGovernanceAct, True, False⟩ (fun h => h)

-- c.1331 §2 item2 (1983): actual illicit governance act under prior item3.
example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (stage : OriginalAdditionalEffectsByCanon1331p2 c.disposition)
    (governance : c.governanceActAtIssue = .performGovernanceAct)
    (performed : c.actAtIssueWasPerformed)
    (illicit : c.actAtIssueIllicitUnderOriginalP1Item3) :
    OriginalPublicEffectTriggeredByCanon1331p2 c .governanceActInvalid :=
  canon1331p2i2_1983_governance_invalidity_needs_public_stage
    c stage governance performed illicit
example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (notIllicit : ¬ c.actAtIssueIllicitUnderOriginalP1Item3) :
    ¬ OriginalPublicEffectTriggeredByCanon1331p2 c .governanceActInvalid :=
  canon1331p2i2_1983_no_actual_illicit_governance_act_no_invalidity_ground
    c (Or.inr (Or.inr notIllicit))
example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (noAct : ¬ c.actAtIssueWasPerformed) :
    ¬ OriginalPublicEffectTriggeredByCanon1331p2 c .governanceActInvalid :=
  canon1331p2i2_1983_no_actual_illicit_governance_act_no_invalidity_ground
    c (Or.inr (Or.inl noAct))
example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (office : c.governanceActAtIssue = .exerciseEcclesiasticalOffice) :
    ¬ OriginalPublicEffectTriggeredByCanon1331p2 c .governanceActInvalid := by
  apply canon1331p2i2_1983_no_actual_illicit_governance_act_no_invalidity_ground
  left
  simp [office]

-- c.1331 §2 item2 (2021): actual performance and illicit under exact item6.
example (c : GovernanceActCaseByCanon1331p2i2)
    (stage : AdditionalEffectsByCanon1331p2 c.disposition)
    (governance : c.actAtIssue = .performGovernanceAct)
    (performed : c.actAtIssueWasPerformed)
    (illicit : c.actAtIssueIllicitUnderRevisedP1Item6) :
    GovernanceActInvalidByCanon1331p2i2 c :=
  canon1331p2i2_2021_actual_illicit_governance_act_invalid_under_public_stage
    c stage governance performed illicit
example (c : GovernanceActCaseByCanon1331p2i2)
    (notIllicit : ¬ c.actAtIssueIllicitUnderRevisedP1Item6) :
    ¬ GovernanceActInvalidByCanon1331p2i2 c :=
  canon1331p2i2_2021_missing_actual_illicit_act_blocks_this_invalidity_ground
    c (Or.inr (Or.inr notIllicit))
example (c : GovernanceActCaseByCanon1331p2i2)
    (notPerformed : ¬ c.actAtIssueWasPerformed) :
    ¬ GovernanceActInvalidByCanon1331p2i2 c :=
  canon1331p2i2_2021_missing_actual_illicit_act_blocks_this_invalidity_ground
    c (Or.inr (Or.inl notPerformed))
example : ¬ GovernanceActInvalidByCanon1331p2i2
    ⟨UnannouncedLataeExcommunication, .performGovernanceAct, True, True⟩ :=
  canon1331p2i2_undeclared_latae_does_not_trigger_invalidity .performGovernanceAct True True

-- c.1331 §2 item3 (1983): prior-granted privilege at issue.
example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (stage : OriginalAdditionalEffectsByCanon1331p2 c.disposition)
    (granted : c.privilegeAtIssuePreviouslyGranted) :
    OriginalPublicEffectTriggeredByCanon1331p2 c .previouslyGrantedPrivilegeForbidden :=
  canon1331p2i3_1983_previously_granted_privileges_forbidden c stage granted
example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (notGranted : ¬ c.privilegeAtIssuePreviouslyGranted) :
    ¬ OriginalPublicEffectTriggeredByCanon1331p2 c .previouslyGrantedPrivilegeForbidden :=
  canon1331p2i3_1983_no_previous_grant_no_prohibition_under_this_item c notGranted

-- c.1331 §2 item3 (2021): positive prohibition rather than converse permission.
example (c : PriorPrivilegeCaseByCanon1331p2i3)
    (stage : AdditionalEffectsByCanon1331p2 c.disposition)
    (priorGrant : c.privilegeAtIssuePreviouslyGranted) :
    PreviouslyGrantedPrivilegeEnjoymentProhibitedByCanon1331p2i3 c :=
  canon1331p2i3_2021_previously_granted_privilege_enjoyment_prohibited c stage priorGrant
example (c : PriorPrivilegeCaseByCanon1331p2i3)
    (notGranted : ¬ c.privilegeAtIssuePreviouslyGranted) :
    ¬ PreviouslyGrantedPrivilegeEnjoymentProhibitedByCanon1331p2i3 c :=
  canon1331p2i3_2021_no_prior_grant_no_prohibition_under_this_item c notGranted
example : ¬ PreviouslyGrantedPrivilegeEnjoymentProhibitedByCanon1331p2i3
    ⟨UnannouncedLataeExcommunication, True⟩ := by
  intro prohibited
  exact canon1331_undeclared_automatic_excommunication_has_no_additional_effects.2 prohibited.1

-- c.1331 §2 item4 (1983): inability to acquire the three listed Church kinds.
example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (stage : OriginalAdditionalEffectsByCanon1331p2 c.disposition)
    (church : c.acquisitionAtIssueInChurch)
    (listed : OriginalChurchAcquisitionKindListedByCanon1331p2i4 c.acquisitionAtIssue) :
    OriginalPublicEffectTriggeredByCanon1331p2 c
      .ecclesiasticalDignityOfficeOrFunctionCannotValidlyAcquire :=
  canon1331p2i4_1983_cannot_validly_acquire_listed_church_title c stage church listed
example : OriginalChurchAcquisitionKindListedByCanon1331p2i4 .dignity := Or.inl rfl
example : OriginalChurchAcquisitionKindListedByCanon1331p2i4 .office := Or.inr (Or.inl rfl)
example : OriginalChurchAcquisitionKindListedByCanon1331p2i4 .otherFunction :=
  Or.inr (Or.inr rfl)
example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (outsideChurch : ¬ c.acquisitionAtIssueInChurch) :
    ¬ OriginalPublicEffectTriggeredByCanon1331p2 c .ecclesiasticalDignityOfficeOrFunctionCannotValidlyAcquire :=
  canon1331p2i4_1983_outside_church_or_unlisted_acquisition_no_incapacity_under_item
    c (Or.inl outsideChurch)
example : ¬ OriginalChurchAcquisitionKindListedByCanon1331p2i4 .unrelatedObject := by
  simp [OriginalChurchAcquisitionKindListedByCanon1331p2i4]

-- c.1331 §2 item4 (2021): remuneration title relationship and merely ecclesiastical.
example (c : EcclesiasticalRemunerationCaseByCanon1331p2i4)
    (stage : AdditionalEffectsByCanon1331p2 c.disposition)
    (titleBased : c.remunerationAtIssueHeldInVirtueOfTitle)
    (merely : c.titleAtIssueMerelyEcclesiastical) :
    RemunerationNotAcquiredByCanon1331p2i4 c :=
  canon1331p2i4_2021_title_based_remuneration_not_acquired c stage titleBased merely
example (c : EcclesiasticalRemunerationCaseByCanon1331p2i4)
    (noTitle : ¬ c.remunerationAtIssueHeldInVirtueOfTitle) :
    ¬ RemunerationNotAcquiredByCanon1331p2i4 c :=
  canon1331p2i4_2021_no_qualifying_title_no_nonacquisition_under_item
    c (Or.inl noTitle)
example (c : EcclesiasticalRemunerationCaseByCanon1331p2i4)
    (notMerely : ¬ c.titleAtIssueMerelyEcclesiastical) :
    ¬ RemunerationNotAcquiredByCanon1331p2i4 c :=
  canon1331p2i4_2021_no_qualifying_title_no_nonacquisition_under_item
    c (Or.inr notMerely)

-- c.1331 §2 item5 (1983): fruits must arise from listed ecclesiastical source.
example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (stage : OriginalAdditionalEffectsByCanon1331p2 c.disposition)
    (relation : c.fruitAtIssueArisesFromThisSource)
    (source : OriginalFruitSourceQualifiesByCanon1331p2i5
      c.fruitSourceAtIssue c.pensionAtIssueHeldByOffenderInChurch) :
    OriginalPublicEffectTriggeredByCanon1331p2 c .ecclesiasticalFruitsNotAcquiredAsOwn :=
  canon1331p2i5_1983_listed_source_fruits_not_acquired_as_own c stage relation source
example : OriginalFruitSourceQualifiesByCanon1331p2i5 .ecclesiasticalDignity False := Or.inl rfl
example : OriginalFruitSourceQualifiesByCanon1331p2i5 .ecclesiasticalOffice False :=
  Or.inr (Or.inl rfl)
example : OriginalFruitSourceQualifiesByCanon1331p2i5 .ecclesiasticalFunction False :=
  Or.inr (Or.inr (Or.inl rfl))
example : OriginalFruitSourceQualifiesByCanon1331p2i5 .pension True :=
  Or.inr (Or.inr (Or.inr ⟨rfl, True.intro⟩))
example : ¬ OriginalFruitSourceQualifiesByCanon1331p2i5 .pension False := by
  simp [OriginalFruitSourceQualifiesByCanon1331p2i5]
example (c : OriginalExcommunicationPublicCaseByCanon1331p2)
    (noRelation : ¬ c.fruitAtIssueArisesFromThisSource) :
    ¬ OriginalPublicEffectTriggeredByCanon1331p2 c .ecclesiasticalFruitsNotAcquiredAsOwn :=
  canon1331p2i5_1983_unlinked_or_nonqualifying_source_no_nonacquisition_under_item
    c (Or.inl noRelation)

-- c.1331 §2 item5 (2021): seven acquisition kinds under source local incapacity.
example (c : ExcommunicationDispositionByCanon1331) (stage : AdditionalEffectsByCanon1331p2 c) :
    IneligibleForAcquisitionByCanon1331p2i5 c .office ∧
      IneligibleForAcquisitionByCanon1331p2i5 c .duty ∧
      IneligibleForAcquisitionByCanon1331p2i5 c .ministry ∧
      IneligibleForAcquisitionByCanon1331p2i5 c .function ∧
      IneligibleForAcquisitionByCanon1331p2i5 c .right ∧
      IneligibleForAcquisitionByCanon1331p2i5 c .privilege ∧
      IneligibleForAcquisitionByCanon1331p2i5 c .honorificTitle := by
  simp [IneligibleForAcquisitionByCanon1331p2i5, AcquisitionKindListedByCanon1331p2i5, stage]
example (c : ExcommunicationDispositionByCanon1331) :
    ¬ IneligibleForAcquisitionByCanon1331p2i5 c .unrelatedObject :=
  canon1331p2i5_2021_unrelated_acquisition_outside_this_incapacity c
example : ¬ IneligibleForAcquisitionByCanon1331p2i5
    UnannouncedLataeExcommunication .honorificTitle := by
  intro incapable
  exact canon1331_undeclared_automatic_excommunication_has_no_additional_effects.2 incapable.1

-- c.1332 (1983): original two groups, without imported excommunication condition.
example (c : OriginalInterdictCaseByCanon1332) (bound : c.currentlyBoundByInterdict) :
    OriginalInterdictProhibitsByCanon1332 c (.sacramentalAct .receiveSacrament) :=
  canon1332_1983_interdict_carries_two_original_excommunication_groups c bound
    (.sacramentalAct .receiveSacrament) (Or.inr (Or.inr rfl))
example (c : OriginalInterdictCaseByCanon1332) :
    ¬ OriginalInterdictProhibitsByCanon1332 c (.sacramentalAct .receiveSacramental) := by
  simp [OriginalInterdictProhibitsByCanon1332, OriginalInterdictActWithinReferencedItemsByCanon1332,
    OriginalSacramentalActWithinSourceScopeByCanon1331p1i2]
example (c : OriginalInterdictCaseByCanon1332) :
    ¬ OriginalInterdictProhibitsByCanon1332 c (.ministerialParticipation ⟨.eucharisticSacrifice, False⟩) := by
  simp [OriginalInterdictProhibitsByCanon1332, OriginalInterdictActWithinReferencedItemsByCanon1332,
    OriginalMinisterialParticipationWithinSourceScopeByCanon1331p1i1]
example (c : OriginalInterdictCaseByCanon1332)
    (prohibited : OriginalInterdictProhibitsByCanon1332 c
      (.ministerialParticipation c.proposedMinisterialParticipation))
    (stage : c.interdictImposed ∨ c.interdictDeclared)
    (wishes : c.wishesToEngageInThisParticipation)
    (noGrave : ¬ c.graveCauseObstructsRequiredResponse) :
    OriginalInterdictRestraintByCanon1332 c :=
  canon1332_1983_public_interdict_adds_liturgical_restraint
    c prohibited stage wishes noGrave
example (c : OriginalInterdictCaseByCanon1332) (notBound : ¬ c.currentlyBoundByInterdict) :
    ¬ OriginalInterdictRestraintByCanon1332 c :=
  canon1332_1983_no_current_interdict_no_liturgical_restraint_duty c notBound

-- c.1332 §1 (2021): reused exact first four acts and default-scope classification.
example : ProhibitedByInterdictByCanon1332p1 ⟨True, .fullDefault, none⟩ .receiveSacraments :=
  canon1332p1_interdict_carries_the_first_four_liturgical_prohibitions
    ⟨True, .fullDefault, none⟩ .receiveSacraments True.intro rfl True.intro
example : ¬ ProhibitedByInterdictByCanon1332p1
    ⟨True, .limitedByLawOrPrecept, none⟩ .receiveSacraments := by
  apply canon1332p1_nondefault_scope_no_default_prohibition
  decide
example : ¬ ProhibitedByInterdictByCanon1332p1
    ⟨True, .notReviewed, none⟩ .receiveSacraments := by
  apply canon1332p1_nondefault_scope_no_default_prohibition
  decide
example : ¬ ProhibitedByInterdictByCanon1332p1
    ⟨True, .fullDefault, none⟩ .performGovernanceAct := by
  simp [ProhibitedByInterdictByCanon1332p1, ExcommunicationActUnderFirstFourItemsByCanon1331]

-- c.1332 §2 (2021): particular target identity, including other individual right.
def onlyInterdictRight11 : LimitedInterdictDefinitionByCanon1332p2 :=
  ⟨.law, fun target => target = .otherIndividualRight 11⟩
theorem onlyInterdictRight11WithinScope :
    LimitedInterdictScopeWithinSourceByCanon1332p2 onlyInterdictRight11 := by
  apply canon1332p2_limited_scope_definition_requires_only_source_targets
  · exact ⟨.otherIndividualRight 11, rfl⟩
  · intro target chosen
    have same : target = .otherIndividualRight 11 := chosen
    subst target
    trivial
example : ProhibitedUnderLimitedInterdictByCanon1332p2
    ⟨True, .limitedByLawOrPrecept, some onlyInterdictRight11⟩ (.otherIndividualRight 11) :=
  canon1332p2_reviewed_limited_scope_prohibits_exact_specified_target
    ⟨True, .limitedByLawOrPrecept, some onlyInterdictRight11⟩
    (.otherIndividualRight 11) onlyInterdictRight11 True.intro rfl rfl onlyInterdictRight11WithinScope rfl
example : ¬ ProhibitedUnderLimitedInterdictByCanon1332p2
    ⟨True, .limitedByLawOrPrecept, some onlyInterdictRight11⟩ (.otherIndividualRight 12) := by
  intro prohibited
  have specified := canon1332p2_limited_interdict_requires_this_target_to_be_specified
    ⟨True, .limitedByLawOrPrecept, some onlyInterdictRight11⟩
    (.otherIndividualRight 12) onlyInterdictRight11 rfl prohibited
  simp [onlyInterdictRight11] at specified
example : ¬ LimitedInterdictTargetWithinSourceScopeByCanon1332p2
    (.particularAction 1 .performGovernanceAct) :=
  fun h => h
example : ¬ ProhibitedUnderLimitedInterdictByCanon1332p2
    ⟨True, .limitedByLawOrPrecept, none⟩ (.particularAction 1 .receiveSacraments) :=
  canon1332p2_no_reviewed_definition_no_limited_prohibition
    ⟨True, .limitedByLawOrPrecept, none⟩ (.particularAction 1 .receiveSacraments) rfl

-- c.1332 §3 (2021): intended contravention of actual source-specific interdict.
example (c : InterdictLiturgicalActionByCanon1332p3)
    (prohibited : InterdictActuallyProhibitsReferencedActionByCanon1332p3 c)
    (context : c.referencedCanon1331p2ContextAppliesToThisInterdict)
    (wishes : c.wishesToPerformThisAction)
    (noGrave : ¬ c.graveCauseObstructsRequiredResponse) :
    InterdictRestraintRequiredByCanon1332p3 c :=
  canon1332p3_referenced_action_and_reviewed_context_requires_response
    c prohibited context wishes noGrave
example (c : InterdictLiturgicalActionByCanon1332p3)
    (noContext : ¬ c.referencedCanon1331p2ContextAppliesToThisInterdict) :
    ¬ InterdictRestraintRequiredByCanon1332p3 c :=
  canon1332p3_unreviewed_reference_context_no_response_duty c noContext
example (c : InterdictLiturgicalActionByCanon1332p3)
    (grave : c.graveCauseObstructsRequiredResponse) :
    ¬ InterdictRestraintRequiredByCanon1332p3 c :=
  canon1332p3_grave_cause_exception_limits_interdict_liturgical_restraint c grave
example : ¬ InterdictRestraintRequiredByCanon1332p3
    ⟨⟨True, .limitedByLawOrPrecept, some onlyInterdictRight11⟩,
      1, .receiveSacraments, True, True, False⟩ := by
  intro required
  rcases required.1.2 with default | limited
  · cases default.2.1
  · have specified := canon1332p2_limited_interdict_requires_this_target_to_be_specified
      ⟨True, .limitedByLawOrPrecept, some onlyInterdictRight11⟩
      (.particularAction 1 .receiveSacraments) onlyInterdictRight11 rfl limited
    simp [onlyInterdictRight11] at specified

-- c.1333 §1 (1983): cleric-only current actor versus scope alone.
example (c : OriginalSuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat)
    (cleric : c.targetIsCleric = true) (bound : c.currentlyBoundBySuspension)
    (specified : SuspensionEffectSpecifiedByCanon1333p1 c.scope effect actIdentity) :
    OriginalSuspensionProhibitsByCanon1333p1 c effect actIdentity :=
  canon1333p1_1983_currently_suspended_cleric_prohibited_for_specified_scope
    c effect actIdentity cleric bound specified
example (c : OriginalSuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat)
    (notBound : ¬ c.currentlyBoundBySuspension) :
    ¬ OriginalSuspensionProhibitsByCanon1333p1 c effect actIdentity :=
  canon1333p1_1983_no_current_suspension_no_local_prohibition c effect actIdentity notBound
example (c : OriginalSuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat)
    (notCleric : c.targetIsCleric = false) :
    ¬ OriginalSuspensionProhibitsByCanon1333p1 c effect actIdentity := by
  intro prohibited
  have cleric := canon1333p1_1983_suspension_only_affects_clerics c effect actIdentity prohibited
  simp [notCleric] at cleric

-- c.1333 §1 (2021): current suspension separate from scope specification.
example (c : SuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat)
    (bound : c.currentlyBoundBySuspension)
    (specified : SuspensionEffectSpecifiedByCanon1333p1 c.scope effect actIdentity) :
    SuspensionProhibitsByCanon1333p1 c effect actIdentity :=
  canon1333p1_2021_currently_suspended_person_prohibited_for_specified_scope
    c effect actIdentity bound specified
example (c : SuspensionCaseByCanon1333p1) (effect : SuspensionEffectByCanon1333p1) (actIdentity : Nat)
    (notBound : ¬ c.currentlyBoundBySuspension) :
    ¬ SuspensionProhibitsByCanon1333p1 c effect actIdentity :=
  canon1333p1_2021_no_current_suspension_no_local_prohibition c effect actIdentity notBound

-- c.1333 §1 item1 (1983): full and particular power-of-order scope.
example (identity : Nat) : OriginalSuspensionProhibitsByCanon1333p1
    ⟨true, True, ⟨.allActs, .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .orderPowerActs identity :=
  canon1333p1i1_1983_specified_order_acts_prohibited
    ⟨true, True, ⟨.allActs, .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ identity rfl True.intro True.intro
example : OriginalSuspensionProhibitsByCanon1333p1
    ⟨true, True, ⟨.particularActs (fun identity => identity = 1), .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .orderPowerActs 1 :=
  canon1333p1i1_1983_specified_order_acts_prohibited
    ⟨true, True, ⟨.particularActs (fun identity => identity = 1), .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩
    1 rfl True.intro rfl
example : ¬ OriginalSuspensionProhibitsByCanon1333p1
    ⟨true, True, ⟨.particularActs (fun identity => identity = 1), .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .orderPowerActs 2 := by
  apply canon1333p1i1_1983_unselected_order_act_no_prohibition_under_this_scope
  simp [SuspensionActIncludedByCanon1333p1]
example : ¬ OriginalSuspensionProhibitsByCanon1333p1
    ⟨true, True, ⟨.notReviewed, .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .orderPowerActs 1 := by
  apply canon1333p1i1_1983_unselected_order_act_no_prohibition_under_this_scope
  simp [SuspensionActIncludedByCanon1333p1]

-- c.1333 §1 item1 (2021): all versus exact subset.
example (identity : Nat) : SuspensionProhibitsByCanon1333p1
    ⟨True, ⟨.allActs, .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .orderPowerActs identity :=
  canon1333p1_suspension_prohibits_specified_order_acts
    ⟨True, ⟨.allActs, .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ identity True.intro True.intro
example : SuspensionProhibitsByCanon1333p1
    ⟨True, ⟨.particularActs (fun identity => identity = 3), .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .orderPowerActs 3 :=
  canon1333p1_suspension_prohibits_specified_order_acts
    ⟨True, ⟨.particularActs (fun identity => identity = 3), .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ 3 True.intro rfl
example : ¬ SuspensionProhibitsByCanon1333p1
    ⟨True, ⟨.particularActs (fun identity => identity = 3), .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .orderPowerActs 4 := by
  apply canon1333p1i1_2021_unselected_order_act_no_prohibition_under_this_scope
  simp [SuspensionActIncludedByCanon1333p1]
example : ¬ SuspensionProhibitsByCanon1333p1
    ⟨False, ⟨.allActs, .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .orderPowerActs 2 :=
  canon1333p1_2021_no_current_suspension_no_local_prohibition
    ⟨False, ⟨.allActs, .outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .orderPowerActs 2 (fun h => h)

-- c.1333 §1 item2 (1983): separate governance scope and exact selection.
example (identity : Nat) : OriginalSuspensionProhibitsByCanon1333p1
    ⟨true, True, ⟨.outsideSpecifiedScope, .allActs, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .governancePowerActs identity :=
  canon1333p1i2_1983_specified_governance_acts_prohibited
    ⟨true, True, ⟨.outsideSpecifiedScope, .allActs, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ identity rfl True.intro True.intro
example : OriginalSuspensionProhibitsByCanon1333p1
    ⟨true, True, ⟨.outsideSpecifiedScope, .particularActs (fun id => id = 2), .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩
    .governancePowerActs 2 :=
  canon1333p1i2_1983_specified_governance_acts_prohibited
    ⟨true, True, ⟨.outsideSpecifiedScope, .particularActs (fun id => id = 2), .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩
    2 rfl True.intro rfl
example : ¬ OriginalSuspensionProhibitsByCanon1333p1
    ⟨true, True, ⟨.outsideSpecifiedScope, .particularActs (fun id => id = 2), .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩
    .governancePowerActs 1 := by
  apply canon1333p1i2_1983_unselected_governance_act_no_prohibition_under_this_scope
  simp [SuspensionActIncludedByCanon1333p1]
example : ¬ OriginalSuspensionProhibitsByCanon1333p1
    ⟨true, True, ⟨.outsideSpecifiedScope, .allActs, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .orderPowerActs 2 := by
  apply canon1333p1i1_1983_unselected_order_act_no_prohibition_under_this_scope
  simp [SuspensionActIncludedByCanon1333p1]

-- c.1333 §1 item2 (2021): all or some governance acts independent of order scope.
example (identity : Nat) : SuspensionProhibitsByCanon1333p1
    ⟨True, ⟨.outsideSpecifiedScope, .allActs, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .governancePowerActs identity :=
  canon1333p1_suspension_prohibits_specified_governance_acts
    ⟨True, ⟨.outsideSpecifiedScope, .allActs, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ identity True.intro True.intro
example : SuspensionProhibitsByCanon1333p1
    ⟨True, ⟨.outsideSpecifiedScope, .particularActs (fun id => id = 7), .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .governancePowerActs 7 :=
  canon1333p1_suspension_prohibits_specified_governance_acts
    ⟨True, ⟨.outsideSpecifiedScope, .particularActs (fun id => id = 7), .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩
    7 True.intro rfl
example : ¬ SuspensionProhibitsByCanon1333p1
    ⟨True, ⟨.outsideSpecifiedScope, .particularActs (fun id => id = 7), .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .governancePowerActs 8 := by
  apply canon1333p1i2_2021_unselected_governance_act_no_prohibition_under_this_scope
  simp [SuspensionActIncludedByCanon1333p1]
example : ¬ SuspensionProhibitsByCanon1333p1
    ⟨True, ⟨.allActs, .notReviewed, .outsideSpecifiedScope, .outsideSpecifiedScope⟩⟩ .governancePowerActs 7 := by
  apply canon1333p1i2_2021_unselected_governance_act_no_prohibition_under_this_scope
  simp [SuspensionActIncludedByCanon1333p1]

end ComprehensiveSemantic.Worker3
