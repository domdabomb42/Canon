import CanonLaw.Stage4.PenalLaw

namespace ComprehensiveSemantic.Worker3
open CanonLaw.Stage4.PenalLaw

-- c.1348 (1983): competent Ordinary and appropriate response after actual disposition.
def c1348ForBatch006 (disposition : PenalDispositionByCanon1348)
    (measure : PastoralMeasureByCanon1348) (warranted : Prop) : PostDispositionPastoralCareByCanon1348 :=
  ⟨⟨"accused"⟩, ⟨"accused"⟩, ⟨"ordinary"⟩,
    fun o p => o.key = "ordinary" ∧ p.key = "accused", disposition, measure,
    fun _ => True, warranted, False⟩

example : PastoralResponseAvailableByCanon1348 (c1348ForBatch006 .acquittedOfAccusation .warning False) :=
  canon1348_qualified_ordinary_may_use_appropriate_post_disposition_measure _
    rfl ⟨rfl, rfl⟩ (Or.inl rfl) True.intro (Or.inl (by decide))

example : PastoralResponseAvailableByCanon1348
    (c1348ForBatch006 .concludedWithoutImposingPenalty .otherPastoralMeans False) :=
  canon1348_qualified_ordinary_may_use_appropriate_post_disposition_measure _
    rfl ⟨rfl, rfl⟩ (Or.inr rfl) True.intro (Or.inl (by decide))

example : PastoralResponseAvailableByCanon1348
    (c1348ForBatch006 .acquittedOfAccusation .penalRemedy True) :=
  canon1348_qualified_ordinary_may_use_appropriate_post_disposition_measure _
    rfl ⟨rfl, rfl⟩ (Or.inl rfl) True.intro (Or.inr True.intro)

example : ¬ PastoralResponseAvailableByCanon1348
    (c1348ForBatch006 .acquittedOfAccusation .penalRemedy False) :=
  fun h => canon1348_penal_remedy_requires_warranting_circumstances _ h rfl

example : ¬ PastoralResponseAvailableByCanon1348 (c1348ForBatch006 .pending .warning False) := by
  intro h
  rcases h.2.2.1 with acquitted | concluded <;> contradiction

-- c.1348 (2021): same accused, competent Ordinary and distinct remedy branch.
example : PastoralResponseAvailableByCanon1348
    (c1348ForBatch006 .concludedWithoutImposingPenalty .penalRemedy True) :=
  canon1348_qualified_ordinary_may_use_appropriate_post_disposition_measure _
    rfl ⟨rfl, rfl⟩ (Or.inr rfl) True.intro (Or.inr True.intro)

example : ¬ PastoralResponseAvailableByCanon1348
    { c1348ForBatch006 .acquittedOfAccusation .warning False with respondingOrdinary := ⟨"other"⟩ } := by
  intro h
  have mismatch : ("other" : String) = "ordinary" := h.2.1.1
  contradiction

example : ¬ PastoralResponseAvailableByCanon1348
    { c1348ForBatch006 .acquittedOfAccusation .warning False with dispositionAccused := ⟨"other"⟩ } := by
  intro h
  have mismatch : ("other" : String) = "accused" := congrArg CanonLaw.Ontology.PhysicalPersonId.key h.1
  contradiction

example : ¬ PastoralResponseAvailableByCanon1348
    (c1348ForBatch006 .concludedWithPenalty .warning False) := by
  intro h
  rcases h.2.2.1 with acquitted | concluded <;> contradiction

-- c.1349 (1983): scoped indeterminate selection and express censure gravity threshold.
def c1349OriginalForBatch006 (kind : SanctionKind) (graver perpetual absolute : Prop) :
    OriginalIndeterminateSelectionByCanon1349 :=
  ⟨⟨"offender"⟩, ⟨"delict"⟩, ⟨"penalty"⟩, True,
    .indeterminateNoOtherLawProvidingOtherwise, kind, graver, perpetual,
    ⟨"offender"⟩, ⟨"delict"⟩, ⟨"penalty"⟩, absolute⟩

example : OriginalIndeterminateSelectionScreenByCanon1349
    (c1349OriginalForBatch006 .expiatory False False False) :=
  canon1349_1983_nonperpetual_ordinary_or_gravity_required_selection_meets_screen _
    True.intro rfl id (Or.inl ⟨id, by decide⟩)

example : OriginalIndeterminateSelectionScreenByCanon1349
    (c1349OriginalForBatch006 .censure False False True) :=
  canon1349_1983_nonperpetual_ordinary_or_gravity_required_selection_meets_screen _
    True.intro rfl id (Or.inr ⟨rfl, rfl, rfl, True.intro⟩)

example : ¬ OriginalIndeterminateSelectionScreenByCanon1349
    (c1349OriginalForBatch006 .censure False False False) :=
  fun h => (canon1349_1983_graver_indeterminate_penalty_needs_whole_gravity _ (Or.inr rfl) h).2.2.2

example : ¬ OriginalIndeterminateSelectionScreenByCanon1349
    (c1349OriginalForBatch006 .expiatory True True True) :=
  canon1349_1983_perpetual_penalty_never_selected_on_this_route _ True.intro

example : ¬ OriginalIndeterminateSelectionScreenByCanon1349
    { c1349OriginalForBatch006 .expiatory True False True with gravityReviewedPenalty := ⟨"other"⟩ } := by
  intro h
  have review := canon1349_1983_graver_indeterminate_penalty_needs_whole_gravity _ (Or.inl True.intro) h
  have wrong : ("other" : String) = "penalty" := congrArg CanonLaw.Ontology.EventId.key review.2.2.1
  contradiction

example : ¬ OriginalIndeterminateSelectionScreenByCanon1349
    { c1349OriginalForBatch006 .expiatory False False False with determination := .determinate } := by
  intro h
  have mismatch : PenaltyDeterminationStatusByCanon1349.determinate = .indeterminateNoOtherLawProvidingOtherwise := h.2.1
  contradiction

-- c.1349 (2021): both proportionality dimensions, local scope and absolute gravity.
def c1349RevisedForBatch006 (kind : SanctionKind) (graver perpetual absolute scandal harm : Prop) :
    IndeterminatePenaltySelectionByCanon1349 :=
  ⟨c1349OriginalForBatch006 kind graver perpetual absolute,
    ⟨"offender"⟩, ⟨"delict"⟩, ⟨"penalty"⟩, scandal, harm⟩

example : RevisedIndeterminateSelectionScreenByCanon1349
    (c1349RevisedForBatch006 .expiatory True False True True True) :=
  canon1349_2021_proportionate_nonperpetual_selection_meets_screen _
    True.intro rfl ⟨rfl, rfl, rfl, True.intro, True.intro⟩ id (Or.inr ⟨rfl, rfl, rfl, True.intro⟩)

example : RevisedIndeterminateSelectionScreenByCanon1349
    (c1349RevisedForBatch006 .censure False False False True True) :=
  canon1349_2021_proportionate_nonperpetual_selection_meets_screen _
    True.intro rfl ⟨rfl, rfl, rfl, True.intro, True.intro⟩ id (Or.inl id)

example : ¬ RevisedIndeterminateSelectionScreenByCanon1349
    (c1349RevisedForBatch006 .expiatory False False False True False) :=
  fun h => (canon1349_2021_requires_both_proportionality_parameters _ h).2.2.2.2

example : ¬ RevisedIndeterminateSelectionScreenByCanon1349
    (c1349RevisedForBatch006 .expiatory True False False True True) :=
  fun h => (canon1349_harsher_penalty_is_allowed_only_on_absolute_gravity_in_the_indeterminate_case _
    True.intro h).2.2.2

example : ¬ RevisedIndeterminateSelectionScreenByCanon1349
    (c1349RevisedForBatch006 .expiatory True True True True True) :=
  canon1349_prohibits_perpetual_penalty_selection _ True.intro

example : ¬ RevisedIndeterminateSelectionScreenByCanon1349
    { c1349RevisedForBatch006 .expiatory False False False True True with
      proportionalityReviewedPenalty := ⟨"other"⟩ } := by
  intro h
  have reviewed := canon1349_2021_requires_both_proportionality_parameters _ h
  have mismatch : ("other" : String) = "penalty" := congrArg CanonLaw.Ontology.EventId.key reviewed.2.2.1
  contradiction

example : ¬ RevisedIndeterminateSelectionScreenByCanon1349
    { c1349RevisedForBatch006 .expiatory False False False True True with
      candidate := { c1349OriginalForBatch006 .expiatory False False False with determination := .unreviewed } } := by
  intro h
  have mismatch : PenaltyDeterminationStatusByCanon1349.unreviewed = .indeterminateNoOtherLawProvidingOtherwise := h.2.1
  contradiction

-- c.1350 §1 (1983): always protect every necessary means for the nondismissal candidate.
def c1350SustenanceForBatch006 (kind : ClericalPenaltyKindByCanon1350)
    (available : Nat → Prop) : ClericalSustenanceCaseByCanon1350p1 :=
  ⟨⟨"cleric"⟩, ⟨"penalty"⟩, True, True, kind,
    fun p n => p.key = "cleric" ∧ (n = 1 ∨ n = 2),
    fun p q n => p.key = "cleric" ∧ q.key = "penalty" ∧ available n⟩

example : ClericalSustenanceMustBeProtectedByCanon1350p1
    (c1350SustenanceForBatch006 .otherThanDismissal (fun _ => False)) :=
  canon1350p1_1983_nondismissal_penalty_protects_clerical_sustenance _
    True.intro True.intro (by decide)

example : ClericalSustenanceSafeguardSatisfiedByCanon1350p1
    (c1350SustenanceForBatch006 .otherThanDismissal (fun n => n = 1 ∨ n = 2)) :=
  ⟨⟨True.intro, True.intro, by decide⟩, fun _ needed => ⟨rfl, rfl, needed.2⟩⟩

example : ¬ ClericalSustenanceSafeguardSatisfiedByCanon1350p1
    (c1350SustenanceForBatch006 .otherThanDismissal (fun n => n = 1)) := by
  intro h
  have missing : (2 : Nat) = 1 :=
    (canon1350p1_no_required_means_may_be_lost_under_safeguard _ h 2 ⟨rfl, Or.inr rfl⟩).2.2
  contradiction

example : ¬ ClericalSustenanceMustBeProtectedByCanon1350p1
    (c1350SustenanceForBatch006 .dismissalFromClericalState (fun _ => True)) :=
  canon1350p1_dismissal_is_outside_the_general_support_protection _ rfl

-- c.1350 §1 (2021): independent duty and same-candidate complete safeguard.
example : ClericalSustenanceMustBeProtectedByCanon1350p1
    (c1350SustenanceForBatch006 .otherThanDismissal (fun _ => False)) :=
  canon1350p1_penalty_except_dismissal_protects_necessary_sustenance _ True.intro True.intro (by decide)

example : ¬ ClericalSustenanceMustBeProtectedByCanon1350p1
    { c1350SustenanceForBatch006 .otherThanDismissal (fun _ => True) with
      subjectIsClericAtImposition := False } := fun h => h.1

example : ¬ ClericalSustenanceMustBeProtectedByCanon1350p1
    { c1350SustenanceForBatch006 .otherThanDismissal (fun _ => True) with
      proposedPenaltyIsToBeImposed := False } := fun h => h.2.1

example : ¬ ClericalSustenanceSafeguardSatisfiedByCanon1350p1
    { c1350SustenanceForBatch006 .otherThanDismissal (fun _ => True) with
      penaltyIdentity := ⟨"different"⟩ } := by
  intro h
  have mismatch : ("different" : String) = "penalty" :=
    (canon1350p1_no_required_means_may_be_lost_under_safeguard _ h 1 ⟨rfl, Or.inl rfl⟩).2.1
  contradiction

example : ¬ ClericalSustenanceMustBeProtectedByCanon1350p1
    (c1350SustenanceForBatch006 .dismissalFromClericalState (fun _ => True)) :=
  canon1350p1_dismissal_is_outside_the_general_support_protection _ rfl

-- c.1350 §2 (1983): actual dismissal-caused need, duty before support selection.
def c1350DismissalForBatch006 : DismissalCareCaseByCanon1350p2 :=
  ⟨⟨"dismissed"⟩, ⟨"dismissal"⟩, ⟨"ordinary"⟩,
    fun p e => p.key = "dismissed" ∧ e.key = "dismissal",
    fun p e => p.key = "dismissed" ∧ e.key = "dismissal",
    fun o p => o.key = "ordinary" ∧ p.key = "dismissed"⟩

theorem c1350DutyForBatch006 : OriginalCareDutyByCanon1350p2 c1350DismissalForBatch006 :=
  canon1350p2_1983_need_creates_care_duty_without_assuming_provision _
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

def c1350CareForBatch006 : DismissalCareProposalByCanon1350p2 :=
  ⟨c1350DismissalForBatch006, ⟨⟨"support"⟩, .otherAssistance⟩,
    fun _ => True, fun _ => True, fun _ _ => False⟩

example : OriginalBestPossibleCareScreenByCanon1350p2 c1350CareForBatch006 :=
  canon1350p2_1983_best_possible_care_proposal_meets_local_screen _
    c1350DutyForBatch006 ⟨True.intro, True.intro⟩ (fun _ _ => id)

example : ¬ OriginalCareDutyByCanon1350p2
    { c1350DismissalForBatch006 with trulyInNeedBecauseOfPenalty := (fun _ _ => False) } :=
  fun h => h.2.1

example : ¬ OriginalCareDutyByCanon1350p2
    { c1350DismissalForBatch006 with actuallyDismissedFromClericalStateByPenalty := (fun _ _ => False) } :=
  fun h => h.1

example : ¬ OriginalBestPossibleCareScreenByCanon1350p2
    { c1350CareForBatch006 with feasibleForOrdinaryToAssist := (fun _ => False) } :=
  fun h => h.2.1.1

example : ¬ OriginalBestPossibleCareScreenByCanon1350p2
    { c1350CareForBatch006 with betterCareForPersonThan := (fun a _ => a.id.key = "better") } := by
  intro h
  exact h.2.2 ⟨⟨"better"⟩, .otherAssistance⟩ ⟨True.intro, True.intro⟩ rfl

-- c.1350 §2 (2021): revised care duty and express excluded support methods.
example : OrdinaryMustProvideForDismissedClericByCanon1350p2 c1350DismissalForBatch006 :=
  canon1350p2_ordinary_provides_for_needy_dismissed_cleric _
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

example : RevisedBestPossibleCareScreenByCanon1350p2 c1350CareForBatch006 :=
  canon1350p2_2021_best_feasible_nonconferral_care_meets_local_screen _
    c1350DutyForBatch006 ⟨⟨True.intro, True.intro⟩, rfl⟩ (fun _ _ => id)

example : ¬ RevisedBestPossibleCareScreenByCanon1350p2
    { c1350CareForBatch006 with proposedMethod := ⟨⟨"office"⟩, .conferralOfOffice⟩ } :=
  canon1350p2_2021_prohibited_conferral_no_this_care_screen _ (by decide)

example : ¬ RevisedBestPossibleCareScreenByCanon1350p2
    { c1350CareForBatch006 with proposedMethod := ⟨⟨"ministry"⟩, .conferralOfMinistry⟩ } :=
  canon1350p2_2021_prohibited_conferral_no_this_care_screen _ (by decide)

example : ¬ RevisedBestPossibleCareScreenByCanon1350p2
    { c1350CareForBatch006 with proposedMethod := ⟨⟨"function"⟩, .conferralOfFunction⟩ } :=
  canon1350p2_2021_prohibited_conferral_no_this_care_screen _ (by decide)

-- Better excluded modes do not disqualify the best eligible assistance.
example : RevisedBestPossibleCareScreenByCanon1350p2
    { c1350CareForBatch006 with betterCareForPersonThan := (fun other _ => other.kind = .conferralOfOffice) } := by
  refine ⟨c1350DutyForBatch006, ⟨⟨True.intro, True.intro⟩, rfl⟩, ?_⟩
  intro other feasible better
  exact DismissalAssistanceKindByCanon1350p2.noConfusion (better.symm.trans feasible.2)

example : ¬ RevisedBestPossibleCareScreenByCanon1350p2
    { c1350CareForBatch006 with betterCareForPersonThan := (fun other _ => other.id.key = "better") } := by
  intro h
  exact h.2.2 ⟨⟨"better"⟩, .otherAssistance⟩ ⟨⟨True.intro, True.intro⟩, rfl⟩ rfl

-- c.1351 (1983): actual penalty personally follows offender, original authority roles.
def c1351ContinuityForBatch006 : ContinuingPenaltyByCanon1351 :=
  ⟨⟨"offender"⟩, ⟨"penalty"⟩,
    fun p q => p.key = "offender" ∧ q.key = "penalty",
    fun p q => p.key = "offender" ∧ q.key = "penalty",
    fun _ _ _ => .noneApplicable,
    fun a r q => a.key = "authority" ∧ r = .constituted ∧ q.key = "penalty",
    fun a => a.key = "authority"⟩

example : OriginalPenaltyStillBindsByCanon1351 c1351ContinuityForBatch006 :=
  canon1351_1983_authoritys_right_ending_does_not_end_penalty _
    ⟨"authority"⟩ .constituted
    ⟨Or.inl rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ => rfl)

example : PenaltyBindsAtLocationByCanon1351 c1351ContinuityForBatch006 ⟨"unrelated territory"⟩ :=
  canon1351_1983_penalty_binds_everywhere_after_authority_ceases c1351ContinuityForBatch006
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ => rfl) _

example : ¬ OriginalAuthorityRightEndedForPenaltyByCanon1351 c1351ContinuityForBatch006
    ⟨"authority"⟩ .declared := by
  intro h
  rcases h.1 with constituted | imposed <;> contradiction

example : ¬ PenaltyBindsAtLocationByCanon1351
    { c1351ContinuityForBatch006 with expressExceptionReview := (fun _ _ _ => .applicable) } ⟨"location"⟩ :=
  canon1351_express_legal_exception_blocks_continuity_rule _ _ rfl

example : ¬ OriginalPenaltyStillBindsByCanon1351
    { c1351ContinuityForBatch006 with noIndependentTerminationOfPenaltyReviewed := (fun _ _ => False) } :=
  fun h => (h ⟨"location"⟩).1.2

-- c.1351 (2021): declaration-specific cessation and local express exception.
def c1351DeclaredForBatch006 : ContinuingPenaltyByCanon1351 :=
  { c1351ContinuityForBatch006 with
    authorityPerformedRoleForPenalty :=
      (fun a r q => a.key = "authority" ∧ r = .declared ∧ q.key = "penalty") }

example : PenaltyContinuesByCanon1351 c1351DeclaredForBatch006 :=
  canon1351_2021_declaring_authority_right_ceasing_does_not_end_penalty _
    ⟨"authority"⟩ ⟨⟨rfl, rfl, rfl⟩, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ => rfl)

def c1351LocalExceptionForBatch006 : ContinuingPenaltyByCanon1351 :=
  { c1351ContinuityForBatch006 with
    expressExceptionReview := (fun _ _ loc => if loc.key = "excepted" then .applicable else .noneApplicable) }

example : PenaltyBindsAtLocationByCanon1351 c1351LocalExceptionForBatch006 ⟨"different"⟩ :=
  canon1351_2021_penalty_binds_at_place_without_applicable_exception _
    _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide)

example : ¬ PenaltyBindsAtLocationByCanon1351 c1351LocalExceptionForBatch006 ⟨"excepted"⟩ :=
  canon1351_express_legal_exception_blocks_continuity_rule _ _ (by decide)

example : ¬ PenaltyContinuesByCanon1351
    { c1351ContinuityForBatch006 with expressExceptionReview := (fun _ _ _ => .unreviewed) } := by
  intro h
  have incompatible : ExpressExceptionReviewByCanon1351.unreviewed = .noneApplicable :=
    (h ⟨"location"⟩).2
  contradiction

example : PenaltyContinuesByCanon1351
    { c1351ContinuityForBatch006 with authorityPerformedRoleForPenalty := (fun _ _ _ => False) } :=
  canon1351_penalty_survives_authority_ceasing_unless_law_says_otherwise _
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ => rfl)

-- c.1352 §1 (1983): current danger and precise underlying reception prohibition.
def c1352ReceptionForBatch006 (kind : SacramentalProhibitionActByCanon1352p1) :
    SacramentalReceptionProhibitionCaseByCanon1352p1 :=
  ⟨⟨"offender"⟩, ⟨"penalty"⟩, ⟨"reception"⟩, kind,
    fun p q a _ => p.key = "offender" ∧ q.key = "penalty" ∧ a.key = "reception",
    fun p t => p.key = "offender" ∧ 2 ≤ t.tick ∧ t.tick < 5⟩

example : SuspensionByDangerOfDeathByCanon1352p1
    (c1352ReceptionForBatch006 .receiveSacrament) ⟨2⟩ :=
  canon1352p1_1983_danger_of_death_suspends_sacrament_prohibition _
    _ ⟨rfl, rfl, rfl⟩ (Or.inl rfl) ⟨rfl, by decide, by decide⟩

example : SuspensionByDangerOfDeathByCanon1352p1
    (c1352ReceptionForBatch006 .receiveSacramental) ⟨4⟩ :=
  canon1352p1_1983_danger_of_death_suspends_sacrament_prohibition _
    _ ⟨rfl, rfl, rfl⟩ (Or.inr rfl) ⟨rfl, by decide, by decide⟩

example : ¬ SuspensionByDangerOfDeathByCanon1352p1
    (c1352ReceptionForBatch006 .receiveSacrament) ⟨5⟩ :=
  canon1352p1_no_current_danger_no_suspension_under_this_clause _ _
    (fun h => Nat.lt_irrefl 5 h.2.2)

example : ¬ SuspensionByDangerOfDeathByCanon1352p1
    (c1352ReceptionForBatch006 .celebrateSacrament) ⟨3⟩ := by
  intro h
  rcases h.2.1 with sacrament | sacramental <;> contradiction

example : ¬ SuspensionByDangerOfDeathByCanon1352p1
    { c1352ReceptionForBatch006 .receiveSacrament with prohibitedAct := ⟨"other"⟩ } ⟨3⟩ := by
  intro h
  have mismatch : ("other" : String) = "reception" := h.1.2.2
  contradiction

-- c.1352 §1 (2021): two explicit reception categories and exact temporal limits.
example : SuspensionByDangerOfDeathByCanon1352p1
    (c1352ReceptionForBatch006 .receiveSacramental) ⟨2⟩ :=
  canon1352p1_danger_of_death_suspends_sacramental_prohibition _
    _ ⟨rfl, rfl, rfl⟩ (Or.inr rfl) ⟨rfl, by decide, by decide⟩

example : ¬ SuspensionByDangerOfDeathByCanon1352p1
    (c1352ReceptionForBatch006 .receiveSacrament) ⟨1⟩ :=
  canon1352p1_no_current_danger_no_suspension_under_this_clause _ _
    (fun h => by have impossible : 2 ≤ 1 := h.2.1; omega)

example : ¬ SuspensionByDangerOfDeathByCanon1352p1
    { c1352ReceptionForBatch006 .receiveSacrament with underlyingPenaltyProhibitsActAt :=
        (fun _ _ _ _ => False) } ⟨3⟩ :=
  fun h => h.1

example : ¬ SuspensionByDangerOfDeathByCanon1352p1
    { c1352ReceptionForBatch006 .receiveSacrament with offenderInDangerOfDeathAt :=
        (fun p _ => p.key = "someone else") } ⟨3⟩ := by
  intro h
  have mismatch : ("offender" : String) = "someone else" := h.2.2
  contradiction

example : ¬ SuspensionByDangerOfDeathByCanon1352p1
    (c1352ReceptionForBatch006 .celebrateSacramental) ⟨3⟩ := by
  intro h
  rcases h.2.1 with sacrament | sacramental <;> contradiction

-- c.1352 §2 (1983): actual automatic penalty, exact place and partial extent.
def c1352ObservanceForBatch006 : PenaltyObservanceByCanon1352 :=
  ⟨⟨"offender"⟩, ⟨"penalty"⟩, ⟨"place"⟩, ⟨3⟩, .lataeSententiae,
    fun p q t => p.key = "offender" ∧ q.key = "penalty" ∧ t.tick = 3,
    fun p t l => p.key = "offender" ∧ t.tick = 3 ∧ l.key = "place",
    fun _ _ _ => .undeclared,
    fun _ _ place _ => if place.key = "place" then .nonnotorious else .notorious,
    fun _ _ a _ => a.key = "risk" ∨ a.key = "safe",
    fun _ _ a _ _ => a.key = "risk", fun _ _ _ _ _ => False⟩

theorem c1352ReviewForBatch006 : UndeclaredNonnotoriousAutomaticPenaltyReviewByCanon1352p2
    c1352ObservanceForBatch006 :=
  ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, by decide⟩

example : ObservanceDutySuspendedByCanon1352p2 c1352ObservanceForBatch006 ⟨"risk"⟩ :=
  canon1352p2_1983_undeclared_nonnotorious_penalty_suspends_only_for_risk _ _
    c1352ReviewForBatch006 (Or.inl rfl) (Or.inl rfl)

example : PartialObservanceDutySuspendedByCanon1352p2 c1352ObservanceForBatch006 := by
  refine ⟨⟨⟨"risk"⟩, ⟨c1352ReviewForBatch006, Or.inl rfl, Or.inl rfl⟩⟩,
    ⟨⟨"safe"⟩, Or.inr rfl, ?_⟩⟩
  intro h
  rcases h.2.2 with scandal | infamy
  · have mismatch : ("safe" : String) = "risk" := scandal
    contradiction
  · exact infamy

example : ¬ WholeObservanceDutySuspendedByCanon1352p2 c1352ObservanceForBatch006 := by
  intro h
  have impossible := canon1352p2_1983_whole_suspension_requires_every_component
    c1352ObservanceForBatch006 h ⟨"safe"⟩ (Or.inr rfl)
  rcases impossible.2.2 with scandal | infamy
  · have mismatch : ("safe" : String) = "risk" := scandal
    contradiction
  · exact infamy

example : WholeObservanceDutySuspendedByCanon1352p2
    { c1352ObservanceForBatch006 with cannotObserveComponentWithoutInfamy := (fun _ _ _ _ _ => True) } :=
  ⟨⟨⟨"risk"⟩, Or.inl rfl⟩, fun _ underlying =>
    ⟨⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, by decide⟩, underlying, Or.inr True.intro⟩⟩

example : ¬ ObservanceDutySuspendedByCanon1352p2
    { c1352ObservanceForBatch006 with declarationReview := (fun _ _ _ => .declared) } ⟨"risk"⟩ :=
  canon1352p2_declared_penalty_does_not_meet_unannounced_penalty_suspension _ _ rfl

-- c.1352 §2 (2021): actual local notoriety, exact mode and scoped partiality.
example : ObservanceDutySuspendedByCanon1352p2 c1352ObservanceForBatch006 ⟨"risk"⟩ :=
  canon1352p2_2021_current_local_risk_suspends_affected_observance _ _
    c1352ReviewForBatch006 (Or.inl rfl) (Or.inl rfl)

example : ¬ ObservanceDutySuspendedByCanon1352p2
    { c1352ObservanceForBatch006 with
      currentPlace := ⟨"other"⟩
      offenderAtPlace := (fun _ _ _ => True) } ⟨"risk"⟩ := by
  intro h
  have wrong : NotorietyReviewByCanon1352p2.notorious = .nonnotorious := h.1.2.2.2.2
  contradiction

example : ¬ ObservanceDutySuspendedByCanon1352p2
    { c1352ObservanceForBatch006 with mode := .ferendaeSententiae } ⟨"risk"⟩ := by
  intro h
  have wrong : PenaltyMode.ferendaeSententiae = .lataeSententiae := h.1.1
  contradiction

example : ¬ ObservanceDutySuspendedByCanon1352p2
    { c1352ObservanceForBatch006 with declarationReview := (fun _ _ _ => .unreviewed) } ⟨"risk"⟩ := by
  intro h
  have wrong : DeclarationReviewByCanon1352p2.unreviewed = .undeclared := h.1.2.2.2.1
  contradiction

example : ¬ ObservanceDutySuspendedByCanon1352p2
    { c1352ObservanceForBatch006 with localNotorietyReview := (fun _ _ _ _ => .unreviewed) } ⟨"risk"⟩ := by
  intro h
  have wrong : NotorietyReviewByCanon1352p2.unreviewed = .nonnotorious := h.1.2.2.2.2
  contradiction

example : ¬ WholeObservanceDutySuspendedByCanon1352p2 c1352ObservanceForBatch006 := by
  apply canon1352p2_2021_partial_suspension_does_not_establish_whole _
  refine ⟨⟨⟨"risk"⟩, ⟨c1352ReviewForBatch006, Or.inl rfl, Or.inl rfl⟩⟩,
    ⟨⟨"safe"⟩, Or.inr rfl, ?_⟩⟩
  intro h
  rcases h.2.2 with scandal | infamy
  · have wrong : ("safe" : String) = "risk" := scandal
    contradiction
  · exact infamy

-- c.1353 (1983): same contested decision and live qualified appeal/recourse.
def c1353AppealForBatch006 (decisionKind : PenalDecisionKindByCanon1353)
    (action : PenalDecisionActionByCanon1353) (challengeKind : PenalChallengeKindByCanon1353) :
    PenalAppealByCanon1353 :=
  ⟨⟨"decision"⟩, ⟨"offender"⟩, ⟨"penalty"⟩, decisionKind, action,
    fun d p q => d.key = "decision" ∧ p.key = "offender" ∧ q.key = "penalty",
    some ⟨⟨"challenge"⟩, ⟨"decision"⟩, challengeKind,
      fun q => q.key = "penalty", True, ⟨2⟩, some ⟨5⟩⟩⟩

example : PenalDecisionSuspensiveEffectByCanon1353
    (c1353AppealForBatch006 .judicialSentence .imposition .judicialAppeal) ⟨2⟩ := by
  refine ⟨⟨rfl, rfl, rfl⟩, Or.inl rfl, _, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩,
    True.intro, by decide, ?_⟩
  intro resolved eq
  cases eq
  decide

example : PenalDecisionSuspensiveEffectByCanon1353
    (c1353AppealForBatch006 .penalAdministrativeDecree .declaration .hierarchicalRecourse) ⟨4⟩ := by
  refine ⟨⟨rfl, rfl, rfl⟩, Or.inr rfl, _, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩,
    True.intro, by decide, ?_⟩
  intro resolved eq
  cases eq
  decide

example : ¬ PenalDecisionSuspensiveEffectByCanon1353
    (c1353AppealForBatch006 .judicialSentence .imposition .judicialAppeal) ⟨5⟩ := by
  intro h
  obtain ⟨ch, hch, active⟩ := h.2.2
  cases hch
  exact Nat.lt_irrefl 5 (active.2.2.2.2.2 ⟨5⟩ rfl)

example : ¬ PenalDecisionSuspensiveEffectByCanon1353
    { c1353AppealForBatch006 .judicialSentence .imposition .judicialAppeal with challenge := none } ⟨3⟩ :=
  canon1353_no_appeal_means_no_suspensive_effect_under_this_rule _ _ rfl

example : ¬ PenalDecisionSuspensiveEffectByCanon1353
    (c1353AppealForBatch006 .judicialSentence .imposition .hierarchicalRecourse) ⟨3⟩ := by
  intro h
  obtain ⟨ch, hch, active⟩ := h.2.2
  cases hch
  rcases active.2.2.1 with appeal | recourse
  · have wrong : PenalChallengeKindByCanon1353.hierarchicalRecourse = .judicialAppeal := appeal.2
    contradiction
  · have wrong : PenalDecisionKindByCanon1353.judicialSentence = .penalAdministrativeDecree := recourse.1
    contradiction

-- c.1353 (2021): exact challenged decision, covered penalty, qualification and timing.
example : ¬ PenalDecisionSuspensiveEffectByCanon1353
    (c1353AppealForBatch006 .judicialSentence .imposition .judicialAppeal) ⟨1⟩ := by
  intro h
  obtain ⟨ch, hch, active⟩ := h.2.2
  cases hch
  have early : 2 ≤ 1 := active.2.2.2.2.1
  omega

example : ¬ PenalDecisionSuspensiveEffectByCanon1353
    { c1353AppealForBatch006 .judicialSentence .imposition .judicialAppeal with
      challenge := some ⟨⟨"challenge"⟩, ⟨"another decision"⟩, .judicialAppeal,
        (fun _ => True), True, ⟨2⟩, none⟩ } ⟨3⟩ := by
  intro h
  obtain ⟨ch, hch, active⟩ := h.2.2
  cases hch
  have mismatch : ("another decision" : String) = "decision" :=
    congrArg CanonLaw.Ontology.EventId.key active.1
  contradiction

example : ¬ PenalDecisionSuspensiveEffectByCanon1353
    { c1353AppealForBatch006 .judicialSentence .imposition .judicialAppeal with
      challenge := some ⟨⟨"challenge"⟩, ⟨"decision"⟩, .judicialAppeal,
        (fun _ => False), True, ⟨2⟩, none⟩ } ⟨3⟩ := by
  intro h
  obtain ⟨ch, hch, active⟩ := h.2.2
  cases hch
  exact active.2.1

example : ¬ PenalDecisionSuspensiveEffectByCanon1353
    { c1353AppealForBatch006 .judicialSentence .imposition .judicialAppeal with
      challenge := some ⟨⟨"challenge"⟩, ⟨"decision"⟩, .judicialAppeal,
        (fun _ => True), False, ⟨2⟩, none⟩ } ⟨3⟩ := by
  intro h
  obtain ⟨ch, hch, active⟩ := h.2.2
  cases hch
  exact active.2.2.2.1

example : PenalDecisionSuspensiveEffectByCanon1353
    (c1353AppealForBatch006 .penalAdministrativeDecree .declaration .hierarchicalRecourse) ⟨2⟩ :=
  canon1353_filed_appeal_or_recourse_suspends_execution _ _ _
    ⟨rfl, rfl, rfl⟩ (Or.inr rfl) rfl
    ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩, True.intro, by decide, by
      intro resolved eq
      cases eq
      decide⟩

-- c.1354 §1 (1983): matching penal law/precept, penalty and competent person.
def c1354LawForBatch006 : CanonLaw.Ontology.VersionId :=
  ⟨⟨⟨⟨"CIC"⟩, 1315⟩, none, none⟩, "illustrative-penal-law"⟩

def c1354DispensationForBatch006 : DispensationRemissionCaseByCanon1354p1 :=
  ⟨.physical ⟨"authority"⟩, ⟨"offender"⟩, .law c1354LawForBatch006, ⟨"penalty"⟩,
    fun norm p => norm = .law c1354LawForBatch006 ∧ p.key = "penalty",
    fun a p law => a = .physical ⟨"authority"⟩ ∧ p.key = "offender" ∧ law = c1354LawForBatch006,
    fun _ _ _ => False⟩

example : RemissionCompetenceByCanon1354p1 c1354DispensationForBatch006 :=
  canon1354p1_1983_dispensation_or_exemption_is_additional_remission_power _
    ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

example : ¬ RemissionCompetenceByCanon1354p1
    { c1354DispensationForBatch006 with norm := .precept ⟨"precept"⟩ } :=
  canon1354p1_no_power_to_dispense_or_exempt_no_general_remission_competence _ id

example : ¬ RemissionCompetenceByCanon1354p1
    { c1354DispensationForBatch006 with associatedPenalty := ⟨"other"⟩ } := by
  intro h
  have mismatch : ("other" : String) = "penalty" := h.1.2
  contradiction

example : ¬ RemissionCompetenceByCanon1354p1
    { c1354DispensationForBatch006 with offender := ⟨"unrelated"⟩ } := by
  intro h
  have mismatch : ("unrelated" : String) = "offender" := h.2.2.1
  contradiction

-- c.1354 §1 (2021): precept-specific exemption power suffices independently.
def c1354PreceptForBatch006 : DispensationRemissionCaseByCanon1354p1 :=
  ⟨.physical ⟨"authority"⟩, ⟨"offender"⟩, .precept ⟨"precept"⟩, ⟨"penalty"⟩,
    fun n q => n = .precept ⟨"precept"⟩ ∧ q.key = "penalty",
    fun _ _ _ => False,
    fun a p act => a = .physical ⟨"authority"⟩ ∧ p.key = "offender" ∧ act.key = "precept"⟩

example : RemissionCompetenceByCanon1354p1 c1354PreceptForBatch006 :=
  canon1354p1_2021_same_norm_dispensation_or_exemption_establishes_competence _
    ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

example : ¬ RemissionCompetenceByCanon1354p1
    { c1354PreceptForBatch006 with authority := .physical ⟨"other"⟩ } := by
  intro h
  have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"other"⟩ = .physical ⟨"authority"⟩ := h.2.1
  have mismatch : ("other" : String) = "authority" :=
    congrArg CanonLaw.Ontology.PhysicalPersonId.key (CanonLaw.Ontology.SubjectId.physical.inj wrong)
  contradiction

example : ¬ RemissionCompetenceByCanon1354p1
    { c1354PreceptForBatch006 with norm := .precept ⟨"other"⟩ } := by
  intro h
  have mismatch : ("other" : String) = "precept" := h.2.2.2
  contradiction

example : ¬ RemissionCompetenceByCanon1354p1
    { c1354DispensationForBatch006 with canDispenseFromPenalLawForPerson := (fun _ _ _ => False) } :=
  canon1354p1_no_power_to_dispense_or_exempt_no_general_remission_competence _ id

-- c.1354 §2 (1983): constituting norm's grant capacity vs actual grant.
def c1354GrantForBatch006 : PenalNormRemissionGrantByCanon1354p2 :=
  ⟨.law c1354LawForBatch006, ⟨"penalty"⟩,
    fun n q => n = .law c1354LawForBatch006 ∧ q.key = "penalty",
    .physical ⟨"recipient"⟩, ⟨"offender"⟩,
    fun n q a p => n = .law c1354LawForBatch006 ∧ q.key = "penalty" ∧
      a = .physical ⟨"recipient"⟩ ∧ p.key = "offender"⟩

example : MayGrantRemissionPowerByCanon1354p2
    { c1354GrantForBatch006 with actualGrantForThisScope := (fun _ _ _ _ => False) } :=
  canon1354p2_1983_law_or_precept_can_grant_other_remission_power _ ⟨rfl, rfl⟩

example : RemissionCompetenceByCanon1354p2 c1354GrantForBatch006 :=
  canon1354p2_1983_actual_grant_establishes_additional_competence _
    ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩

example : ¬ RemissionCompetenceByCanon1354p2
    { c1354GrantForBatch006 with penalty := ⟨"another"⟩ } := by
  intro h
  have wrong : ("another" : String) = "penalty" := h.1.2
  contradiction

example : ¬ RemissionCompetenceByCanon1354p2
    { c1354GrantForBatch006 with actualGrantForThisScope := (fun _ _ _ _ => False) } :=
  canon1354p2_without_specific_law_or_precept_empowerment_no_competence _ id

-- c.1354 §2 (2021): precept may grant, actual empowerment requires exact scope.
def c1354PreceptGrantForBatch006 : PenalNormRemissionGrantByCanon1354p2 :=
  ⟨.precept ⟨"precept"⟩, ⟨"penalty"⟩,
    fun n q => n = .precept ⟨"precept"⟩ ∧ q.key = "penalty",
    .physical ⟨"recipient"⟩, ⟨"offender"⟩,
    fun n q a p => n = .precept ⟨"precept"⟩ ∧ q.key = "penalty" ∧
      a = .physical ⟨"recipient"⟩ ∧ p.key = "offender"⟩

example : MayGrantRemissionPowerByCanon1354p2
    { c1354PreceptGrantForBatch006 with actualGrantForThisScope := (fun _ _ _ _ => False) } :=
  canon1354p2_2021_constituting_norm_can_grant_remission_power _ ⟨rfl, rfl⟩

example : RemissionCompetenceByCanon1354p2 c1354PreceptGrantForBatch006 :=
  canon1354p2_2021_actual_grant_establishes_additional_competence _
    ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩

example : ¬ RemissionCompetenceByCanon1354p2
    { c1354PreceptGrantForBatch006 with proposedRemittingAuthority := .physical ⟨"other"⟩ } := by
  intro h
  have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"other"⟩ = .physical ⟨"recipient"⟩ := h.2.2.2.1
  have mismatch := congrArg CanonLaw.Ontology.PhysicalPersonId.key (CanonLaw.Ontology.SubjectId.physical.inj wrong)
  contradiction

example : ¬ RemissionCompetenceByCanon1354p2
    { c1354PreceptGrantForBatch006 with normValidlyConstitutesPenalty := (fun _ _ => False) } :=
  fun h => h.1

-- c.1354 §3 (1983): actual Apostolic reservation and strict-scope duty.
def c1354ReservationForBatch006 : ApostolicRemissionReservationByCanon1354p3 :=
  ⟨⟨"reservation"⟩, ⟨"penalty"⟩, .otherAuthority (.physical ⟨"recipient"⟩),
    fun r q a => r.key = "reservation" ∧ q.key = "penalty" ∧
      a = .otherAuthority (.physical ⟨"recipient"⟩),
    fun p a => p.key = "offender" ∧ a = .physical ⟨"recipient"⟩,
    fun p a => p.key = "offender" ∧ a = .physical ⟨"recipient"⟩, True⟩

example : StrictReservationInterpretationDutyByCanon1354p3
    { c1354ReservationForBatch006 with qualifiedStrictInterpretationReviewed := False } :=
  canon1354p3_1983_reserved_remission_requires_strict_interpretation _ ⟨rfl, rfl, rfl⟩

example : ReservationRespectedByCanon1354p3 c1354ReservationForBatch006 :=
  canon1354p3_1983_qualified_matching_strict_scope_respects_reservation _
    ⟨rfl, rfl, rfl⟩ True.intro (fun _ _ => Iff.rfl)

example : ¬ ReservationRespectedByCanon1354p3
    { c1354ReservationForBatch006 with proposedInterpretationScope := (fun _ _ => True) } := by
  intro h
  have mismatch : ("other" : String) = "offender" :=
    (canon1354p3_no_extra_case_under_respected_strict_interpretation _
      h ⟨"other"⟩ (.physical ⟨"recipient"⟩) True.intro).1
  contradiction

example : ¬ StrictReservationInterpretationDutyByCanon1354p3
    { c1354ReservationForBatch006 with penalty := ⟨"unrelated"⟩ } := by
  intro h
  have mismatch : ("unrelated" : String) = "penalty" := h.2.1
  contradiction

-- c.1354 §3 (2021): reservation to itself or others and precise reviewed scope.
def c1354SeeReservationForBatch006 : ApostolicRemissionReservationByCanon1354p3 :=
  { c1354ReservationForBatch006 with
    recipient := .apostolicSee
    actualApostolicSeeReservation := (fun r q a => r.key = "reservation" ∧ q.key = "penalty" ∧ a = .apostolicSee) }

example : StrictReservationInterpretationDutyByCanon1354p3 c1354SeeReservationForBatch006 :=
  canon1354p3_reservation_must_be_interpreted_strictly _ ⟨rfl, rfl, rfl⟩

example : ReservationRespectedByCanon1354p3 c1354SeeReservationForBatch006 :=
  canon1354p3_2021_qualified_strict_scope_respects_reservation _
    ⟨rfl, rfl, rfl⟩ True.intro (fun _ _ => Iff.rfl)

example : ¬ ReservationRespectedByCanon1354p3
    { c1354ReservationForBatch006 with qualifiedStrictInterpretationReviewed := False } :=
  fun h => h.2.1

example : ¬ ReservationRespectedByCanon1354p3
    { c1354ReservationForBatch006 with proposedInterpretationScope := (fun _ _ => False) } := by
  intro h
  exact (h.2.2 ⟨"offender"⟩ (.physical ⟨"recipient"⟩)).mpr ⟨rfl, rfl⟩

-- c.1355 §1 (1983): actual imposed or declared law penalty, no Apostolic reservation.
def c1355LawCaseForBatch006 (stage : LawPenaltyAttachmentStageByCanon1355)
    (reservation : ApostolicReservationStatusByCanon1355) : LawPenaltyRemissionCaseByCanon1355 :=
  ⟨⟨"offender"⟩, c1354LawForBatch006, ⟨"penalty"⟩, .physical ⟨"ordinary"⟩, .ferendaeSententiae,
    fun l q => l = c1354LawForBatch006 ∧ q.key = "penalty",
    fun p q => if p.key = "offender" ∧ q.key = "penalty" then stage else .notAttached,
    fun q => if q.key = "penalty" then reservation else .unreviewed⟩

example : OriginalLawPenaltyScopeByCanon1355p1
    (c1355LawCaseForBatch006 .imposed .notReservedToApostolicSee) :=
  canon1355p1_1983_law_and_actual_stage_and_no_apostolic_reservation_establish_scope _
    ⟨rfl, rfl⟩ (Or.inl (by decide)) (by decide)

example : OriginalLawPenaltyScopeByCanon1355p1
    (c1355LawCaseForBatch006 .declared .notReservedToApostolicSee) :=
  canon1355p1_1983_law_and_actual_stage_and_no_apostolic_reservation_establish_scope _
    ⟨rfl, rfl⟩ (Or.inr (by decide)) (by decide)

example : ¬ OriginalLawPenaltyScopeByCanon1355p1
    (c1355LawCaseForBatch006 .notAttached .notReservedToApostolicSee) := by
  intro h
  have stage := h.2.1
  simp [c1355LawCaseForBatch006] at stage

example : ¬ OriginalLawPenaltyScopeByCanon1355p1
    (c1355LawCaseForBatch006 .imposed .unreviewed) := by
  intro h
  have reviewed := h.2.2
  simp [c1355LawCaseForBatch006] at reviewed

example : ¬ OriginalLawPenaltyScopeByCanon1355p1
    { c1355LawCaseForBatch006 .imposed .notReservedToApostolicSee with
      lawConstitutesPenalty := (fun _ _ => False) } :=
  fun h => h.1

-- c.1355 §1 (2021): exact paired mode-stage scope with actual attachment.
example : RevisedLawPenaltyScopeByCanon1355p1
    (c1355LawCaseForBatch006 .imposed .notReservedToApostolicSee) :=
  canon1355p1_2021_exact_mode_stage_law_and_no_reservation_establish_scope _
    ⟨rfl, rfl⟩ (Or.inl ⟨rfl, by decide⟩) (by decide)

example : RevisedLawPenaltyScopeByCanon1355p1
    { c1355LawCaseForBatch006 .declared .notReservedToApostolicSee with mode := .lataeSententiae } :=
  canon1355p1_2021_exact_mode_stage_law_and_no_reservation_establish_scope _
    ⟨rfl, rfl⟩ (Or.inr ⟨rfl, by decide⟩) (by decide)

example : ¬ RevisedLawPenaltyScopeByCanon1355p1
    (c1355LawCaseForBatch006 .declared .notReservedToApostolicSee) := by
  intro h
  have paired := h.2.1
  simp [c1355LawCaseForBatch006] at paired

example : ¬ RevisedLawPenaltyScopeByCanon1355p1
    { c1355LawCaseForBatch006 .incurredUndeclared .notReservedToApostolicSee with mode := .lataeSententiae } := by
  intro h
  have paired := h.2.1
  simp [c1355LawCaseForBatch006] at paired

example : ¬ RevisedLawPenaltyScopeByCanon1355p1
    (c1355LawCaseForBatch006 .imposed .reservedToApostolicSee) := by
  intro h
  have reserved := h.2.2
  simp [c1355LawCaseForBatch006] at reserved

-- c.1355 §1 n.1 (1983): distinct same-penalty promotion/decree routes.
def c1355ParticipationForBatch006 : RemissionOrdinaryParticipationReviewByCanon1355p1i1 :=
  ⟨fun a => a = .physical ⟨"ordinary"⟩, ⟨"judicial"⟩, .impose,
    fun a p o q purpose => a = .physical ⟨"ordinary"⟩ ∧ p.key = "judicial" ∧
      o.key = "offender" ∧ q.key = "penalty" ∧ purpose = .impose,
    ⟨"decree"⟩, .impose, .physical ⟨"delegate"⟩,
    fun a actor d => a = .physical ⟨"ordinary"⟩ ∧ actor = .physical ⟨"delegate"⟩ ∧ d.key = "decree",
    fun actor d o q action => actor = .physical ⟨"delegate"⟩ ∧ d.key = "decree" ∧
      o.key = "offender" ∧ q.key = "penalty" ∧ action = .impose⟩

def c1355NoUndeclaredRelationsForBatch006 : UndeclaredRemissionRelationsByCanon1355p2 :=
  ⟨fun _ _ => False, ⟨"place"⟩, fun _ _ => False, fun _ _ => False, ⟨"offense"⟩,
    fun _ _ _ => False, fun _ _ _ => False, fun _ => False, ⟨"confession"⟩, ⟨"remission"⟩,
    fun _ _ _ => False, fun _ _ _ _ _ => False⟩

def c1355OriginalCaseForBatch006 : OriginalLawRemissionCaseByCanon1355 :=
  ⟨c1355LawCaseForBatch006 .imposed .notReservedToApostolicSee,
    c1355ParticipationForBatch006,
    ⟨⟨"place"⟩, fun _ _ => False, fun _ _ => False, .physical ⟨"ordinary"⟩,
      fun _ _ _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩, c1355NoUndeclaredRelationsForBatch006⟩

example : OriginalMayRemitLawPenaltyByCanon1355 c1355OriginalCaseForBatch006 .promotingOrdinary :=
  canon1355p1i1_1983_promoting_ordinary_has_first_remission_route _
    ⟨⟨rfl, rfl⟩, Or.inl (by decide), by decide⟩
    ⟨rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩

example : OriginalMayRemitLawPenaltyByCanon1355 c1355OriginalCaseForBatch006 .decreeImposingOrdinary :=
  canon1355p1i1_1983_decree_imposing_ordinary_has_separate_remission_route _
    ⟨⟨rfl, rfl⟩, Or.inl (by decide), by decide⟩
    ⟨rfl, Or.inl rfl, Or.inr ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

example : ¬ OriginalMayRemitLawPenaltyByCanon1355
    { c1355OriginalCaseForBatch006 with
      participation := { c1355ParticipationForBatch006 with promotedProceeding := ⟨"other"⟩ } }
    .promotingOrdinary := by
  intro h
  have mismatch : ("other" : String) = "judicial" := h.2.2.2.2.1
  contradiction

example : ¬ OriginalMayRemitLawPenaltyByCanon1355
    { c1355OriginalCaseForBatch006 with
      participation := { c1355ParticipationForBatch006 with actorAuthorizedByOrdinary := (fun _ _ _ => False) } }
    .decreeImposingOrdinary := by
  intro h
  rcases h.2.2.2.1 with personal | authorized
  · have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"delegate"⟩ = .physical ⟨"ordinary"⟩ := personal
    have mismatch := congrArg CanonLaw.Ontology.PhysicalPersonId.key (CanonLaw.Ontology.SubjectId.physical.inj wrong)
    contradiction
  · exact authorized

-- c.1355 §1 n.1 (2021): exact paired parent scope and both authority routes.
def c1355RevisedCaseForBatch006 : RemissionCaseByCanon1355 :=
  ⟨c1355LawCaseForBatch006 .imposed .notReservedToApostolicSee,
    c1355ParticipationForBatch006,
    ⟨⟨"place"⟩, fun _ _ => False, fun _ _ => False, .physical ⟨"ordinary"⟩,
      fun _ _ _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩, c1355NoUndeclaredRelationsForBatch006⟩

example : CanRemitByCanon1355 c1355RevisedCaseForBatch006 .promotingOrdinary :=
  canon1355p1_promoting_ordinary_remits_unreserved_penalty _
    ⟨⟨rfl, rfl⟩, Or.inl ⟨rfl, by decide⟩, by decide⟩
    ⟨rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩

example : CanRemitByCanon1355 c1355RevisedCaseForBatch006 .decreeImposingOrdinary :=
  canon1355p1_decree_imposing_ordinary_has_separate_remission_route _
    ⟨⟨rfl, rfl⟩, Or.inl ⟨rfl, by decide⟩, by decide⟩
    ⟨rfl, Or.inl rfl, Or.inr ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

example : CanRemitByCanon1355
    { c1355RevisedCaseForBatch006 with
      participation := { c1355ParticipationForBatch006 with
        decreeActor := .physical ⟨"ordinary"⟩
        actorAuthorizedByOrdinary := (fun _ _ _ => False)
        actorActuallyDecreedPenalty := (fun a d o q action => a = .physical ⟨"ordinary"⟩ ∧
          d.key = "decree" ∧ o.key = "offender" ∧ q.key = "penalty" ∧ action = .impose) } }
    .decreeImposingOrdinary :=
  canon1355p1_decree_imposing_ordinary_has_separate_remission_route _
    ⟨⟨rfl, rfl⟩, Or.inl ⟨rfl, by decide⟩, by decide⟩
    ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩

example : ¬ CanRemitByCanon1355
    { c1355RevisedCaseForBatch006 with
      participation := { c1355ParticipationForBatch006 with proceedingPurpose := .other } }
    .promotingOrdinary := by
  intro h
  rcases h.2.2.1 with impose | declare <;> contradiction

example : ¬ CanRemitByCanon1355
    { c1355RevisedCaseForBatch006 with
      participation := { c1355ParticipationForBatch006 with decree := ⟨"unrelated"⟩ } }
    .decreeImposingOrdinary := by
  intro h
  have mismatch : ("unrelated" : String) = "decree" := h.2.2.2.2.2.1
  contradiction

-- c.1355 §1 n.2 (1983): actual location and consultation of relevant Ordinary.
def c1355LocalReviewForBatch006 : LocalOrdinaryConsultationReviewByCanon1355p1i2 :=
  ⟨⟨"place"⟩, fun p l => p.key = "offender" ∧ l.key = "place",
    fun a l => a = .physical ⟨"local"⟩ ∧ l.key = "place",
    .physical ⟨"ordinary"⟩,
    fun a b p q => a = .physical ⟨"local"⟩ ∧ b = .physical ⟨"ordinary"⟩ ∧
      p.key = "offender" ∧ q.key = "penalty",
    fun _ _ _ => False, fun _ _ _ => False⟩

def c1355OriginalLocalForBatch006 : OriginalLawRemissionCaseByCanon1355 :=
  { c1355OriginalCaseForBatch006 with
    base := { c1355OriginalCaseForBatch006.base with prospectiveRemitter := .physical ⟨"local"⟩ }
    localConsultation := c1355LocalReviewForBatch006 }

example : OriginalMayRemitLawPenaltyByCanon1355 c1355OriginalLocalForBatch006 .localOrdinary :=
  canon1355p1i2_1983_local_ordinary_needs_presence_and_consultation _
    ⟨⟨rfl, rfl⟩, Or.inl (by decide), by decide⟩
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, Or.inl ⟨rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩,
      Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

example : OriginalMayRemitLawPenaltyByCanon1355
    { c1355OriginalLocalForBatch006 with
      localConsultation := { c1355LocalReviewForBatch006 with
        actualPriorConsultation := (fun _ _ _ _ => False)
        extraordinaryCircumstances := (fun _ _ _ => True)
        consultationImpossibleBecauseOfCircumstances := (fun _ _ _ => True) } } .localOrdinary :=
  canon1355p1i2_1983_local_ordinary_needs_presence_and_consultation _
    ⟨⟨rfl, rfl⟩, Or.inl (by decide), by decide⟩
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, Or.inl ⟨rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩,
      Or.inr ⟨True.intro, True.intro⟩⟩

example : ¬ OriginalMayRemitLawPenaltyByCanon1355
    { c1355OriginalLocalForBatch006 with
      localConsultation := { c1355LocalReviewForBatch006 with currentPresenceOfOffender := (fun _ _ => False) } }
    .localOrdinary := fun h => h.2.1

example : ¬ OriginalMayRemitLawPenaltyByCanon1355
    { c1355OriginalLocalForBatch006 with
      localConsultation := { c1355LocalReviewForBatch006 with
        actualPriorConsultation := (fun _ _ _ _ => False)
        extraordinaryCircumstances := (fun _ _ _ => True) } } .localOrdinary := by
  intro h
  rcases h.2.2.2.2 with consulted | exc
  · exact consulted
  · exact exc.2

example : ¬ OriginalMayRemitLawPenaltyByCanon1355
    { c1355OriginalLocalForBatch006 with
      localConsultation := { c1355LocalReviewForBatch006 with referencedOrdinary := .physical ⟨"unrelated"⟩ } }
    .localOrdinary := by
  intro h
  rcases h.2.2.2.1 with promotion | decree
  · have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"unrelated"⟩ = .physical ⟨"ordinary"⟩ := promotion.1
    have mismatch := congrArg CanonLaw.Ontology.PhysicalPersonId.key (CanonLaw.Ontology.SubjectId.physical.inj wrong)
    contradiction
  · have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"unrelated"⟩ = .physical ⟨"ordinary"⟩ := decree.1
    have mismatch := congrArg CanonLaw.Ontology.PhysicalPersonId.key (CanonLaw.Ontology.SubjectId.physical.inj wrong)
    contradiction

-- c.1355 §1 n.2 (2021): current place cannot be replaced by offense-site relation.
def c1355RevisedLocalForBatch006 : RemissionCaseByCanon1355 :=
  { c1355RevisedCaseForBatch006 with
    base := { c1355RevisedCaseForBatch006.base with prospectiveRemitter := .physical ⟨"local"⟩ }
    localConsultation := c1355LocalReviewForBatch006 }

example : CanRemitByCanon1355 c1355RevisedLocalForBatch006 .ordinaryOfPlaceAfterConsultation :=
  canon1355p1i2_local_ordinary_requires_place_and_consultation _
    ⟨⟨rfl, rfl⟩, Or.inl ⟨rfl, by decide⟩, by decide⟩
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, Or.inl ⟨rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩,
      Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

example : CanRemitByCanon1355
    { c1355RevisedLocalForBatch006 with
      localConsultation := { c1355LocalReviewForBatch006 with
        actualPriorConsultation := (fun _ _ _ _ => False)
        extraordinaryCircumstances := (fun _ _ _ => True)
        consultationImpossibleBecauseOfCircumstances := (fun _ _ _ => True) } }
    .ordinaryOfPlaceAfterConsultation :=
  canon1355p1i2_local_ordinary_requires_place_and_consultation _
    ⟨⟨rfl, rfl⟩, Or.inl ⟨rfl, by decide⟩, by decide⟩
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, Or.inl ⟨rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩,
      Or.inr ⟨True.intro, True.intro⟩⟩

example : ¬ CanRemitByCanon1355
    { c1355RevisedLocalForBatch006 with
      undeclaredRelations := { c1355NoUndeclaredRelationsForBatch006 with
        qualifiedOrdinaryOfTerritory := (fun _ _ => True)
        penaltyForOffenseOfPerson := (fun _ _ _ => True)
        offenderCommittedOffenseIn := (fun _ _ _ => True) }
      localConsultation := { c1355LocalReviewForBatch006 with currentPresenceOfOffender := (fun _ _ => False) } }
    .ordinaryOfPlaceAfterConsultation :=
  fun h => h.2.1

example : ¬ CanRemitByCanon1355
    { c1355RevisedLocalForBatch006 with
      localConsultation := { c1355LocalReviewForBatch006 with
        actualPriorConsultation := (fun _ _ _ _ => False)
        consultationImpossibleBecauseOfCircumstances := (fun _ _ _ => True) } }
    .ordinaryOfPlaceAfterConsultation := by
  intro h
  rcases h.2.2.2.2 with consulted | exception
  · exact consulted
  · exact exception.1

-- c.1355 §2 (1983): independent subject/territory/actual sacramental confession routes.
def c1355UndeclaredForBatch006 : LawPenaltyRemissionCaseByCanon1355 :=
  { c1355LawCaseForBatch006 .incurredUndeclared .notReservedToApostolicSee with mode := .lataeSententiae }

theorem c1355UndeclaredScopeForBatch006 :
    UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c1355UndeclaredForBatch006 :=
  ⟨⟨rfl, rfl⟩, rfl, by decide, by decide⟩

def c1355RelationsForBatch006 : UndeclaredRemissionRelationsByCanon1355p2 :=
  { c1355NoUndeclaredRelationsForBatch006 with
    qualifiedOrdinaryOfSubject := (fun a p => a = .physical ⟨"ordinary"⟩ ∧ p.key = "offender")
    qualifiedOrdinaryOfTerritory := (fun a l => a = .physical ⟨"ordinary"⟩ ∧ l.key = "place")
    penaltyForOffenseOfPerson := (fun q p e => q.key = "penalty" ∧ p.key = "offender" ∧ e.key = "offense")
    offenderCommittedOffenseIn := (fun p e l => p.key = "offender" ∧ e.key = "offense" ∧ l.key = "place") }

def c1355OriginalUndeclaredForBatch006 : OriginalLawRemissionCaseByCanon1355 :=
  { c1355OriginalCaseForBatch006 with
    base := c1355UndeclaredForBatch006
    undeclaredRelations := c1355RelationsForBatch006 }

example : OriginalMayRemitLawPenaltyByCanon1355 c1355OriginalUndeclaredForBatch006 .subjectOrdinary :=
  ⟨c1355UndeclaredScopeForBatch006, rfl, rfl⟩

example : OriginalMayRemitLawPenaltyByCanon1355 c1355OriginalUndeclaredForBatch006 .territoryOrOffenseOrdinary :=
  ⟨c1355UndeclaredScopeForBatch006, ⟨rfl, rfl⟩, Or.inr ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩

example : ¬ OriginalMayRemitLawPenaltyByCanon1355
    { c1355OriginalUndeclaredForBatch006 with
      undeclaredRelations := { c1355RelationsForBatch006 with offense := ⟨"unrelated"⟩ } }
    .territoryOrOffenseOrdinary := by
  intro h
  rcases h.2.2 with present | committed
  · exact present
  · have mismatch : ("unrelated" : String) = "offense" := committed.1.2.2
    contradiction

def c1355ConfessionFactsForBatch006 : UndeclaredRemissionRelationsByCanon1355p2 :=
  { c1355NoUndeclaredRelationsForBatch006 with
    qualifiedBishop := (fun a => a = .physical ⟨"bishop"⟩)
    actualSacramentalConfessionWith := (fun a p e => a = .physical ⟨"bishop"⟩ ∧ p.key = "offender" ∧ e.key = "confession")
    proposedRemissionWithinConfession := (fun r e a p q => r.key = "remission" ∧ e.key = "confession" ∧
      a = .physical ⟨"bishop"⟩ ∧ p.key = "offender" ∧ q.key = "penalty") }

def c1355OriginalBishopForBatch006 : OriginalLawRemissionCaseByCanon1355 :=
  { c1355OriginalUndeclaredForBatch006 with
    base := { c1355UndeclaredForBatch006 with prospectiveRemitter := .physical ⟨"bishop"⟩ }
    undeclaredRelations := c1355ConfessionFactsForBatch006 }

example : OriginalMayRemitLawPenaltyByCanon1355 c1355OriginalBishopForBatch006 .bishopInConfession :=
  ⟨c1355UndeclaredScopeForBatch006, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

example : ¬ OriginalMayRemitLawPenaltyByCanon1355
    { c1355OriginalBishopForBatch006 with
      undeclaredRelations := { c1355ConfessionFactsForBatch006 with
        proposedRemissionWithinConfession := (fun _ _ _ _ _ => False) } } .bishopInConfession :=
  fun h => h.2.2.2

example : OriginalMayRemitLawPenaltyByCanon1355 c1355OriginalBishopForBatch006 .subjectOrdinary ∨
    OriginalMayRemitLawPenaltyByCanon1355 c1355OriginalBishopForBatch006 .territoryOrOffenseOrdinary ∨
    OriginalMayRemitLawPenaltyByCanon1355 c1355OriginalBishopForBatch006 .bishopInConfession :=
  canon1355p2_1983_undeclared_automatic_law_penalty_has_three_routes _
    c1355UndeclaredScopeForBatch006 (Or.inr (Or.inr ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩))

-- c.1355 §2 (2021): parent scope independent of candidate role.
example : UndeclaredAutomaticLawPenaltyScopeByCanon1355p2 c1355UndeclaredForBatch006 :=
  canon1355p2_2021_undeclared_automatic_law_penalty_unreserved_scope _
    ⟨rfl, rfl⟩ rfl (by decide) (by decide)

example : ¬ UndeclaredAutomaticLawPenaltyScopeByCanon1355p2
    { c1355UndeclaredForBatch006 with mode := .ferendaeSententiae } := by
  intro h
  have wrong : PenaltyMode.ferendaeSententiae = .lataeSententiae := h.2.1
  contradiction

example : ¬ UndeclaredAutomaticLawPenaltyScopeByCanon1355p2
    { c1355LawCaseForBatch006 .declared .notReservedToApostolicSee with mode := .lataeSententiae } := by
  intro h
  have stage := h.2.2.1
  simp [c1355LawCaseForBatch006] at stage

example : ¬ UndeclaredAutomaticLawPenaltyScopeByCanon1355p2
    { c1355LawCaseForBatch006 .incurredUndeclared .unreviewed with mode := .lataeSententiae } := by
  intro h
  have reservation := h.2.2.2
  simp [c1355LawCaseForBatch006] at reservation

example : ¬ UndeclaredAutomaticLawPenaltyScopeByCanon1355p2
    { c1355UndeclaredForBatch006 with lawConstitutesPenalty := (fun _ _ => False) } :=
  fun h => h.1

-- c.1355 §2 n.1 (2021): personal subject relationship independent of territory.
def c1355RevisedSubjectForBatch006 : RemissionCaseByCanon1355 :=
  { c1355RevisedCaseForBatch006 with
    base := c1355UndeclaredForBatch006
    undeclaredRelations := { c1355NoUndeclaredRelationsForBatch006 with
      qualifiedOrdinaryOfSubject := (fun a p => a = .physical ⟨"ordinary"⟩ ∧ p.key = "offender") } }

example : CanRemitByCanon1355 c1355RevisedSubjectForBatch006 .ordinaryOfSubordinate :=
  canon1355p2i1_ordinary_can_remit_undeclared_automatic_penalty_of_subject _
    c1355UndeclaredScopeForBatch006 ⟨rfl, rfl⟩

example : ¬ CanRemitByCanon1355
    { c1355RevisedSubjectForBatch006 with
      base := { c1355UndeclaredForBatch006 with prospectiveRemitter := .physical ⟨"other"⟩ } }
    .ordinaryOfSubordinate := by
  intro h
  have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"other"⟩ = .physical ⟨"ordinary"⟩ := h.2.1
  have mismatch := congrArg CanonLaw.Ontology.PhysicalPersonId.key (CanonLaw.Ontology.SubjectId.physical.inj wrong)
  contradiction

example : ¬ CanRemitByCanon1355
    { c1355RevisedSubjectForBatch006 with undeclaredRelations := c1355NoUndeclaredRelationsForBatch006 }
    .ordinaryOfSubordinate := fun h => h.2

-- c.1355 §2 n.2 (2021): alternate actual place or relevant offense in territory.
def c1355RevisedTerritoryForBatch006 : RemissionCaseByCanon1355 :=
  { c1355RevisedSubjectForBatch006 with undeclaredRelations := c1355RelationsForBatch006 }

example : CanRemitByCanon1355 c1355RevisedTerritoryForBatch006 .ordinaryOfTerritoryOrOffensePlace :=
  canon1355p2i2_local_ordinary_requires_territorial_presence_or_offense _
    c1355UndeclaredScopeForBatch006 ⟨⟨rfl, rfl⟩, Or.inr ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩

example : CanRemitByCanon1355
    { c1355RevisedTerritoryForBatch006 with
      undeclaredRelations := { c1355RelationsForBatch006 with
        offenderCurrentlyPresentIn := (fun p l => p.key = "offender" ∧ l.key = "place")
        penaltyForOffenseOfPerson := (fun _ _ _ => False) } } .ordinaryOfTerritoryOrOffensePlace :=
  canon1355p2i2_local_ordinary_requires_territorial_presence_or_offense _
    c1355UndeclaredScopeForBatch006 ⟨⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

example : ¬ CanRemitByCanon1355
    { c1355RevisedTerritoryForBatch006 with
      undeclaredRelations := { c1355RelationsForBatch006 with offense := ⟨"other"⟩ } }
    .ordinaryOfTerritoryOrOffensePlace := by
  intro h
  rcases h.2.2 with present | offense
  · exact present
  · have mismatch : ("other" : String) = "offense" := offense.1.2.2
    contradiction

example : ¬ CanRemitByCanon1355
    { c1355RevisedTerritoryForBatch006 with
      undeclaredRelations := { c1355RelationsForBatch006 with qualifiedOrdinaryOfTerritory := (fun _ _ => False) } }
    .ordinaryOfTerritoryOrOffensePlace := fun h => h.2.1

-- c.1355 §2 n.3 (2021): any qualified Bishop, within same actual confession only.
def c1355RevisedBishopForBatch006 : RemissionCaseByCanon1355 :=
  { c1355RevisedSubjectForBatch006 with
    base := { c1355UndeclaredForBatch006 with prospectiveRemitter := .physical ⟨"bishop"⟩ }
    undeclaredRelations := c1355ConfessionFactsForBatch006 }

example : CanRemitByCanon1355 c1355RevisedBishopForBatch006 .bishopInSacramentalConfession :=
  canon1355p2_bishop_can_remit_undeclared_latae_penalty_in_confession _
    c1355UndeclaredScopeForBatch006 ⟨rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

example : ¬ CanRemitByCanon1355
    { c1355RevisedBishopForBatch006 with
      undeclaredRelations := { c1355ConfessionFactsForBatch006 with qualifiedBishop := (fun _ => False) } }
    .bishopInSacramentalConfession := fun h => h.2.1

example : ¬ CanRemitByCanon1355
    { c1355RevisedBishopForBatch006 with
      undeclaredRelations := { c1355ConfessionFactsForBatch006 with confession := ⟨"other confession"⟩ } }
    .bishopInSacramentalConfession := by
  intro h
  have wrong : ("other confession" : String) = "confession" := h.2.2.1.2.2
  contradiction

example : ¬ CanRemitByCanon1355
    { c1355RevisedBishopForBatch006 with
      undeclaredRelations := { c1355ConfessionFactsForBatch006 with proposedRemission := ⟨"different remission"⟩ } }
    .bishopInSacramentalConfession := by
  intro h
  have wrong : ("different remission" : String) = "remission" := h.2.2.2.1
  contradiction

-- c.1356 §1 (1983): actual precept, non-Apostolic author and attached penalty.
def c1356ScopeForBatch006 (stage : LawPenaltyAttachmentStageByCanon1355)
    (issuerReview : PreceptIssuerReviewByCanon1356) : PreceptPenaltyScopeByCanon1356 :=
  ⟨⟨"offender"⟩, ⟨"penalty"⟩, ⟨"precept"⟩, .physical ⟨"author"⟩, .physical ⟨"remitter"⟩,
    .ferendaeSententiae, fun p q => p.key = "precept" ∧ q.key = "penalty",
    fun a p => a = .physical ⟨"author"⟩ ∧ p.key = "precept",
    fun a p => if a = .physical ⟨"author"⟩ ∧ p.key = "precept" then issuerReview else .unreviewed,
    fun p q => if p.key = "offender" ∧ q.key = "penalty" then stage else .notAttached⟩

example : ParentPreceptPenaltyScopeByCanon1356p1 (c1356ScopeForBatch006 .imposed .issuedByOtherAuthority) :=
  canon1356p1_1983_actual_precept_penalty_and_nonapostolic_author_establish_scope _
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (Or.inl (by decide))

example : ParentPreceptPenaltyScopeByCanon1356p1
    { c1356ScopeForBatch006 .incurredUndeclared .issuedByOtherAuthority with mode := .lataeSententiae } :=
  canon1356p1_1983_actual_precept_penalty_and_nonapostolic_author_establish_scope _
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by decide) (Or.inr (Or.inr ⟨rfl, by decide⟩))

example : ¬ ParentPreceptPenaltyScopeByCanon1356p1 (c1356ScopeForBatch006 .imposed .unreviewed) := by
  intro h
  have issuer := h.2.2.1
  simp [c1356ScopeForBatch006] at issuer

example : ¬ ParentPreceptPenaltyScopeByCanon1356p1 (c1356ScopeForBatch006 .notAttached .issuedByOtherAuthority) := by
  intro h
  have attached := h.2.2.2
  simp [PreceptPenaltyAttachedForRemissionByCanon1356, c1356ScopeForBatch006] at attached

example : ¬ ParentPreceptPenaltyScopeByCanon1356p1
    { c1356ScopeForBatch006 .imposed .issuedByOtherAuthority with precept := ⟨"other"⟩ } := by
  intro h
  have wrong : ("other" : String) = "precept" := h.1.1
  contradiction

-- c.1356 §1 revised: same parent condition, full competence still requires role and consultation.
def local1356PresenceForBatch006 : LocalOrdinaryPresenceByCanon1356 :=
  ⟨⟨"place"⟩, fun p t => p.key = "offender" ∧ t.key = "place",
    fun o t => o = .physical ⟨"remitter"⟩ ∧ t.key = "place"⟩

def original1356ConsultationForBatch006 : PreceptRemissionConsultationByCanon1356 :=
  ⟨⟨"remission"⟩, fun _ a o p pr r => a = .physical ⟨"author"⟩ ∧ o.key = "offender" ∧
      p.key = "penalty" ∧ pr.key = "precept" ∧ r.key = "remission",
    fun _ _ _ _ => False, fun _ _ _ _ => False⟩

def no1356ConsultationForBatch006 : PreceptRemissionConsultationByCanon1356 :=
  { original1356ConsultationForBatch006 with priorConsultationOf := fun _ _ _ _ _ _ => False }

def revised1356ParentForBatch006 (stage : LawPenaltyAttachmentStageByCanon1355)
    (issuer : PreceptIssuerReviewByCanon1356) : PreceptPenaltyRemissionByCanon1356 :=
  ⟨c1356ScopeForBatch006 stage issuer, local1356PresenceForBatch006, c1355ParticipationForBatch006, no1356ConsultationForBatch006, fun _ _ _ => False⟩

example : CanRemitPreceptPenaltyByCanon1356p1 (revised1356ParentForBatch006 .imposed .issuedByOtherAuthority) :=
  canon1356p1_actual_nonapostolic_precept_penalty_establishes_parent_scope _
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by decide) (Or.inl (by decide))

example : ¬ CanRemitPreceptPenaltyByCanon1356p1 (revised1356ParentForBatch006 .declared .issuedByApostolicSee) :=
  canon1356p1_apostolic_see_precept_is_outside_these_remission_powers _ (by decide)

example : ¬ CanRemitPreceptPenaltyByCanon1356p1 (revised1356ParentForBatch006 .imposed .unreviewed) := by
  intro h
  have issuer := h.2.2.1
  simp [revised1356ParentForBatch006, c1356ScopeForBatch006] at issuer

example : ¬ CanRemitPreceptPenaltyByCanon1356p1
    { revised1356ParentForBatch006 .imposed .issuedByOtherAuthority with
      base := { c1356ScopeForBatch006 .imposed .issuedByOtherAuthority with precept := ⟨"other"⟩ } } := by
  intro h
  have wrong : ("other" : String) = "precept" := h.1.1
  contradiction

example : CanRemitPreceptPenaltyByCanon1356p1
    { revised1356ParentForBatch006 .incurredUndeclared .issuedByOtherAuthority with
      base := { c1356ScopeForBatch006 .incurredUndeclared .issuedByOtherAuthority with mode := .lataeSententiae } } :=
  canon1356p1_actual_nonapostolic_precept_penalty_establishes_parent_scope _
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by decide) (Or.inr (Or.inr ⟨rfl,by decide⟩))

-- c.1356 §1 n.1 (1983): same offender, current territory and prospective local Ordinary.
def oldLocal1356ForBatch006 : OriginalPreceptRemissionCaseByCanon1356 :=
  ⟨c1356ScopeForBatch006 .imposed .issuedByOtherAuthority, local1356PresenceForBatch006,
    c1355ParticipationForBatch006, original1356ConsultationForBatch006⟩

example : OriginalMayRemitPreceptPenaltyByCanon1356 oldLocal1356ForBatch006 .localOrdinary :=
  canon1356p1i1_1983_local_ordinary_requires_local_presence _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,Or.inl (by decide)⟩ ⟨⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩⟩ ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

example : ¬ OriginalPreceptCompetenceByCanon1356p1
    { oldLocal1356ForBatch006 with base := { oldLocal1356ForBatch006.base with prospectiveRemitter := .physical ⟨"other"⟩ } }
    .localOrdinary := by
  intro h
  have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"other"⟩ = .physical ⟨"remitter"⟩ := h.2.2.1
  contradiction

example : ¬ ActualLocalOrdinaryByCanon1356
    { oldLocal1356ForBatch006.base with offender := ⟨"other"⟩ } local1356PresenceForBatch006 := by
  intro h
  have wrong : ("other" : String) = "offender" := h.1.1
  contradiction

-- c.1356 §1 n.1 revised: author of the same qualifying precept.
def revised1356AuthorForBatch006 : PreceptPenaltyRemissionByCanon1356 :=
  { revised1356ParentForBatch006 .imposed .issuedByOtherAuthority with
    base := { c1356ScopeForBatch006 .imposed .issuedByOtherAuthority with prospectiveRemitter := .physical ⟨"author"⟩ },
    consultation := original1356ConsultationForBatch006 }

example : MayRemitByCanon1356Role revised1356AuthorForBatch006 .authorOfPrecept :=
  canon1356p1i1_precept_author_may_remit_after_required_consultation _
    rfl ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,Or.inl (by decide)⟩ ⟨⟨rfl,rfl⟩,Or.inl ⟨.physical ⟨"author"⟩,Or.inl ⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩

example : ¬ MayRemitByCanon1356Role (revised1356ParentForBatch006 .imposed .issuedByOtherAuthority) .authorOfPrecept := by
  intro h
  have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"remitter"⟩ = .physical ⟨"author"⟩ := h.1
  contradiction

example : ¬ MayRemitByCanon1356Role
    { revised1356AuthorForBatch006 with base := { revised1356AuthorForBatch006.base with precept := ⟨"other"⟩ } }
    .authorOfPrecept := by
  intro h
  have wrong : ("other" : String) = "precept" := h.2.1.1.1
  contradiction

-- c.1356 §1 n.2 (1983): explicit imposed/declared stage and actual same-penalty Ordinary routes.
def oldPromoting1356ForBatch006 : OriginalPreceptRemissionCaseByCanon1356 :=
  { oldLocal1356ForBatch006 with base := { oldLocal1356ForBatch006.base with prospectiveRemitter := .physical ⟨"ordinary"⟩ } }

example : OriginalMayRemitPreceptPenaltyByCanon1356 oldPromoting1356ForBatch006 .promotingOrdinary :=
  canon1356p1i2_1983_promoting_ordinary_needs_imposed_or_declared_penalty _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,Or.inl (by decide)⟩ ⟨⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩⟩ (Or.inl (by decide))
    (Or.inl ⟨rfl,Or.inl rfl,rfl,rfl,rfl,rfl,rfl⟩)

example : OriginalMayRemitPreceptPenaltyByCanon1356
    { oldPromoting1356ForBatch006 with
      participation := { c1355ParticipationForBatch006 with ordinaryPromotedJudicialProceeding := fun _ _ _ _ _ => False } }
    .promotingOrdinary :=
  canon1356p1i2_1983_promoting_ordinary_needs_imposed_or_declared_penalty _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,Or.inl (by decide)⟩ ⟨⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩⟩ (Or.inl (by decide))
    (Or.inr ⟨rfl,Or.inl rfl,Or.inr ⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩)

example : ¬ OriginalPreceptCompetenceByCanon1356p1
    { oldPromoting1356ForBatch006 with base :=
      { c1356ScopeForBatch006 .incurredUndeclared .issuedByOtherAuthority with
        prospectiveRemitter := .physical ⟨"ordinary"⟩, mode := .lataeSententiae } }
    .promotingOrdinary := by
  intro h
  have noStage := h.2.1
  simp [ImposedOrDeclaredPreceptPenaltyByCanon1356, c1356ScopeForBatch006] at noStage

example : ¬ OriginalPreceptCompetenceByCanon1356p1
    { oldPromoting1356ForBatch006 with participation :=
      { c1355ParticipationForBatch006 with promotedProceeding := ⟨"other"⟩, decree := ⟨"other"⟩ } }
    .promotingOrdinary := by
  intro h
  rcases h.2.2 with promotion | decree
  · have wrong : ("other" : String) = "judicial" := promotion.2.2.2.1
    contradiction
  · have wrong : ("other" : String) = "decree" := decree.2.2.2.2.1
    contradiction

-- c.1356 §1 n.2 revised: actual Ordinary participation, no original express stage restriction.
def revisedPromoting1356ForBatch006 : PreceptPenaltyRemissionByCanon1356 :=
  { revised1356ParentForBatch006 .imposed .issuedByOtherAuthority with
    base := { c1356ScopeForBatch006 .imposed .issuedByOtherAuthority with prospectiveRemitter := .physical ⟨"ordinary"⟩ },
    consultation := original1356ConsultationForBatch006 }

example : MayRemitByCanon1356Role revisedPromoting1356ForBatch006 .ordinaryWhoPromotedCaseOrImposedPenalty :=
  canon1356p1i2_promoting_ordinary_may_remit_after_required_consultation _
    (Or.inl ⟨rfl,Or.inl rfl,rfl,rfl,rfl,rfl,rfl⟩) ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,Or.inl (by decide)⟩
    ⟨⟨rfl,rfl⟩,Or.inl ⟨.physical ⟨"author"⟩,Or.inl ⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩

example : MayRemitByCanon1356Role
    { revisedPromoting1356ForBatch006 with
      base := { c1356ScopeForBatch006 .incurredUndeclared .issuedByOtherAuthority with
        prospectiveRemitter := .physical ⟨"ordinary"⟩, mode := .lataeSententiae } }
    .ordinaryWhoPromotedCaseOrImposedPenalty :=
  canon1356p1i2_promoting_ordinary_may_remit_after_required_consultation _
    (Or.inl ⟨rfl,Or.inl rfl,rfl,rfl,rfl,rfl,rfl⟩) ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,Or.inr (Or.inr ⟨rfl,by decide⟩)⟩
    ⟨⟨rfl,rfl⟩,Or.inl ⟨.physical ⟨"author"⟩,Or.inl ⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩

example : ¬ MayRemitByCanon1356Role
    { revisedPromoting1356ForBatch006 with participation :=
      { c1355ParticipationForBatch006 with promotedProceeding := ⟨"other"⟩, actorAuthorizedByOrdinary := fun _ _ _ => False } }
    .ordinaryWhoPromotedCaseOrImposedPenalty := by
  intro h
  rcases h.1 with promotion | decree
  · have wrong : ("other" : String) = "judicial" := promotion.2.2.2.1
    contradiction
  · rcases decree.2.2.1 with self | unauthorized
    · have wrong : ("delegate" : String) = "ordinary" := by
        injection self with nameEq
        exact congrArg (fun x => x.key) nameEq
      contradiction
    · exact unauthorized

example : MayRemitByCanon1356Role revisedPromoting1356ForBatch006 .ordinaryWhoPromotedCaseOrImposedPenalty :=
  canon1356p1i2_promoting_ordinary_may_remit_after_required_consultation _
    (Or.inr ⟨rfl,Or.inl rfl,Or.inr ⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩)
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,Or.inl (by decide)⟩ ⟨⟨rfl,rfl⟩,Or.inl ⟨.physical ⟨"author"⟩,Or.inl ⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩

-- c.1356 §1 n.3 revised: actual same-place Ordinary and separable consultation.
def revisedLocal1356ForBatch006 : PreceptPenaltyRemissionByCanon1356 :=
  { revised1356ParentForBatch006 .imposed .issuedByOtherAuthority with consultation := original1356ConsultationForBatch006 }

example : MayRemitByCanon1356Role revisedLocal1356ForBatch006 .ordinaryOfPlaceWhereOffenderIsPresent :=
  canon1356p1i3_local_ordinary_may_remit_after_required_consultation _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,Or.inl (by decide)⟩ ⟨⟨rfl,rfl⟩,Or.inl ⟨.physical ⟨"author"⟩,Or.inl ⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩

example : RevisedPreceptCompetenceByCanon1356p1
    (revised1356ParentForBatch006 .imposed .issuedByOtherAuthority) .ordinaryOfPlaceWhereOffenderIsPresent :=
  ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩, ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,Or.inl (by decide)⟩⟩

example : ¬ RevisedPreceptCompetenceByCanon1356p1
    { revisedLocal1356ForBatch006 with localOrdinary := { local1356PresenceForBatch006 with territory := ⟨"elsewhere"⟩ } }
    .ordinaryOfPlaceWhereOffenderIsPresent := by
  intro h
  have wrong : ("elsewhere" : String) = "place" := h.1.1.2
  contradiction

example : ¬ MayRemitByCanon1356Role
    { revisedLocal1356ForBatch006 with base := { revisedLocal1356ForBatch006.base with prospectiveRemitter := .physical ⟨"other"⟩ } }
    .ordinaryOfPlaceWhereOffenderIsPresent := by
  intro h
  have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"other"⟩ = .physical ⟨"remitter"⟩ := h.1.2.1
  contradiction

-- c.1356 §2 original: first alternative consultation of actual author, same proposed remission.
example : OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2 oldLocal1356ForBatch006 :=
  canon1356p2_1983_actual_author_consulted_before_remission _
    ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩

example : ¬ OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2
    { oldLocal1356ForBatch006 with consultation :=
      { original1356ConsultationForBatch006 with proposedRemission := ⟨"other remission"⟩ } } := by
  intro h
  rcases h.2 with prior | impossible
  · have wrong : ("other remission" : String) = "remission" := prior.2.2.2.2
    contradiction
  · exact impossible.1

example : OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2
    { oldLocal1356ForBatch006 with consultation :=
      { original1356ConsultationForBatch006 with
        priorConsultationOf := (fun _ _ _ _ _ _ => False)
        extraordinaryCircumstancesFor := (fun _ _ _ _ => True)
        consultationImpossibleBecauseOfCircumstances := (fun _ _ _ _ => True) } } :=
  canon1356p2_1983_extraordinary_circumstances_cause_impossibility _ ⟨rfl,rfl⟩ ⟨True.intro,True.intro⟩

example : ¬ OriginalPreceptAuthorConsultationSatisfiedByCanon1356p2
    { oldLocal1356ForBatch006 with consultation :=
      { original1356ConsultationForBatch006 with
        priorConsultationOf := (fun _ _ _ _ _ _ => False)
        extraordinaryCircumstancesFor := (fun _ _ _ _ => True) } } := by
  intro h
  rcases h.2 with prior | impossible
  · exact prior
  · exact impossible.2

-- c.1356 §2 revised: exact eligible author or same-penalty imposer/declarant.
def revised1356ImposerForBatch006 : PreceptPenaltyRemissionByCanon1356 :=
  { revised1356ParentForBatch006 .imposed .issuedByOtherAuthority with
    actualPenaltyImposerOrDeclarant := fun a o p => a = .physical ⟨"imposer"⟩ ∧
      o.key = "offender" ∧ p.key = "penalty"
    consultation := { no1356ConsultationForBatch006 with
      priorConsultationOf := fun _ a o p pr r => a = .physical ⟨"imposer"⟩ ∧
        o.key = "offender" ∧ p.key = "penalty" ∧ pr.key = "precept" ∧ r.key = "remission" } }

example : ConsultationSatisfiedByCanon1356p2 revised1356ImposerForBatch006 :=
  canon1356p2_actual_eligible_person_consulted_before_remission _ (.physical ⟨"imposer"⟩)
    ⟨rfl,rfl⟩ (Or.inr ⟨rfl,rfl,rfl⟩) ⟨rfl,rfl,rfl,rfl,rfl⟩

example : ¬ ConsultationSatisfiedByCanon1356p2
    { revised1356ImposerForBatch006 with actualPenaltyImposerOrDeclarant := fun _ _ _ => False } := by
  intro h
  rcases h.2 with ⟨person, eligible, prior⟩ | exceptional
  · rcases eligible with author | imposer
    · have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"imposer"⟩ = .physical ⟨"author"⟩ := prior.1.symm.trans author.1
      contradiction
    · exact imposer
  · exact (exceptional (.physical ⟨"author"⟩) (Or.inl ⟨rfl,⟨rfl,rfl⟩⟩)).1

def revised1356ExceptionalForBatch006 : PreceptPenaltyRemissionByCanon1356 :=
  { revised1356ImposerForBatch006 with consultation :=
    { no1356ConsultationForBatch006 with
      extraordinaryCircumstancesFor := fun _ _ _ _ => True
      consultationImpossibleBecauseOfCircumstances := fun _ _ _ _ => True } }

example : ConsultationSatisfiedByCanon1356p2 revised1356ExceptionalForBatch006 :=
  canon1356p2_extraordinary_impossibility_satisfies_consultation_gate _ ⟨rfl,rfl⟩
    (fun _ _ => ⟨True.intro,True.intro⟩)

example : ¬ ConsultationSatisfiedByCanon1356p2
    { revised1356ExceptionalForBatch006 with consultation :=
      { revised1356ExceptionalForBatch006.consultation with
        consultationImpossibleBecauseOfCircumstances := fun _ a _ _ => a = .physical ⟨"author"⟩ } } := by
  intro h
  rcases h.2 with ⟨_, _, prior⟩ | exceptional
  · exact prior
  · have impossible := exceptional (.physical ⟨"imposer"⟩) (Or.inr ⟨rfl,rfl,rfl⟩)
    have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"imposer"⟩ = .physical ⟨"author"⟩ := impossible.2
    contradiction

-- c.1357 §1 (1983): independent ordinary-confessor route with same-penalty and forum facts.
def c1357BaseForBatch006 (kind : ConfessionalCensureByCanon1357)
    (stage : LawPenaltyAttachmentStageByCanon1355) : ConfessionalCensureCaseByCanon1357 :=
  ⟨⟨"penitent"⟩, ⟨"censure"⟩, ⟨"confession"⟩, .physical ⟨"confessor"⟩, ⟨"remission"⟩,
    fun p => if p.key = "censure" then kind else .other,
    fun _ => .lataeSententiae,
    fun o p => if o.key = "penitent" ∧ p.key = "censure" then stage else .notAttached,
    fun a o e => a = .physical ⟨"confessor"⟩ ∧ o.key = "penitent" ∧ e.key = "confession",
    fun a o e p r => a = .physical ⟨"confessor"⟩ ∧ o.key = "penitent" ∧ e.key = "confession" ∧
      p.key = "censure" ∧ r.key = "remission",
    .physical ⟨"superior"⟩, ⟨"necessary period"⟩,
    fun a o p => a = .physical ⟨"superior"⟩ ∧ o.key = "penitent" ∧ p.key = "censure",
    fun a p t => a = .physical ⟨"superior"⟩ ∧ p.key = "censure" ∧ t.key = "necessary period",
    fun o t => o.key = "penitent" ∧ t.key = "necessary period"⟩

def no1357ReferralForBatch006 : ConfessionalReferralReviewByCanon1357 :=
  ⟨⟨10⟩, fun _ _ _ _ _ => False, ⟨40⟩, fun _ _ => False,
    .physical ⟨"recipient"⟩, fun _ _ _ => False, fun _ _ _ => False, ⟨40⟩,
    fun _ _ _ _ _ => False, fun _ _ _ _ _ _ => False, fun _ _ _ _ => False,
    fun _ _ _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ _ => False⟩

def c1357CaseForBatch006 (kind : ConfessionalCensureByCanon1357)
    (stage : LawPenaltyAttachmentStageByCanon1355) : ConfessionalRemissionByCanon1357 :=
  ⟨c1357BaseForBatch006 kind stage, no1357ReferralForBatch006⟩

example : RemissionPermittedInConfessionByCanon1357p1 (c1357CaseForBatch006 .excommunication .incurredUndeclared) :=
  canon1357p1_undeclared_excommunication_with_faculty_and_hardship_permits_remission _
    (by decide) rfl (by decide) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩

example : RemissionPermittedInConfessionByCanon1357p1 (c1357CaseForBatch006 .interdict .incurredUndeclared) :=
  canon1357p1_undeclared_interdict_with_faculty_and_hardship_permits_remission _
    (by decide) rfl (by decide) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩

example : ¬ RemissionPermittedInConfessionByCanon1357p1 (c1357CaseForBatch006 .excommunication .declared) :=
  canon1357p1_declared_censure_cannot_use_undeclared_confessional_remission_route _ (by decide)

example : ¬ RemissionPermittedInConfessionByCanon1357p1 (c1357CaseForBatch006 .suspension .incurredUndeclared) :=
  canon1357p1_suspension_has_no_confessional_exception_route _ (by decide)

example : ¬ RemissionPermittedInConfessionByCanon1357p1
    { c1357CaseForBatch006 .interdict .incurredUndeclared with
      base := { c1357BaseForBatch006 .interdict .incurredUndeclared with proposedRemission := ⟨"other"⟩ } } := by
  intro h
  have wrong : ("other" : String) = "remission" := h.2.2.2.2.1.2.2.2.2
  contradiction

-- c.1357 §1 revised: actual automatic attachment and hardship for exact superior's necessary period.
example : RemissionPermittedInConfessionByCanon1357p1 (c1357CaseForBatch006 .interdict .incurredUndeclared) :=
  canon1357p1_undeclared_interdict_with_faculty_and_hardship_permits_remission _
    (by decide) rfl (by decide) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩

example : ¬ RemissionPermittedInConfessionByCanon1357p1 (c1357CaseForBatch006 .interdict .notAttached) := by
  intro h
  have stage := h.2.2.1
  simp [c1357CaseForBatch006, c1357BaseForBatch006] at stage

example : ¬ RemissionPermittedInConfessionByCanon1357p1
    { c1357CaseForBatch006 .interdict .incurredUndeclared with
      base := { c1357BaseForBatch006 .interdict .incurredUndeclared with
        remissionInInternalSacramentalForum := fun _ _ _ _ _ => False } } := by
  intro h
  exact h.2.2.2.2.1

example : ¬ RemissionPermittedInConfessionByCanon1357p1
    { c1357CaseForBatch006 .interdict .incurredUndeclared with
      base := { c1357BaseForBatch006 .interdict .incurredUndeclared with necessaryWaitingPeriod := ⟨"unrelated"⟩ } } := by
  intro h
  have wrong : ("unrelated" : String) = "necessary period" := h.2.2.2.2.2.2.1.2.2
  contradiction

-- c.1357 §2 historical: same actual grant, required burden and anonymous route with exact endpoint.
def actual1357ReferralForBatch006 : ConfessionalReferralReviewByCanon1357 :=
  { no1357ReferralForBatch006 with
    actualRemissionGrantedByCanon1357p1 := fun a o p r t => a = .physical ⟨"confessor"⟩ ∧
      o.key = "penitent" ∧ p.key = "censure" ∧ r.key = "remission" ∧ t.tick = 10
    reviewedOneMonthDeadline := fun start finish => start.tick = 10 ∧ finish.tick = 40
    priestWithRequisiteFaculty := fun a o p => a = .physical ⟨"recipient"⟩ ∧ o.key = "penitent" ∧ p.key = "censure"
    recourseThroughConfessorWithoutName := fun o p r a recipient t => o.key = "penitent" ∧ p.key = "censure" ∧
      r.key = "remission" ∧ a = .physical ⟨"confessor"⟩ ∧ recipient = .physical ⟨"recipient"⟩ ∧ t.tick = 40
    urgentRepairExtent := fun _ _ _ kind => kind = .scandal }

def actual1357CaseForBatch006 : ConfessionalRemissionByCanon1357 :=
  { c1357CaseForBatch006 .excommunication .incurredUndeclared with referral := actual1357ReferralForBatch006 }

example : ReferralDutyByCanon1357p2 actual1357CaseForBatch006 .underPainOfReincurrence :=
  (canon1357p2_1983_remission_creates_referral_duty actual1357CaseForBatch006 ⟨rfl,rfl,rfl,rfl,rfl⟩).2.2.1

example : ReferralDutyByCanon1357p2 actual1357CaseForBatch006 (.urgentRepair .scandal) :=
  canon1357p2_urgent_repair_extent_requires_imposition _ _ ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl

example : ¬ ReferralDutyByCanon1357p2 actual1357CaseForBatch006 (.urgentRepair .harm) := by
  intro duty
  cases duty with
  | urgentRepair remitted urgent => contradiction

example : TimelyRecourseByCanon1357p2 actual1357CaseForBatch006 :=
  canon1357p2_anonymous_recourse_via_confessor_is_permitted _
    ⟨rfl,rfl⟩ (by decide) (by decide) (Or.inr ⟨rfl,rfl,rfl⟩)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : ¬ TimelyRecourseByCanon1357p2
    { actual1357CaseForBatch006 with referral := { actual1357ReferralForBatch006 with recourseTime := ⟨41⟩ } } := by
  intro h
  have late : 41 ≤ 40 := h.2.2.1
  omega

example : ¬ ReferralBurdenByCanon1357p2 actual1357CaseForBatch006 := fun h => h.2.2.1

example : ¬ TimelyRecourseByCanon1357p2
    { actual1357CaseForBatch006 with referral := { actual1357ReferralForBatch006 with recipient := .physical ⟨"other"⟩ } } := by
  intro h
  rcases h.2.2.2.1 with superior | priest
  · exact superior
  · have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"other"⟩ = .physical ⟨"recipient"⟩ := priest.1
    contradiction

-- c.1357 §2 revised: distinguish duty, timely qualified action and compliance.
def fulfilled1357CaseForBatch006 : ConfessionalRemissionByCanon1357 :=
  { actual1357CaseForBatch006 with referral :=
    { actual1357ReferralForBatch006 with
      confessorImposedRecourseAndObedienceUnderReincurrence := fun _ _ _ _ => True
      penitentAbidesByRecipientInstructions := fun _ _ _ _ => True
      confessorImposedAppropriatePenance := fun _ _ _ _ => True
      confessorImposedRequiredExtentOfRepair := fun _ _ _ _ kind => kind = .scandal } }

example : ReferralDutyByCanon1357p2 actual1357CaseForBatch006 .withinMonth :=
  (canon1357p2_2021_remission_creates_referral_duty actual1357CaseForBatch006 ⟨rfl,rfl,rfl,rfl,rfl⟩).1

example : ReferralBurdenByCanon1357p2 fulfilled1357CaseForBatch006 :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,
    ⟨⟨rfl,rfl⟩,by decide,by decide,Or.inr ⟨rfl,rfl,rfl⟩,Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
    True.intro,True.intro,True.intro,fun _ urgent => urgent⟩

example : ¬ ReferralBurdenByCanon1357p2
    { fulfilled1357CaseForBatch006 with referral :=
      { fulfilled1357CaseForBatch006.referral with confessorImposedAppropriatePenance := fun _ _ _ _ => False } } :=
  fun h => h.2.2.2.2.1

example : ¬ TimelyRecourseByCanon1357p2
    { fulfilled1357CaseForBatch006 with referral :=
      { fulfilled1357CaseForBatch006.referral with recourseTime := ⟨9⟩ } } := by
  intro h
  have beforeGrant : 10 ≤ 9 := h.2.1
  omega

example : ¬ ReferralDutyByCanon1357p2 (c1357CaseForBatch006 .interdict .incurredUndeclared) .withinMonth := by
  intro duty
  cases duty with
  | withinMonth remitted => exact remitted

-- c.1357 §3 historical: actual c.976 remission of qualifying censure, then same person's recovery.
def c976BaseForBatch006 (stage : LawPenaltyAttachmentStageByCanon1355)
    (reserved : Prop) : Canon976RemittedCensureCaseByCanon1357p3 :=
  ⟨⟨"penitent"⟩,⟨"censure"⟩,.physical ⟨"confessor"⟩,⟨"remission"⟩,⟨"danger"⟩,⟨10⟩,
    fun p => p.key = "censure",
    fun a o p r d t => a = .physical ⟨"confessor"⟩ ∧ o.key = "penitent" ∧ p.key = "censure" ∧
      r.key = "remission" ∧ d.key = "danger" ∧ t.tick = 10,
    fun o p => if o.key = "penitent" ∧ p.key = "censure" then stage else .notAttached,
    fun p => p.key = "censure" ∧ reserved⟩

def c976RecoveredForBatch006 (stage : LawPenaltyAttachmentStageByCanon1355)
    (reserved : Prop) : OriginalCanon976RecoveryByCanon1357p3 :=
  ⟨c976BaseForBatch006 stage reserved, ⟨20⟩,
    fun o d t => o.key = "penitent" ∧ d.key = "danger" ∧ t.tick = 20⟩

example : OriginalReferralDutyByCanon1357p3 (c976RecoveredForBatch006 .imposed False) :=
  canon1357p3_1983_recovery_creates_same_referral_duty _ ⟨by decide, rfl,rfl,rfl⟩
    ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,Or.inl (by decide)⟩

example : OriginalReferralDutyByCanon1357p3 (c976RecoveredForBatch006 .incurredUndeclared True) :=
  canon1357p3_1983_recovery_creates_same_referral_duty _ ⟨by decide,rfl,rfl,rfl⟩
    ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,Or.inr (Or.inr ⟨by decide,⟨rfl,True.intro⟩⟩)⟩

example : ¬ OriginalReferralDutyByCanon1357p3 (c976RecoveredForBatch006 .incurredUndeclared False) := by
  intro h
  cases h with
  | afterRecovery _ remitted =>
    rcases remitted.2.2 with imposed | declared | reserved
    · contradiction
    · contradiction
    · exact reserved.2.2

example : ¬ OriginalReferralDutyByCanon1357p3
    { c976RecoveredForBatch006 .declared False with recoveryTime := ⟨9⟩ } := by
  intro h
  cases h with
  | afterRecovery recovered _ =>
    have wrong : 10 ≤ 9 := recovered.1
    omega

example : ¬ OriginalReferralDutyByCanon1357p3
    { c976RecoveredForBatch006 .declared False with base :=
      { c976BaseForBatch006 .declared False with dangerEpisode := ⟨"other"⟩ } } := by
  intro h
  cases h with
  | afterRecovery recovered _ =>
    have wrong : ("other" : String) = "danger" := recovered.2.2.1
    contradiction

example : OriginalReferralBurdenAfterRecoveryByCanon1357p3
    (c976RecoveredForBatch006 .imposed False)
    { fulfilled1357CaseForBatch006.referral with reviewedOneMonthDeadline := fun s e => s.tick = 20 ∧ e.tick = 40 } :=
  ⟨canon1357p3_1983_recovery_creates_same_referral_duty _ ⟨by decide,rfl,rfl,rfl⟩
      ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,Or.inl (by decide)⟩,
    ⟨⟨⟨rfl,rfl⟩,by decide,by decide,Or.inr ⟨rfl,rfl,rfl⟩,Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,True.intro⟩⟩

-- c.1357 §3 revised: cessation of same danger episode, without requiring recovery.
def c976DangerCeasedForBatch006 : RevisedCanon976DangerCessationByCanon1357p3 :=
  ⟨c976BaseForBatch006 .declared False, ⟨20⟩,
    fun o d t => o.key = "penitent" ∧ d.key = "danger" ∧ t.tick = 20⟩

example : RevisedReferralDutyByCanon1357p3 c976DangerCeasedForBatch006 :=
  canon1357p3_2021_danger_ceasing_creates_referral_duty _ ⟨by decide,rfl,rfl,rfl⟩
    ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,Or.inr (Or.inl (by decide))⟩

example : RevisedSameRecourseObligationByCanon1357p3 c976DangerCeasedForBatch006 .underPainOfReincurrence :=
  ⟨canon1357p3_2021_danger_ceasing_creates_referral_duty _ ⟨by decide,rfl,rfl,rfl⟩
    ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,Or.inr (Or.inl (by decide))⟩,
    .underPainOfReincurrence⟩

example : OriginalSameRecourseObligationByCanon1357p3 (c976RecoveredForBatch006 .imposed False) .underPainOfReincurrence :=
  ⟨canon1357p3_1983_recovery_creates_same_referral_duty _ ⟨by decide,rfl,rfl,rfl⟩
    ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,Or.inl (by decide)⟩,.underPainOfReincurrence⟩

example : ¬ RevisedReferralDutyByCanon1357p3
    { c976DangerCeasedForBatch006 with base :=
      { c976DangerCeasedForBatch006.base with actualRemissionUnderCanon976 := fun _ _ _ _ _ _ => False } } := by
  intro h
  cases h with
  | afterDanger _ actual => exact actual.2.1

example : ¬ RevisedReferralDutyByCanon1357p3
    { c976DangerCeasedForBatch006 with cessationTime := ⟨9⟩ } := by
  intro h
  cases h with
  | afterDanger ceased _ =>
    have wrong : 10 ≤ 9 := ceased.1
    omega

example : ¬ RevisedReferralBurdenAfterDangerByCanon1357p3 c976DangerCeasedForBatch006
    fulfilled1357CaseForBatch006.referral := by
  intro h
  have wrong : (20 : Nat) = 10 := h.2.1.1.1
  contradiction

example : RevisedReferralBurdenAfterDangerByCanon1357p3 c976DangerCeasedForBatch006
    { fulfilled1357CaseForBatch006.referral with reviewedOneMonthDeadline := fun s e => s.tick = 20 ∧ e.tick = 40 } :=
  ⟨canon1357p3_2021_danger_ceasing_creates_referral_duty _ ⟨by decide,rfl,rfl,rfl⟩
      ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,Or.inr (Or.inl (by decide))⟩,
    ⟨⟨⟨rfl,rfl⟩,by decide,by decide,Or.inr ⟨rfl,rfl,rfl⟩,Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,True.intro⟩⟩

-- c.1358 §1 original: same delict, actual censure, c.1347 §2 departure and non-denial duty.
def c1358ContumacyForBatch006 : CensureContumacyCaseByCanon1347 :=
  ⟨⟨"offender"⟩,⟨"delict"⟩,fun o d => o.key = "offender" ∧ d.key = "delict",
    fun _ _ => False, fun _ _ => False,
    fun o d => o.key = "offender" ∧ d.key = "delict"⟩

def c1358ScopeForBatch006 : CensureRemissionScopeByCanon1358 :=
  ⟨⟨"offender"⟩,⟨"delict"⟩,⟨"censure"⟩,.physical ⟨"remitter"⟩,⟨"remission"⟩,
    fun o d p => o.key = "offender" ∧ d.key = "delict" ∧ p.key = "censure",
    fun a o p r => a = .physical ⟨"remitter"⟩ ∧ o.key = "offender" ∧ p.key = "censure" ∧ r.key = "remission",
    c1358ContumacyForBatch006⟩

def c1358OriginalForBatch006 : OriginalCensureRemissionByCanon1358 :=
  ⟨c1358ScopeForBatch006,false,false,false⟩

example : OriginalNonDenialDutyByCanon1358p1 c1358OriginalForBatch006 :=
  canon1358p1_1983_departure_creates_non_denial_duty _
    ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,⟨⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩⟩ ⟨rfl,rfl,rfl,rfl⟩

example : ¬ OriginalCensureRemissionEligibleByCanon1358p1
    { c1358OriginalForBatch006 with base :=
      { c1358ScopeForBatch006 with contumacy := { c1358ContumacyForBatch006 with delict := ⟨"other"⟩ } } } :=
  canon1358p1_1983_mismatched_contumacy_cannot_establish_remission_condition _ (by decide)

example : ¬ OriginalCensureRemissionEligibleByCanon1358p1
    { c1358OriginalForBatch006 with base :=
      { c1358ScopeForBatch006 with contumacy := { c1358ContumacyForBatch006 with trulyRepentedOf := fun _ _ => False } } } :=
  fun eligible => eligible.2.2.2.1

example : ¬ OriginalNonDenialDutyByCanon1358p1
    { c1358OriginalForBatch006 with base := { c1358ScopeForBatch006 with prospectiveRemitter := .physical ⟨"other"⟩ } } := by
  intro h
  cases h with
  | afterDeparture _ qualified =>
    have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"other"⟩ = .physical ⟨"remitter"⟩ := qualified.1
    contradiction

-- c.1358 §1 revised: same-contumacy prerequisite, actual reparation and distinct non-denial duty.
def c1358ReparationForBatch006 : CensureRemissionReparationByCanon1358 :=
  ⟨.physical ⟨"ordinary"⟩,fun _ _ => False,
    fun a o d r => a = .physical ⟨"ordinary"⟩ ∧ o.key = "offender" ∧ d.key = "delict" ∧ r.key = "remission",
    fun a o d r => a = .physical ⟨"ordinary"⟩ ∧ o.key = "offender" ∧ d.key = "delict" ∧ r.key = "remission"⟩

def c1358RevisedForBatch006 : CensureRemissionCaseByCanon1358 :=
  ⟨c1358ScopeForBatch006,c1358ReparationForBatch006,fun _ _ _ _ => True,false⟩

example : CensureRemissionNotDeniedByCanon1358p1 c1358RevisedForBatch006 :=
  canon1358p1_remission_cannot_be_denied_after_contumacy_and_reparation _
    ⟨⟨⟨rfl,rfl,rfl⟩,rfl,rfl,⟨⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩⟩,
      Or.inr ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩ ⟨rfl,rfl,rfl,rfl⟩

example : ¬ NonDenialDutyCompliedWithByCanon1358p1 c1358RevisedForBatch006 :=
  canon1358p1_denial_after_contumacy_and_reparation_fails _
    (canon1358p1_remission_cannot_be_denied_after_contumacy_and_reparation _
      ⟨⟨⟨rfl,rfl,rfl⟩,rfl,rfl,⟨⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩⟩,
        Or.inr ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩ ⟨rfl,rfl,rfl,rfl⟩) True.intro

def c1358UnrepairedForBatch006 : CensureRemissionCaseByCanon1358 :=
  { c1358RevisedForBatch006 with reparation :=
    { c1358ReparationForBatch006 with harmRepairedInPrudentJudgment := fun _ _ _ _ => False } }

example : ¬ CensureRemissionMayBeGrantedByCanon1358p1 c1358UnrepairedForBatch006 :=
  canon1358p1_reparation_condition_still_applies_after_contumacy_ends _ id id

example : CensureRemissionMayBeGrantedByCanon1358p1
    { c1358UnrepairedForBatch006 with reparation :=
      { c1358UnrepairedForBatch006.reparation with reviewedNoHarmCaused := fun _ _ => True } } :=
  ⟨⟨⟨rfl,rfl,rfl⟩,rfl,rfl,⟨⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩⟩,Or.inl True.intro⟩

example : ¬ CensureRemissionMayBeGrantedByCanon1358p1
    { c1358RevisedForBatch006 with base := { c1358ScopeForBatch006 with proposedRemission := ⟨"unrelated"⟩ } } := by
  intro h
  rcases h.2 with none | repaired
  · exact none
  · have wrong : ("unrelated" : String) = "remission" := repaired.2.2.2.2
    contradiction

-- Distinct Guide §80 external-forum possible remission despite incomplete repair.
def c1358GuideForBatch006 : GuideReparationReviewByCanon1358 :=
  ⟨fun r => r.key = "remission",fun o d => o.key = "offender" ∧ d.key = "delict",
    fun _ _ _ => True,fun _ _ _ => True,fun _ _ _ => True⟩

example : PossibleEarlyRemissionUnderGuideByCanon1358 c1358UnrepairedForBatch006 c1358GuideForBatch006 ∧
    ¬ CensureRemissionMayBeGrantedByCanon1358p1 c1358UnrepairedForBatch006 :=
  ⟨⟨⟨⟨rfl,rfl,rfl⟩,rfl,rfl,⟨⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩⟩,
    ⟨rfl,rfl,rfl,rfl⟩,rfl,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,True.intro,True.intro,True.intro⟩,
    canon1358p1_reparation_condition_still_applies_after_contumacy_ends _ id id⟩

example : ¬ PossibleEarlyRemissionUnderGuideByCanon1358 c1358UnrepairedForBatch006
    { c1358GuideForBatch006 with ordinaryReasonablyTrustsRepairCommitment := fun _ _ _ => False } :=
  fun h => h.2.2.2.2.2.2.1

end ComprehensiveSemantic.Worker3
