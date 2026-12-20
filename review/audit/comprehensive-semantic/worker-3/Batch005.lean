import CanonLaw.Stage4.PenalLaw

namespace ComprehensiveSemantic.Worker3
open CanonLaw.Stage4.PenalLaw

-- c.1337 §2 (2021): matching local consent or qualifying destination house.
example : ResidencePrescriptionPermittedByCanon1337p2
    ⟨some (.specifiedTerritory 1), true, some (.specifiedTerritory 1), none, none,
      false, false, false, false⟩ :=
  canon1337p2_2021_local_consent_or_designated_house_screen _ rfl (Or.inl ⟨rfl, rfl⟩)

example : ResidencePrescriptionPermittedByCanon1337p2
    ⟨some (.specifiedPlace 1), false, none, some 4, some 4, true, true, false, true⟩ :=
  canon1337p2_2021_local_consent_or_designated_house_screen _ rfl
    (Or.inr ⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩)

example : ¬ ResidencePrescriptionPermittedByCanon1337p2
    ⟨none, true, none, some 4, some 4, true, true, true, true⟩ :=
  fun permitted => Bool.noConfusion permitted.1

example : ¬ ResidencePrescriptionPermittedByCanon1337p2
    ⟨some (.specifiedPlace 1), false, none, some 4, some 4, true, false, false, true⟩ := by
  intro permitted
  rcases permitted.2 with consent | house
  · exact Bool.noConfusion consent.1
  · rcases house.2.2.2.1 with repentant | correction
    · exact Bool.noConfusion repentant
    · exact Bool.noConfusion correction

-- c.1338 §1 (1983): actual constituting superior and exact referenced scope.
example : OriginalExpiatoryEffectExcludedByCanon1338p1
    ⟨.prohibitionOfExercise, ⟨⟨.faculty, 1, false⟩, 4, 4, 1, .faculty, .outsideAuthority⟩⟩ :=
  canon1338p1_1983_outside_constituting_superior_excludes_referenced_effect
    _ ⟨Or.inr rfl, by unfold OriginalDeprivationCatalogueEntryByCanon1336p1i2; decide⟩
    ⟨rfl, rfl, rfl⟩ rfl

example : ¬ OriginalExpiatoryEffectExcludedByCanon1338p1
    ⟨.prohibitionOfExercise, ⟨⟨.faculty, 1, false⟩, 4, 5, 1, .faculty, .outsideAuthority⟩⟩ := by
  intro excluded
  have impossible : (5 : Nat) = 4 := excluded.2.1.1
  contradiction

example : ¬ OriginalExpiatoryEffectSurvivesAuthorityScreenByCanon1338p1
    ⟨.deprivationOfOfficePowerRightOrHonor,
      ⟨⟨.office, 1, false⟩, 4, 4, 1, .office, .outsideAuthority⟩⟩ :=
  canon1338p1_1983_excluded_effect_cannot_survive_authority_screen _
    ⟨⟨Or.inl rfl, by unfold OriginalDeprivationCatalogueEntryByCanon1336p1i2; decide⟩,
      ⟨rfl, rfl, rfl⟩, rfl⟩

example : ¬ OriginalExpiatoryEffectExcludedByCanon1338p1
    ⟨.penalTransferToAnotherOffice, ⟨⟨.office, 1, false⟩, 4, 4, 1, .office, .outsideAuthority⟩⟩ := by
  intro excluded
  rcases excluded.1.1 with deprivation | prohibition <;> contradiction

-- c.1338 §1 (2021): enumerated expiatory penalties, exact reviewed authority.
example : RevisedExpiatoryEffectExcludedByCanon1338p1
    ⟨some .ecclesiasticalFine, ⟨⟨.right, 7, false⟩, 4, 4, 7, .right, .outsideAuthority⟩⟩ :=
  canon1338p1_2021_outside_constituting_superior_excludes_listed_penalty_effect _
    ⟨rfl, by unfold OriginalDeprivationCatalogueEntryByCanon1336p1i2; decide⟩
    ⟨rfl, rfl, rfl⟩ rfl

example : ¬ RevisedExpiatoryEffectExcludedByCanon1338p1
    ⟨none, ⟨⟨.right, 7, false⟩, 4, 4, 7, .right, .outsideAuthority⟩⟩ :=
  fun h => Bool.noConfusion h.1.1

example : ¬ RevisedExpiatoryEffectExcludedByCanon1338p1
    ⟨some .prohibitOrderAct, ⟨⟨.power, 7, false⟩, 4, 4, 8, .power, .outsideAuthority⟩⟩ := by
  intro h
  have mismatch : (8 : Nat) = 7 := h.2.1.2.1
  contradiction

example : ¬ RevisedExpiatoryEffectSurvivesAuthorityScreenByCanon1338p1
    ⟨some .prohibitOrderAct, ⟨⟨.power, 7, false⟩, 4, 4, 7, .power, .notReviewed⟩⟩ := by
  intro h
  have unknown := canon1338p1_2021_listed_penalty_effect_requires_superior_competence _ h
  contradiction

-- c.1338 §2 (1983): order exercise may be restricted entirely or by some acts.
example : OrderExerciseProhibitionRecognizedByCanon1338p2 .prohibitExerciseOfSomeOrderActs :=
  canon1338p2_1983_order_power_and_academic_degree_deprivation_forbidden.2.1

example : DeprivationExcludedByCanon1338p2 .depriveAcademicDegree :=
  canon1338p2_1983_order_power_and_academic_degree_deprivation_forbidden.2.2.2

example : ¬ OrderExerciseProhibitionRecognizedByCanon1338p2 .prohibitOtherRightOrOffice :=
  id

example : ¬ DeprivationExcludedByCanon1338p2 .prohibitExerciseOfOrderPower :=
  canon1338p2_recognized_order_prohibition_not_excluded_deprivation _
    canon1338p2_1983_order_power_and_academic_degree_deprivation_forbidden.1

-- c.1338 §2 (2021): distinct restriction form and excluded deprivation.
example : OrderExerciseProhibitionRecognizedByCanon1338p2 .prohibitExerciseOfOrderPower :=
  canon1338p2_order_exercise_whole_or_some_acts_recognized.1

example : OrderExerciseProhibitionRecognizedByCanon1338p2 .prohibitExerciseOfSomeOrderActs :=
  canon1338p2_order_exercise_whole_or_some_acts_recognized.2

example : DeprivationExcludedByCanon1338p2 .depriveOrderPower :=
  canon1338p2_order_power_and_academic_degree_deprivation_forbidden.1

example : ¬ OrderExerciseProhibitionRecognizedByCanon1338p2 .depriveOrderPower := id

example : ¬ DeprivationExcludedByCanon1338p2 .prohibitOtherRightOrOffice := id

-- c.1338 §3 (1983): the exact n3 prohibition imports c.1335.
example : OriginalProhibitionSuspendedByCanon1338p3
    ⟨.prohibitionOfExercise, ⟨1, 2⟩,
      ⟨⟨1, 2⟩, ⟨.celebrateSacrament, true, true, true, false, true, false, false, false, False⟩⟩⟩ :=
  canon1338p3_1983_original_c1336_n3_prohibition_observes_c1335_emergency _
    rfl rfl ⟨Or.inl rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

example : OriginalProhibitionSuspendedByCanon1338p3
    ⟨.prohibitionOfExercise, ⟨1, 2⟩,
      ⟨⟨1, 2⟩, ⟨.placeGovernanceAct, true, false, false, true, false, true, true, true, False⟩⟩⟩ :=
  canon1338p3_1983_original_c1336_n3_prohibition_observes_c1335_emergency _
    rfl rfl ⟨Or.inr (Or.inr rfl), rfl, Or.inr ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩⟩

example : ¬ OriginalProhibitionSuspendedByCanon1338p3
    ⟨.deprivationOfOfficePowerRightOrHonor, ⟨1, 2⟩,
      ⟨⟨1, 2⟩, ⟨.celebrateSacrament, true, true, true, false, true, false, false, false, False⟩⟩⟩ :=
  canon1338p3_1983_unlisted_penalty_no_suspension_under_this_referral _ (by decide)

example : ¬ OriginalProhibitionSuspendedByCanon1338p3
    ⟨.prohibitionOfExercise, ⟨1, 2⟩,
      ⟨⟨1, 3⟩, ⟨.celebrateSacrament, true, true, true, false, true, false, false, false, False⟩⟩⟩ :=
  canon1338p3_1983_mismatched_restriction_or_unestablished_exception_no_suspension _
    (Or.inl (by decide))

-- c.1338 §3 (2021): exact paragraph 3 and same-restriction §1335.2 review.
example : ProhibitionSuspendedByCanon1338p3
    ⟨.prohibitOrderAct, ⟨10, 3⟩,
      ⟨⟨10, 3⟩, ⟨.celebrateSacramental, true, true, true, false, false, false, false, false, False⟩⟩⟩ :=
  canon1338p3_emergency_rule_applies_to_listed_expiatory_prohibitions _
    rfl rfl ⟨Or.inr (Or.inl rfl), rfl, Or.inl ⟨rfl, rfl⟩⟩

example : ProhibitionSuspendedByCanon1338p3
    ⟨.prohibitGovernanceAct, ⟨10, 3⟩,
      ⟨⟨10, 3⟩, ⟨.placeGovernanceAct, true, false, false, true, false, true, true, false, True⟩⟩⟩ :=
  canon1338p3_emergency_rule_applies_to_listed_expiatory_prohibitions _
    rfl rfl ⟨Or.inr (Or.inr rfl), rfl, Or.inr ⟨rfl, rfl, rfl, rfl, Or.inr True.intro⟩⟩

example : ¬ ProhibitionSuspendedByCanon1338p3
    ⟨.prescribeResidence, ⟨10, 3⟩,
      ⟨⟨10, 3⟩, ⟨.celebrateSacramental, true, true, true, false, false, false, false, false, False⟩⟩⟩ :=
  canon1338p3_2021_unlisted_paragraph_no_suspension_under_this_referral _
    (by decide)

example : ¬ ProhibitionSuspendedByCanon1338p3
    ⟨.prohibitOrderAct, ⟨10, 3⟩,
      ⟨⟨10, 4⟩, ⟨.celebrateSacramental, true, true, true, false, false, false, false, false, False⟩⟩⟩ :=
  canon1338p3_2021_mismatched_restriction_or_unestablished_exception_no_suspension _
    (Or.inl (by decide))

example : ¬ ProhibitionSuspendedByCanon1338p3
    ⟨.prohibitOrderAct, ⟨10, 3⟩,
      ⟨⟨10, 3⟩, ⟨.unrelatedAct, true, true, true, false, false, false, false, false, False⟩⟩⟩ :=
  canon1338p3_2021_mismatched_restriction_or_unestablished_exception_no_suspension _
    (Or.inr (by simp [ProhibitionSuspendedByCanon1335p2, CensureExceptionActWithinSourceByCanon1335]))

-- c.1338 §4 (2021): two actual catalogue routes, independent automatic mode.
example : AutomaticExpiatoryCatalogueGateByCanon1338p4
    ⟨1, some .prohibitResidence, .otherOrUnreviewed, none, False⟩ :=
  Or.inl ⟨.prohibitResidence, rfl, rfl⟩

example : AutomaticExpiatoryCatalogueGateByCanon1338p4
    ⟨1, none, .precept, some 1, True⟩ :=
  Or.inr ⟨Or.inr rfl, rfl, True.intro⟩

example : ¬ AutomaticExpiatoryCatalogueGateByCanon1338p4
    ⟨1, some .prescribeResidence, .otherOrUnreviewed, none, False⟩ := by
  intro candidate
  rcases candidate with listed | additional
  · rcases listed with ⟨kind, eq, paragraph⟩
    injection eq with same
    subst kind
    contradiction
  · exact additional.2.2

example : ¬ AutomaticExpiatoryCatalogueGateByCanon1338p4
    ⟨1, none, .law, some 2, True⟩ := by
  intro candidate
  rcases candidate with listed | additional
  · rcases listed with ⟨_, eq, _⟩
    contradiction
  · have different : some (2 : Nat) = some 1 := additional.2.1
    contradiction

example : ¬ ExpressAutomaticExpiatoryModeScreenByCanon1338p4And1314
    ⟨1, some .prohibitResidence, .otherOrUnreviewed, none, False⟩ 1
    ⟨.lataeSententiae, False, False, True, False, False, False⟩ :=
  canon1338p4_catalogue_alone_does_not_supply_express_automatic_mode _ _ _
    (fun express => express.elim id id)

-- c.1338 §5 (2021): source-specific exclusion of nullity consequences.
example : NullityExcludedFromReferencedProhibitionByCanon1338p5 .prohibitGovernanceAct :=
  canon1338p5_c1336_prohibition_is_never_under_penalty_of_nullity _ rfl

example : NullityExcludedFromReferencedProhibitionByCanon1338p5 .prohibitResidence :=
  canon1338p5_c1336_prohibition_is_never_under_penalty_of_nullity _ rfl

example : ¬ NullityExcludedFromReferencedProhibitionByCanon1338p5 .prescribeResidence :=
  canon1338p5_nonprohibition_outside_this_exclusion _ (by decide)

example : ¬ NullityExcludedFromReferencedProhibitionByCanon1338p5 .depriveOfficeOrFunction :=
  canon1338p5_nonprohibition_outside_this_exclusion _ (by decide)

-- c.1339 §1 (1983): ordinary personally or through another, exact trigger.
example : WarningPermittedByCanon1339p1
    ⟨⟨1, 1, True, False⟩, 2, True, none, none, 0, False⟩ :=
  canon1339p1_1983_proximity_or_investigated_suspicion_allows_warning _
    ⟨True.intro, Or.inl rfl⟩ (Or.inl True.intro)

example : WarningPermittedByCanon1339p1
    ⟨⟨1, 9, True, True⟩, 2, False, some 3, some 3, 2, True⟩ :=
  canon1339p1_1983_proximity_or_investigated_suspicion_allows_warning _
    ⟨True.intro, Or.inr True.intro⟩ (Or.inr ⟨3, rfl, rfl, rfl, True.intro⟩)

example : ¬ WarningPermittedByCanon1339p1
    ⟨⟨1, 9, True, False⟩, 2, True, none, none, 2, False⟩ := by
  intro warning
  rcases warning.1.2 with personal | mandate
  · have invalid : (9 : Nat) = 1 := personal
    contradiction
  · exact mandate

example : ¬ WarningPermittedByCanon1339p1
    ⟨⟨1, 1, True, False⟩, 2, False, some 3, some 4, 2, True⟩ := by
  apply canon1339p1_no_proximity_or_investigated_suspicion_no_warning_route _ id
  intro suspicion
  rcases suspicion with ⟨investigation, completed, related, _, _⟩
  have mismatch : some (3 : Nat) = some 4 := completed.trans related.symm
  contradiction

-- c.1339 §1 (2021): same source wording, reviewed ordinary and subject.
example : WarningPermittedByCanon1339p1
    ⟨⟨1, 1, True, False⟩, 2, True, none, none, 8, False⟩ :=
  canon1339p1_ordinary_may_warn_on_either_source_ground _
    ⟨True.intro, Or.inl rfl⟩ (Or.inl True.intro)

example : WarningPermittedByCanon1339p1
    ⟨⟨1, 7, True, True⟩, 2, False, some 3, some 3, 2, True⟩ :=
  canon1339p1_ordinary_may_warn_on_either_source_ground _
    ⟨True.intro, Or.inr True.intro⟩ (Or.inr ⟨3, rfl, rfl, rfl, True.intro⟩)

example : ¬ WarningPermittedByCanon1339p1
    ⟨⟨1, 1, True, False⟩, 2, False, some 3, some 3, 8, True⟩ := by
  apply canon1339p1_no_proximity_or_investigated_suspicion_no_warning_route _ id
  intro suspicion
  rcases suspicion with ⟨_, _, _, different, _⟩
  have impossible : (8 : Nat) = 2 := different
  contradiction

example : ¬ WarningPermittedByCanon1339p1
    ⟨⟨1, 1, True, False⟩, 2, False, none, some 3, 2, True⟩ := by
  apply canon1339p1_no_proximity_or_investigated_suspicion_no_warning_route _ id
  intro suspicion
  rcases suspicion with ⟨_, missing, _, _, _⟩
  contradiction

-- c.1339 §2 (1983): conduct of the actual person and adaptations to both.
example : CorrectionPermittedByCanon1339p2
    ⟨True, 1, 1, 3, True, False, 1, 3, True, True⟩ :=
  canon1339p2_1983_scandal_or_grave_disturbance_allows_adapted_correction _
    True.intro ⟨rfl, Or.inl True.intro⟩ ⟨rfl, rfl, True.intro, True.intro⟩

example : CorrectionPermittedByCanon1339p2
    ⟨True, 1, 1, 3, False, True, 1, 3, True, True⟩ :=
  canon1339p2_1983_scandal_or_grave_disturbance_allows_adapted_correction _
    True.intro ⟨rfl, Or.inr True.intro⟩ ⟨rfl, rfl, True.intro, True.intro⟩

example : ¬ CorrectionPermittedByCanon1339p2
    ⟨True, 1, 2, 3, True, False, 1, 3, True, True⟩ := by
  apply canon1339p2_wrong_person_or_fact_no_source_correction_permission _
  left
  intro ground
  have different : (2 : Nat) = 1 := ground.1
  contradiction

example : ¬ CorrectionPermittedByCanon1339p2
    ⟨True, 1, 1, 3, True, False, 1, 3, True, False⟩ :=
  canon1339p2_wrong_person_or_fact_no_source_correction_permission _
    (Or.inr (fun adapted => adapted.2.2.2))

-- c.1339 §2 (2021): ordinary, exact source subject and dual adaptation.
example : CorrectionPermittedByCanon1339p2
    ⟨True, 1, 1, 3, False, True, 1, 3, True, True⟩ :=
  canon1339p2_scandal_or_grave_disturbance_allows_adapted_correction _
    True.intro ⟨rfl, Or.inr True.intro⟩ ⟨rfl, rfl, True.intro, True.intro⟩

example : ¬ CorrectionPermittedByCanon1339p2
    ⟨False, 1, 1, 3, True, False, 1, 3, True, True⟩ :=
  fun permitted => permitted.1

example : ¬ CorrectionPermittedByCanon1339p2
    ⟨True, 1, 1, 3, True, False, 1, 4, True, True⟩ := by
  apply canon1339p2_wrong_person_or_fact_no_source_correction_permission _
  right
  intro adapted
  have mismatch : 4 = (3 : Nat) := adapted.2.1
  contradiction

example : ¬ CorrectionPermittedByCanon1339p2
    ⟨True, 1, 1, 3, False, False, 1, 3, True, True⟩ := by
  apply canon1339p2_wrong_person_or_fact_no_source_correction_permission _
  left
  intro ground
  exact ground.2.elim id id

-- c.1339 §3 (1983): actual remedy triggers duty even if undocumented.
example : RemedyRecordRequiredByCanon1339p3
    ⟨7, .warning, True, 1, fun _ => False, fun _ _ => False, fun _ _ => False⟩ :=
  canon1339p3_1983_warning_or_correction_must_have_secret_record _
    True.intro (Or.inl rfl)

example : RemedyRecordDutyUnfulfilledByCanon1339p3
    ⟨7, .warning, True, 1, fun _ => False, fun _ _ => False, fun _ _ => False⟩ :=
  canon1339p3_undocumented_warning_or_correction_lacks_required_record _
    ⟨True.intro, Or.inl rfl⟩
    (fun ⟨_, existsDocument, _, _⟩ => existsDocument)

example : RemedyHasRequiredRecordByCanon1339p3
    ⟨7, .correction, True, 1, fun d => d = 3, fun d r => d = 3 ∧ r = 7,
      fun d curia => d = 3 ∧ curia = 1⟩ :=
  canon1339p3_same_document_and_relevant_secret_archive_fulfils_record_requirement _
    3 rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

example : ¬ RemedyHasRequiredRecordByCanon1339p3
    ⟨7, .warning, True, 1, fun _ => True, fun d r => d = 3 ∧ r = 7,
      fun d curia => d = 4 ∧ curia = 1⟩ := by
  rintro ⟨d, _, evidence, archive⟩
  have mismatch : (3 : Nat) = 4 := evidence.1.symm.trans archive.1
  contradiction

example : ¬ RemedyRecordRequiredByCanon1339p3
    ⟨7, .warning, False, 1, fun _ => False, fun _ _ => False, fun _ _ => False⟩ :=
  fun required => required.1

-- c.1339 §3 (2021): correction duty with missing archive retention.
example : RemedyRecordRequiredByCanon1339p3
    ⟨7, .correction, True, 1, fun d => d = 3, fun d r => d = 3 ∧ r = 7,
      fun d curia => d = 3 ∧ curia = 2⟩ :=
  canon1339p3_2021_warning_or_correction_must_have_secret_record _
    True.intro (Or.inr rfl)

example : RemedyRecordDutyUnfulfilledByCanon1339p3
    ⟨7, .correction, True, 1, fun d => d = 3, fun d r => d = 3 ∧ r = 7,
      fun d curia => d = 3 ∧ curia = 2⟩ := by
  apply canon1339p3_undocumented_warning_or_correction_lacks_required_record _
    ⟨True.intro, Or.inr rfl⟩
  rintro ⟨_, _, _, archive⟩
  have wrongCuria : (1 : Nat) = 2 := archive.2
  contradiction

example : RemedyHasRequiredRecordByCanon1339p3
    ⟨7, .correction, True, 1, fun d => d = 3, fun d r => d = 3 ∧ r = 7,
      fun d curia => d = 3 ∧ curia = 1⟩ :=
  canon1339p3_same_document_and_relevant_secret_archive_fulfils_record_requirement _
    3 rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

example : ¬ RemedyRecordRequiredByCanon1339p3
    ⟨7, .other, True, 1, fun _ => False, fun _ _ => False, fun _ _ => False⟩ := by
  intro duty
  rcases duty.2 with warning | correction <;> contradiction

-- c.1339 §4 (2021): one unsuccessful remedy or futility mandates precept.
example : PenalPreceptDutyUnfulfilledByCanon1339p4
    ⟨1, True, 2, fun _ => .warning, fun r p => r = 3 ∧ p = 2, fun r => r = 3,
      False, fun _ _ _ => False, fun _ => False⟩ :=
  canon1339p4_unfulfilled_duty_without_precise_issued_precept _
    (canon1339p4_ordinary_must_issue_precise_penal_precept_on_either_ground _
      True.intro (Or.inl ⟨3, Or.inl rfl, ⟨rfl, rfl⟩, rfl⟩))
    (fun ⟨_, issued, _⟩ => issued)

example : PenalPreceptRequiredByCanon1339p4
    ⟨1, True, 2, fun _ => .other, fun _ _ => False, fun _ => False,
      True, fun _ _ _ => False, fun _ => False⟩ :=
  canon1339p4_ordinary_must_issue_precise_penal_precept_on_either_ground _
    True.intro (Or.inr True.intro)

example : ¬ PenalPreceptRequiredByCanon1339p4
    ⟨1, True, 2, fun _ => .correction, fun r p => r = 3 ∧ p = 4, fun r => r = 3,
      False, fun _ _ _ => False, fun _ => False⟩ := by
  apply canon1339p4_no_failed_remedy_and_no_futility_review_no_duty_under_this_clause _ _ id
  rintro ⟨_, _, actual, _⟩
  have different : (2 : Nat) = 4 := actual.2
  contradiction

example : PenalPreceptResponseSatisfiesByCanon1339p4
    ⟨1, True, 2, fun _ => .other, fun _ _ => False, fun _ => False,
      True, fun precept ordinary person => precept = 7 ∧ ordinary = 1 ∧ person = 2,
      fun precept => precept = 7⟩ :=
  canon1339p4_response_requires_actual_precise_precept_to_this_subject _
    7 ⟨rfl, rfl, rfl⟩ rfl

example : PenalPreceptDutyUnfulfilledByCanon1339p4
    ⟨1, True, 2, fun _ => .other, fun _ _ => False, fun _ => False,
      True, fun precept ordinary person => precept = 7 ∧ ordinary = 1 ∧ person = 2,
      fun _ => False⟩ :=
  canon1339p4_unfulfilled_duty_without_precise_issued_precept _
    ⟨True.intro, Or.inr True.intro⟩ (fun ⟨_, _, precise⟩ => precise)

-- c.1339 §5 (2021): gravity duty, risk emphasis, actual same-measure response.
example : VigilanceRequiredByCanon1339p5
    ⟨1, True, 2, True, False, False, fun _ _ _ => False, fun _ _ => False,
      fun _ _ => False⟩ :=
  canon1339p5_gravity_requires_vigilance_even_without_relapse_ground _ True.intro True.intro

example : VigilanceRequiredByCanon1339p5
    ⟨1, True, 2, True, True, True, fun _ _ _ => False, fun _ _ => False,
      fun _ _ => False⟩ :=
  canon1339p5_vigilance_required_even_after_penalty _ True.intro True.intro True.intro

example : VigilanceDutyUnfulfilledByCanon1339p5
    ⟨1, True, 2, True, False, True, fun _ _ _ => False, fun _ _ => False,
      fun _ _ => False⟩ :=
  canon1339p5_gravity_based_duty_persists_without_actual_vigilance_response _
    ⟨True.intro, True.intro⟩ (fun ⟨_, _, issued, _, _⟩ => issued)

example : VigilanceResponseSatisfiesByCanon1339p5
    ⟨1, True, 2, True, False, False, fun d o p => d = 5 ∧ o = 1 ∧ p = 2,
      fun d m => d = 5 ∧ m = 7, fun p m => p = 2 ∧ m = 7⟩ :=
  canon1339p5_same_person_and_decree_determined_measure_response _ 5 7
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

example : ¬ VigilanceResponseSatisfiesByCanon1339p5
    ⟨1, True, 2, True, False, False, fun d o p => d = 5 ∧ o = 1 ∧ p = 2,
      fun d m => d = 5 ∧ m = 7, fun p m => p = 2 ∧ m = 8⟩ := by
  rintro ⟨_, _, _, determined, subjected⟩
  have mismatch : (7 : Nat) = 8 := determined.2.symm.trans subjected.2
  contradiction

-- c.1340 §1 (1983): one or several descriptive categories, specific exterior work.
example : IsExternalPenanceWorkByCanon1340 ⟨True, True, True, False, True⟩ :=
  canon1340p1_external_penance_is_work_of_religion_piety_or_charity _
    True.intro True.intro (Or.inl True.intro)

example : IsExternalPenanceWorkByCanon1340 ⟨True, True, False, True, False⟩ :=
  canon1340p1_external_penance_is_work_of_religion_piety_or_charity _
    True.intro True.intro (Or.inr (Or.inl True.intro))

example : ¬ IsExternalPenanceWorkByCanon1340 ⟨True, True, False, False, False⟩ :=
  fun work => work.2.2.elim id (fun other => other.elim id id)

example : ¬ IsExternalPenanceWorkByCanon1340 ⟨True, False, True, False, False⟩ :=
  fun work => work.2.1

example : ¬ IsExternalPenanceWorkByCanon1340 ⟨False, True, True, False, False⟩ :=
  canon1340p1_outside_external_forum_no_this_definition _ id

-- c.1340 §1 (2021): charity alone or together with piety meets category.
example : IsExternalPenanceWorkByCanon1340 ⟨True, True, False, False, True⟩ :=
  canon1340p1_external_penance_is_work_of_religion_piety_or_charity _
    True.intro True.intro (Or.inr (Or.inr True.intro))

example : IsExternalPenanceWorkByCanon1340 ⟨True, True, False, True, True⟩ :=
  canon1340p1_external_penance_is_work_of_religion_piety_or_charity _
    True.intro True.intro (Or.inr (Or.inl True.intro))

example : ¬ IsExternalPenanceWorkByCanon1340 ⟨True, False, False, True, True⟩ :=
  fun qualifies => qualifies.2.1

example : ¬ IsExternalPenanceWorkByCanon1340 ⟨False, True, False, False, True⟩ :=
  canon1340p1_outside_external_forum_no_this_definition _ id

-- c.1340 §2 (1983): absolute bar for the same occult transgression.
example : PublicPenanceExcludedByCanon1340p2 ⟨1, 1, .occult, .publicPenance⟩ :=
  canon1340p2_occult_transgression_never_gets_public_penance _ rfl rfl rfl

example : ¬ PublicPenanceExcludedByCanon1340p2 ⟨1, 2, .occult, .publicPenance⟩ := by
  intro excluded
  have mismatch : (2 : Nat) = 1 := excluded.1
  contradiction

example : ¬ PublicPenanceExcludedByCanon1340p2 ⟨1, 1, .occult, .nonpublicPenance⟩ :=
  canon1340p2_nonpublic_penance_outside_this_exclusion _ rfl

example : ¬ PublicPenanceExcludedByCanon1340p2 ⟨1, 1, .notReviewed, .publicPenance⟩ :=
  fun excluded => TransgressionOccultStatusByCanon1340p2.noConfusion excluded.2.1

-- c.1340 §2 (2021): same-transgression public penance bar, no converse.
example : PublicPenanceExcludedByCanon1340p2 ⟨7, 7, .occult, .publicPenance⟩ :=
  canon1340p2_occult_transgression_never_gets_public_penance _ rfl rfl rfl

example : ¬ PublicPenanceExcludedByCanon1340p2 ⟨7, 7, .nonoccult, .publicPenance⟩ :=
  fun excluded => TransgressionOccultStatusByCanon1340p2.noConfusion excluded.2.1

example : ¬ PublicPenanceExcludedByCanon1340p2 ⟨7, 7, .occult, .notReviewed⟩ :=
  fun excluded => PenancePublicStatusByCanon1340p2.noConfusion excluded.2.2

example : ¬ PublicPenanceExcludedByCanon1340p2 ⟨7, 7, .occult, .nonpublicPenance⟩ :=
  canon1340p2_nonpublic_penance_outside_this_exclusion _ rfl

-- c.1340 §3 (1983): authority and prudent screen independent actual addition.
example : PenanceAdditionPrudentChoiceScreenByCanon1340p3
    ⟨True, .warning, True, True, ⟨True, True, True, False, False⟩, False⟩ :=
  canon1340p3_1983_ordinary_may_add_penance_to_warning_or_correction _
    ⟨True.intro, True.intro, Or.inl rfl⟩ True.intro
    ⟨True.intro, True.intro, Or.inl True.intro⟩

example : PenanceAdditionPowerByCanon1340p3
    ⟨True, .correction, True, False, ⟨True, True, True, False, False⟩, False⟩ :=
  canon1340p3_ordinary_has_discretionary_power_for_listed_penal_remedy _
    True.intro True.intro (Or.inr rfl)

example : ¬ PenanceAdditionPrudentChoiceScreenByCanon1340p3
    ⟨True, .correction, True, False, ⟨True, True, True, False, False⟩, False⟩ :=
  canon1340p3_no_reviewed_prudent_choice_no_this_addition_screen _ id

example : ¬ PenanceAdditionPowerByCanon1340p3
    ⟨True, .other, True, True, ⟨True, True, True, False, False⟩, False⟩ := by
  intro power
  rcases power.2.2 with warning | correction <;> contradiction

-- c.1340 §3 (2021): optional prudent choice, no actual imposition.
example : PenanceAdditionPrudentChoiceScreenByCanon1340p3
    ⟨True, .correction, True, True, ⟨True, True, False, False, True⟩, False⟩ :=
  canon1340p3_2021_ordinary_may_add_penance_to_warning_or_correction _
    ⟨True.intro, True.intro, Or.inr rfl⟩ True.intro
    ⟨True.intro, True.intro, Or.inr (Or.inr True.intro)⟩

example : ¬ PenanceAdditionPrudentChoiceScreenByCanon1340p3
    ⟨True, .warning, True, True, ⟨True, True, False, False, False⟩, False⟩ :=
  fun screen => screen.2.2.2.2.elim id (fun other => other.elim id id)

example : PenanceAdditionPowerByCanon1340p3
    ⟨True, .warning, True, False, ⟨True, True, False, False, True⟩, False⟩ :=
  canon1340p3_ordinary_has_discretionary_power_for_listed_penal_remedy _
    True.intro True.intro (Or.inl rfl)

example : ¬ PenanceAdditionPrudentChoiceScreenByCanon1340p3
    ⟨True, .warning, True, False, ⟨True, True, False, False, True⟩, False⟩ :=
  canon1340p3_no_reviewed_prudent_choice_no_this_addition_screen _ id

-- c.1341 (1983): each route lacks at least one required end, not all ends.
example : OriginalProcedurePromotionDirectedByCanon1341
    ⟨True, True, ⟨.sufficient, .sufficient, .insufficient, False⟩,
      ⟨.notReviewed, .notReviewed, .notReviewed, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.notReviewed, .notReviewed, .notReviewed, True⟩, False, none, none⟩ :=
  canon1341_1983_reviewed_insufficiency_triggers_promotion_direction _
    ⟨True.intro, True.intro, Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl,
      Or.inr (Or.inr (Or.inr True.intro))⟩

example : ¬ PastoralRouteInsufficientByCanon1341
    ⟨.notReviewed, .notReviewed, .notReviewed, False⟩ := by
  simp [PastoralRouteInsufficientByCanon1341]

example : ¬ OriginalProcedurePromotionConditionByCanon1341
    ⟨True, False, ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.notReviewed, .notReviewed, .notReviewed, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩, True, some .judicial,
      some .imposePenalty⟩ :=
  canon1341_1983_no_finding_blocks_this_procedure_route _ id

example : OriginalPromotionOutsideOnlyWhenConditionByCanon1341
    ⟨True, False, ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.notReviewed, .notReviewed, .notReviewed, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩, True, some .extrajudicial,
      some .declarePenalty⟩ :=
  canon1341_1983_response_without_finding_violates_only_when_condition _
    ⟨True.intro, rfl, rfl⟩ id

-- c.1341 (2021): explicit duty once the warning and other routes are insufficient.
example : RevisedProcedurePromotionDutyByCanon1341
    ⟨True, True, ⟨.sufficient, .sufficient, .insufficient, False⟩,
      ⟨.sufficient, .insufficient, .sufficient, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.notReviewed, .notReviewed, .notReviewed, True⟩, False, none, none⟩ :=
  canon1341_2021_reviewed_insufficiency_creates_promotion_duty _
    ⟨⟨True.intro, True.intro, Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl,
      Or.inr (Or.inr (Or.inr True.intro))⟩, Or.inr (Or.inl rfl)⟩

example : ¬ RevisedProcedurePromotionDutyByCanon1341
    ⟨True, True, ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.sufficient, .sufficient, .sufficient, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩, False, none, none⟩ :=
  canon1341_2021_warning_without_reviewed_insufficiency_blocks_this_duty _
    (by simp [PastoralRouteInsufficientByCanon1341])

example : RevisedProcedurePromotionDutyUnfulfilledByCanon1341
    ⟨True, True, ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩, False, none, none⟩ :=
  canon1341_2021_promotion_duty_without_actual_response_is_unfulfilled _
    ⟨⟨True.intro, True.intro, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩, Or.inl rfl⟩
    (fun response => response.1)

example : ProcedurePromotionResponseByCanon1341
    ⟨True, True, ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩,
      ⟨.insufficient, .sufficient, .sufficient, False⟩, True, some .extrajudicial,
      some .declarePenalty⟩ :=
  ⟨True.intro, rfl, rfl⟩

-- c.1342 §1 (1983): local route distinct from full adjudicative screen.
example : OriginalDecreeSourceRouteByCanon1342p1
    ⟨true, ⟨true, false, false, false, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3, none⟩⟩ .imposePenalty :=
  (canon1342p1_1983_just_cause_opens_imposition_or_declaration_source_route _ rfl rfl).1

example : OriginalDecreeSourceRouteByCanon1342p1
    ⟨true, ⟨true, false, false, false, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3, none⟩⟩ .declarePenalty :=
  (canon1342p1_1983_just_cause_opens_imposition_or_declaration_source_route _ rfl rfl).2

example : ¬ OriginalDecreePenaltyProcedureScreenByCanon1342
    ⟨true, ⟨true, false, false, false, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3, none⟩⟩ .declarePenalty :=
  fun screen => by
    rcases screen.2.2.2.1 with ⟨review, selected, _⟩
    contradiction

example : ¬ OriginalDecreeSourceRouteByCanon1342p1
    ⟨true, ⟨false, true, true, true, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3, none⟩⟩ .declarePenalty :=
  (canon1342p1_1983_no_just_cause_no_penalty_decree_source_route _ rfl).2

example : OriginalDecreeSourceRouteByCanon1342p1
    ⟨true, ⟨false, false, false, false, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3, none⟩⟩ .applyPenance :=
  (canon1342p1_1983_remedy_or_penance_decree_has_no_just_cause_gate _ rfl).2

example : OriginalDecreeSourceRouteByCanon1342p1
    ⟨true, ⟨false, false, false, false, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3, none⟩⟩ .applyPenalRemedy :=
  (canon1342p1_1983_remedy_or_penance_decree_has_no_just_cause_gate _ rfl).1

-- c.1342 §1 (2021): explicit c.1720/c.1608 review matched to actual case and actor.
def reviewedDecreeForBatch005 (caseId : CanonLaw.Ontology.EventId) (neglect : Prop)
    (secondAssessor : Nat) (actionUnextinguished : Prop) :
    DecreeProcedureReviewByCanon1342p1 :=
  ⟨caseId, 2, 3, neglect, 4, secondAssessor, True, True, actionUnextinguished,
    True, True, True, True⟩

example : RevisedDecreeSourceRouteByCanon1342p1
    ⟨true, ⟨true, true, true, true, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3,
      some (reviewedDecreeForBatch005 ⟨"case"⟩ False 5 True)⟩⟩ .imposePenalty := by
  simp [RevisedDecreeSourceRouteByCanon1342p1, DecreeProcedureObservedByCanon1342p1,
    DecreeNoticeDefenseOrNonappearanceByCanon1342p1, reviewedDecreeForBatch005]

example : RevisedDecreeSourceRouteByCanon1342p1
    ⟨true, ⟨true, false, false, true, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3,
      some (reviewedDecreeForBatch005 ⟨"case"⟩ True 5 True)⟩⟩ .declarePenalty := by
  simp [RevisedDecreeSourceRouteByCanon1342p1, DecreeProcedureObservedByCanon1342p1,
    DecreeNoticeDefenseOrNonappearanceByCanon1342p1, reviewedDecreeForBatch005]

example : ¬ RevisedDecreeSourceRouteByCanon1342p1
    ⟨true, ⟨true, true, true, true, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3, none⟩⟩ .declarePenalty :=
  (canon1342p1_2021_missing_procedure_review_blocks_penalty_decree_route _
    (fun ⟨review, selected, _⟩ => by contradiction)).2

example : ¬ RevisedDecreeSourceRouteByCanon1342p1
    ⟨true, ⟨true, true, true, true, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3,
      some (reviewedDecreeForBatch005 ⟨"case"⟩ False 4 True)⟩⟩ .imposePenalty := by
  simp [RevisedDecreeSourceRouteByCanon1342p1, DecreeProcedureObservedByCanon1342p1,
    DecreeNoticeDefenseOrNonappearanceByCanon1342p1, reviewedDecreeForBatch005]

example : ¬ RevisedDecreeSourceRouteByCanon1342p1
    ⟨true, ⟨true, true, true, true, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3,
      some (reviewedDecreeForBatch005 ⟨"case"⟩ False 5 False)⟩⟩ .declarePenalty := by
  simp [RevisedDecreeSourceRouteByCanon1342p1, DecreeProcedureObservedByCanon1342p1,
    DecreeNoticeDefenseOrNonappearanceByCanon1342p1, reviewedDecreeForBatch005]

example : ¬ RevisedDecreeSourceRouteByCanon1342p1
    ⟨true, ⟨true, true, true, true, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3,
      some (reviewedDecreeForBatch005 ⟨"other"⟩ False 5 True)⟩⟩ .declarePenalty := by
  simp [RevisedDecreeSourceRouteByCanon1342p1, DecreeProcedureObservedByCanon1342p1,
    DecreeNoticeDefenseOrNonappearanceByCanon1342p1, reviewedDecreeForBatch005]

example : RevisedDecreeSourceRouteByCanon1342p1
    ⟨true, ⟨false, false, false, false, 1, ⟨1, .nonperpetual, .law, some 1, .doesNotForbid⟩, ⟨"case"⟩, 2, 3, none⟩⟩ .applyPenance :=
  (canon1342p1_2021_remedy_and_penance_routes_have_no_penalty_just_cause_gate _ rfl).2

-- c.1342 §2 (1983): perpetual or own constituting instrument forbids both acts.
example : DecreePenaltyActExcludedByCanon1342p2 1
    ⟨1, .perpetual, .otherOrUnreviewed, none, .notReviewed⟩ .declarePenalty :=
  (canon1342p2_1983_perpetual_or_forbidden_penalty_cannot_use_decree _ _
    ⟨rfl, Or.inl rfl⟩).2

example : DecreePenaltyActExcludedByCanon1342p2 1
    ⟨1, .nonperpetual, .precept, some 1, .forbids⟩ .imposePenalty :=
  (canon1342p2_1983_perpetual_or_forbidden_penalty_cannot_use_decree _ _
    ⟨rfl, Or.inr ⟨⟨Or.inr rfl, rfl⟩, rfl⟩⟩).1

example : ¬ DecreePenaltyHasExclusionByCanon1342p2 1
    ⟨1, .nonperpetual, .law, some 2, .forbids⟩ := by
  intro excluded
  rcases excluded.2 with perpetual | forbidden
  · contradiction
  · have unrelated : some (2 : Nat) = some 1 := forbidden.1.2
    contradiction

example : ¬ DecreePenaltySurvivesExclusionReviewByCanon1342p2 1
    ⟨1, .notReviewed, .law, some 1, .doesNotForbid⟩ :=
  fun survives => DecreePenaltyDurationStatusByCanon1342p2.noConfusion survives.2.1

example : ¬ DecreePenaltyActExcludedByCanon1342p2 1
    ⟨1, .perpetual, .otherOrUnreviewed, none, .notReviewed⟩ .applyPenance := by
  intro excluded
  rcases excluded.1 with impose | declare <;> contradiction

-- c.1342 §2 (2021): same source, express two routes.
example : DecreePenaltyActExcludedByCanon1342p2 2
    ⟨2, .perpetual, .law, some 2, .doesNotForbid⟩ .imposePenalty :=
  (canon1342p2_2021_perpetual_or_forbidden_penalty_cannot_use_decree _ _
    ⟨rfl, Or.inl rfl⟩).1

example : DecreePenaltyActExcludedByCanon1342p2 2
    ⟨2, .nonperpetual, .law, some 2, .forbids⟩ .declarePenalty :=
  (canon1342p2_2021_perpetual_or_forbidden_penalty_cannot_use_decree _ _
    ⟨rfl, Or.inr ⟨⟨Or.inl rfl, rfl⟩, rfl⟩⟩).2

example : ¬ DecreePenaltySurvivesExclusionReviewByCanon1342p2 2
    ⟨2, .nonperpetual, .law, some 2, .forbids⟩ :=
  canon1342p2_established_exclusion_no_survival _ _
    ⟨rfl, Or.inr ⟨⟨Or.inl rfl, rfl⟩, rfl⟩⟩

example : DecreePenaltySurvivesExclusionReviewByCanon1342p2 2
    ⟨2, .nonperpetual, .precept, some 2, .doesNotForbid⟩ :=
  ⟨rfl, rfl, ⟨Or.inr rfl, rfl⟩, rfl⟩

example : ¬ DecreePenaltySurvivesExclusionReviewByCanon1342p2 2
    ⟨2, .nonperpetual, .precept, some 2, .notReviewed⟩ :=
  fun survives => ConstitutingDecreeBarStatusByCanon1342p2.noConfusion survives.2.2.2

-- c.1342 §3 (1983): match the same rule and actual decree, both exceptions.
example : JudgeRuleTransferredToSuperiorByCanon1342p3
    ⟨1, .law, True, .imposePenalty, True, True, .imposePenalty, ⟨"decision"⟩,
      1, ⟨"decision"⟩, .notOtherwiseEstablished, .notProcedureOnly, False⟩ :=
  canon1342p3_1983_nonprocedural_judge_rule_transfers_to_decree_superior _
    (Or.inl rfl) True.intro (Or.inl rfl) True.intro True.intro rfl rfl rfl rfl rfl

example : ¬ JudgeRuleTransferredToSuperiorByCanon1342p3
    ⟨1, .law, True, .imposePenalty, True, True, .imposePenalty, ⟨"decision"⟩,
      1, ⟨"decision"⟩, .notOtherwiseEstablished, .procedureOnly, False⟩ :=
  canon1342p3_procedure_only_rule_does_not_transfer _ rfl

example : ¬ JudgeRuleTransferredToSuperiorByCanon1342p3
    ⟨1, .precept, True, .declarePenalty, True, True, .declarePenalty, ⟨"decision"⟩,
      1, ⟨"decision"⟩, .otherwiseEstablished, .notProcedureOnly, False⟩ :=
  canon1342p3_contrary_established_rule_does_not_transfer _ rfl

example : ¬ JudgeRuleTransferredToSuperiorByCanon1342p3
    ⟨1, .law, True, .imposePenalty, True, True, .imposePenalty, ⟨"decision"⟩,
      2, ⟨"decision"⟩, .notOtherwiseEstablished, .notProcedureOnly, False⟩ := by
  intro transferred
  have mismatch : (2 : Nat) = 1 := transferred.2.2.2.2.2.2.1
  contradiction

-- c.1342 §3 (2021): law/precept (not every decree) and matched rule scope.
example : JudgeRuleTransferredToSuperiorByCanon1342p3
    ⟨1, .precept, True, .declarePenalty, True, True, .declarePenalty, ⟨"decision"⟩,
      1, ⟨"decision"⟩, .notOtherwiseEstablished, .notProcedureOnly, False⟩ :=
  canon1342p3_2021_nonprocedural_judge_rule_transfers_to_decree_superior _
    (Or.inr rfl) True.intro (Or.inr rfl) True.intro True.intro rfl rfl rfl rfl rfl

example : ¬ JudgeRuleTransferredToSuperiorByCanon1342p3
    ⟨1, .otherOrUnreviewed, True, .declarePenalty, True, True, .declarePenalty, ⟨"decision"⟩,
      1, ⟨"decision"⟩, .notOtherwiseEstablished, .notProcedureOnly, False⟩ := by
  intro transferred
  rcases transferred.1 with law | precept <;> contradiction

example : ¬ JudgeRuleTransferredToSuperiorByCanon1342p3
    ⟨1, .law, True, .imposePenalty, True, True, .declarePenalty, ⟨"decision"⟩,
      1, ⟨"decision"⟩, .notOtherwiseEstablished, .notProcedureOnly, False⟩ := by
  intro transferred
  have different : OriginalCanon1342DecreeAct.declarePenalty = .imposePenalty :=
    transferred.2.2.2.2.2.1
  contradiction

example : ¬ JudgeRuleTransferredToSuperiorByCanon1342p3
    ⟨1, .law, True, .imposePenalty, True, True, .imposePenalty, ⟨"decision"⟩,
      1, ⟨"decision"⟩, .notReviewed, .notProcedureOnly, False⟩ :=
  fun transferred => JudgeRuleContraryStatusByCanon1342p3.noConfusion
    transferred.2.2.2.2.2.2.2.2.1

-- c.1343 (1983): same optional penalty and choice-specific conscience/prudence.
example : OriginalAdjustmentPermittedByCanon1343
    ⟨⟨1, .law, some 1, True, True⟩, fun _ => True, fun a => a = .temperPenalty, none⟩ .temperPenalty :=
  canon1343_1983_choice_permits_tempering_or_penance _
    ⟨Or.inl rfl, rfl, True.intro, True.intro⟩ _ True.intro rfl

example : ¬ OriginalAdjustmentPermittedByCanon1343
    ⟨⟨1, .law, some 1, True, True⟩, fun _ => True, fun a => a = .temperPenalty, none⟩ .substitutePenance :=
  canon1343_1983_unreviewed_conscience_or_prudence_no_adjustment_screen _ _
    (Or.inr (by decide))

example : OriginalAdjustmentPermittedByCanon1343
    ⟨⟨1, .precept, some 1, True, True⟩, fun a => a = .substitutePenance, fun _ => True, none⟩ .substitutePenance :=
  canon1343_1983_choice_permits_tempering_or_penance _
    ⟨Or.inr rfl, rfl, True.intro, True.intro⟩ _ rfl True.intro

example : ¬ OriginalAdjustmentPermittedByCanon1343
    ⟨⟨1, .law, some 2, True, True⟩, fun _ => True, fun _ => True, none⟩ .temperPenalty := by
  apply canon1343_1983_no_choice_blocks_both_adjustments _
  intro power
  have different : some (2 : Nat) = some 1 := power.2.1
  contradiction

-- c.1343 (2021): complete same-penalty aggravation review, decision criteria and duty.
def c1343Aggravation (dignity : Bool) : AggravatedPenaltyByCanon1326 :=
  ⟨⟨True, True, True, false, false, false, dignity, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false⟩,
    .ferendaeSententiae, true⟩

def c1343ReviewedChoice (dignity : Bool) (reviewedPenalty : Nat)
    (actual : Option RevisedJudicialDispositionByCanon1343) : JudicialChoiceByCanon1343 :=
  ⟨⟨1, .law, some 1, True, True⟩, 3, 3, reviewedPenalty, True, c1343Aggravation dignity,
    fun _ => True, fun _ => True, fun _ => True, fun _ => True, fun _ => True,
    fun adjustment => adjustment = .temperPenalty, actual, False⟩

example : JudicialDecisionRequiredByCanon1343 (c1343ReviewedChoice true 1 none) :=
  canon1343_2021_optional_penalty_grant_creates_decision_duty _
    ⟨Or.inl rfl, rfl, True.intro, True.intro⟩

example : RevisedJudicialAdjustmentScreenByCanon1343
    (c1343ReviewedChoice false 1 none) .temperPenalty := by
  simp [RevisedJudicialAdjustmentScreenByCanon1343, RevisedOptionalDecisionScreenByCanon1343,
    JudicialDecisionRequiredByCanon1343, JudicialPenaltyChoicePowerByCanon1343,
    Canon1326ReviewMatchesJudicialChoiceByCanon1343, RevisedDecisionCriteriaByCanon1343,
    c1343ReviewedChoice, c1343Aggravation, FacultativePenaltyBecomesMandatoryByCanon1326p3,
    RevisedAggravatedCaseByCanon1326, AggravatingCircumstanceByCanon1326p1,
    PersistentOffendingGroundByCanon1326p1i1, DignityOrAbuseGroundByCanon1326p1i2,
    ForeseenCulpableOffenseGroundByCanon1326p1i3, DeliberateDisturbanceOrPassionGroundByCanon1326p1i4]

example : ¬ RevisedJudicialAdjustmentScreenByCanon1343
    (c1343ReviewedChoice true 1 none) .temperPenalty :=
  canon1343_mandatory_1326p3_penalty_blocks_discretionary_tempering _ _
    ⟨⟨True.intro, True.intro, Or.inr (Or.inl (Or.inl rfl))⟩, rfl⟩

example : ¬ RevisedJudicialAdjustmentScreenByCanon1343
    (c1343ReviewedChoice false 2 none) .temperPenalty := by
  intro screen
  have different : (2 : Nat) = 1 := screen.1.2.1.2.1
  contradiction

example : ¬ RevisedJudicialAdjustmentScreenByCanon1343
    (c1343ReviewedChoice false 1 none) .substitutePenance := by
  intro screen
  have mismatch : OriginalCanon1343Adjustment.substitutePenance = .temperPenalty := screen.2.1
  contradiction

example : ¬ RevisedJudicialAdjustmentScreenByCanon1343
    {c1343ReviewedChoice false 1 none with
      decisionAccordsWithScandalRepairRequirements := fun _ => False} .temperPenalty :=
  fun screen => screen.2.2.2.2.2.2

example : JudicialDecisionDutyUnfulfilledByCanon1343 (c1343ReviewedChoice true 1 none) :=
  canon1343_2021_unfulfilled_decision_duty_without_conforming_response _
    ⟨Or.inl rfl, rfl, True.intro, True.intro⟩
    (fun ⟨_, selected, _⟩ => by contradiction)

def c1344NoMitigationForBatch005 : PenaltyMitigationReviewByCanon1344i2 :=
  ⟨1, 2, 1, 2, False, False, .notReviewed, 1, 2, False, .insufficientOrUnreviewed⟩

def c1344CivilMitigationForBatch005 : PenaltyMitigationReviewByCanon1344i2 :=
  ⟨1, 2, 1, 2, False, False, .notReviewed, 1, 2, True, .sufficientlyPunished⟩

def c1344NoSuspensionForBatch005 : ExpiatorySuspensionReviewByCanon1344i3 :=
  ⟨1, 2, 3, 4, 5, False, False, False, False, none, False, none⟩

-- c.1344 introduction (1983): mandatory text does not remove conditional options.
example : OriginalOptionAvailableByCanon1344
    ⟨⟨⟨True, true, fun _ => True, fun _ => True, none⟩,
      ⟨1, 2, True, True⟩, .noUrgentNeed, c1344NoMitigationForBatch005, c1344NoSuspensionForBatch005⟩⟩ .defer :=
  canon1344main_1983_mandatory_words_do_not_remove_listed_judicial_options _
    .defer rfl ⟨True.intro, True.intro, True.intro⟩ ⟨by decide, True.intro, True.intro⟩

example : ¬ OriginalOptionAvailableByCanon1344
    ⟨⟨⟨False, true, fun _ => True, fun _ => True, none⟩,
      ⟨1, 2, True, True⟩, .noUrgentNeed, c1344NoMitigationForBatch005, c1344NoSuspensionForBatch005⟩⟩ .defer :=
  canon1344main_1983_no_reviewed_judicial_discretion_no_option_screen _ _
    (fun review => review.1)

example : ¬ OriginalOptionAvailableByCanon1344
    ⟨⟨⟨True, true, fun option => option = .mitigate, fun _ => True, none⟩,
      ⟨1, 2, True, True⟩, .noUrgentNeed, c1344NoMitigationForBatch005, c1344NoSuspensionForBatch005⟩⟩ .defer :=
  canon1344main_1983_no_reviewed_judicial_discretion_no_option_screen _ _
    (fun h => Canon1344JudicialOption.noConfusion h.2.1)

-- c.1344 introduction (2021): reviewed judge criterion and distinct actual options.
example : RevisedOptionAvailableByCanon1344
    ⟨⟨True, true, fun _ => True, fun option => option = .applyPenance, none⟩,
      ⟨1, 2, True, False⟩, .noUrgentNeed, c1344CivilMitigationForBatch005, c1344NoSuspensionForBatch005⟩ .applyPenance :=
  canon1344main_2021_mandatory_words_do_not_remove_listed_judicial_options _ _
    rfl ⟨True.intro, True.intro, rfl⟩ (Or.inr ⟨rfl, rfl, True.intro, Or.inl rfl⟩)

example : ¬ RevisedOptionAvailableByCanon1344
    ⟨⟨True, true, fun _ => True, fun option => option = .applyPenance, none⟩,
      ⟨1, 2, True, False⟩, .noUrgentNeed, c1344CivilMitigationForBatch005, c1344NoSuspensionForBatch005⟩ .mitigate :=
  canon1344main_2021_no_reviewed_judicial_discretion_no_option_screen _ _
    (fun review => Canon1344JudicialOption.noConfusion review.2.2)

example : RevisedOptionAvailableByCanon1344
    ⟨⟨True, false, fun _ => True, fun _ => True, none⟩,
      ⟨1, 2, True, True⟩, .noUrgentNeed, c1344NoMitigationForBatch005, c1344NoSuspensionForBatch005⟩ .defer :=
  ⟨⟨True.intro, True.intro, True.intro⟩, ⟨by decide, True.intro, True.intro⟩, rfl⟩

-- c.1344 n.1 (1983): later more opportune time and greater evils forecast.
example : OriginalOptionAvailableByCanon1344
    ⟨⟨⟨True, true, fun _ => True, fun _ => True, none⟩,
      ⟨3, 5, True, True⟩, .urgent, c1344NoMitigationForBatch005, c1344NoSuspensionForBatch005⟩⟩ .defer :=
  canon1344i1_1983_reviewed_later_opportunity_authorizes_deferment _
    ⟨True.intro, True.intro, True.intro⟩ ⟨by decide, True.intro, True.intro⟩

example : ¬ OriginalDeferPenaltyByCanon1344i1
    ⟨⟨⟨True, true, fun _ => True, fun _ => True, none⟩,
      ⟨3, 3, True, True⟩, .noUrgentNeed, c1344NoMitigationForBatch005, c1344NoSuspensionForBatch005⟩⟩ :=
  canon1344i1_1983_same_or_earlier_time_no_deferment _ (by decide)

example : ¬ OriginalDeferPenaltyByCanon1344i1
    ⟨⟨⟨True, true, fun _ => True, fun _ => True, none⟩,
      ⟨3, 5, False, True⟩, .noUrgentNeed, c1344NoMitigationForBatch005, c1344NoSuspensionForBatch005⟩⟩ :=
  fun ground => ground.2.1

-- c.1344 n.1 (2021): reviewed later opportunity, no urgent scandal-repair need.
example : RevisedOptionAvailableByCanon1344
    ⟨⟨True, true, fun _ => True, fun _ => True, none⟩,
      ⟨3, 5, True, True⟩, .noUrgentNeed, c1344NoMitigationForBatch005, c1344NoSuspensionForBatch005⟩ .defer :=
  canon1344i1_2021_reviewed_later_opportunity_and_no_urgent_scandal _
    ⟨True.intro, True.intro, True.intro⟩ ⟨by decide, True.intro, True.intro⟩ rfl

example : ¬ MayDeferPenaltyByCanon1344i1
    ⟨⟨True, true, fun _ => True, fun _ => True, none⟩,
      ⟨3, 5, True, True⟩, .urgent, c1344NoMitigationForBatch005, c1344NoSuspensionForBatch005⟩ :=
  canon1344i1_urgent_scandal_repair_need_blocks_deferment _
    ⟨by decide, True.intro, True.intro⟩ rfl

example : ¬ MayDeferPenaltyByCanon1344i1
    ⟨⟨True, true, fun _ => True, fun _ => True, none⟩,
      ⟨3, 5, True, True⟩, .notReviewed, c1344NoMitigationForBatch005, c1344NoSuspensionForBatch005⟩ :=
  canon1344i1_2021_no_reviewed_absence_of_urgent_need_no_deferment _ (by decide)

example : ¬ MayDeferPenaltyByCanon1344i1
    ⟨⟨True, true, fun _ => True, fun _ => True, none⟩,
      ⟨3, 3, True, True⟩, .noUrgentNeed, c1344NoMitigationForBatch005, c1344NoSuspensionForBatch005⟩ :=
  canon1344i1_2021_same_or_earlier_time_no_deferment _ (by decide)

-- c.1344 n.2 (1983): reform plus scandal repair or actual/foreseen sufficient civil punishment.
example : OriginalOptionAvailableByCanon1344
    ⟨⟨⟨True, true, fun _ => True, fun _ => True, none⟩, ⟨1, 2, False, False⟩,
      .notReviewed, ⟨1, 2, 1, 2, True, True, .inflictedHarmUnrepaired, 1, 2, False, .insufficientOrUnreviewed⟩,
      c1344NoSuspensionForBatch005⟩⟩ .abstain :=
  canon1344i2_1983_mitigation_ground_opens_three_reviewed_options _
    _ (Or.inl rfl) ⟨True.intro, True.intro, True.intro⟩
    (Or.inl ⟨rfl, rfl, True.intro, True.intro⟩)

example : OriginalOptionAvailableByCanon1344
    ⟨⟨⟨True, true, fun _ => True, fun _ => True, none⟩, ⟨1, 2, False, False⟩,
      .notReviewed, ⟨1, 2, 1, 2, False, False, .notReviewed, 1, 2, True, .sufficientPunishmentForeseen⟩,
      c1344NoSuspensionForBatch005⟩⟩ .mitigate :=
  canon1344i2_1983_mitigation_ground_opens_three_reviewed_options _
    _ (Or.inr (Or.inl rfl)) ⟨True.intro, True.intro, True.intro⟩
    (Or.inr ⟨rfl, rfl, True.intro, Or.inr rfl⟩)

example : ¬ OriginalAbstainMitigateOrPenanceByCanon1344i2
    ⟨⟨⟨True, true, fun _ => True, fun _ => True, none⟩, ⟨1, 2, False, False⟩,
      .notReviewed, ⟨1, 2, 1, 2, True, False, .notReviewed, 3, 2, True, .sufficientlyPunished⟩,
      c1344NoSuspensionForBatch005⟩⟩ := by
  apply canon1344i2_1983_no_reform_repair_and_no_civil_ground _
  · intro review
    exact review.2.2.2
  · intro civil
    have mismatch : (3 : Nat) = 1 := civil.1
    contradiction

-- c.1344 n.2 (2021): harm if inflicted, civil alternative remains independent.
example : RevisedOptionAvailableByCanon1344
    ⟨⟨True, true, fun _ => True, fun _ => True, none⟩, ⟨1, 2, False, False⟩,
      .notReviewed, ⟨1, 2, 1, 2, True, True, .noHarmInflicted, 1, 2, False, .insufficientOrUnreviewed⟩,
      c1344NoSuspensionForBatch005⟩ .applyPenance :=
  canon1344i2_2021_reviewed_ground_opens_three_options _
    _ (Or.inr (Or.inr rfl)) ⟨True.intro, True.intro, True.intro⟩
    (Or.inl ⟨⟨rfl, rfl, True.intro, True.intro⟩, Or.inl rfl⟩)

example : RevisedOptionAvailableByCanon1344
    ⟨⟨True, true, fun _ => True, fun _ => True, none⟩, ⟨1, 2, False, False⟩,
      .notReviewed, ⟨1, 2, 1, 2, False, False, .inflictedHarmUnrepaired, 1, 2, True, .sufficientPunishmentForeseen⟩,
      c1344NoSuspensionForBatch005⟩ .abstain :=
  canon1344i2_2021_reviewed_ground_opens_three_options _
    _ (Or.inl rfl) ⟨True.intro, True.intro, True.intro⟩
    (Or.inr ⟨rfl, rfl, True.intro, Or.inr rfl⟩)

example : ¬ MayAbstainOrMitigateByCanon1344i2
    ⟨⟨True, true, fun _ => True, fun _ => True, none⟩, ⟨1, 2, False, False⟩,
      .notReviewed, ⟨1, 2, 1, 2, True, True, .inflictedHarmUnrepaired, 1, 2, False, .insufficientOrUnreviewed⟩,
      c1344NoSuspensionForBatch005⟩ := by
  apply canon1344i2_2021_unrepaired_inflicted_harm_no_first_ground _
  · simp [HarmRepairRequirementByCanon1344i2]
  · intro civil
    exact civil.2.2.1

example : ¬ MayAbstainOrMitigateByCanon1344i2
    ⟨⟨True, true, fun _ => True, fun _ => True, none⟩, ⟨1, 2, False, False⟩,
      .notReviewed, ⟨1, 2, 1, 2, True, True, .notReviewed, 1, 2, False, .insufficientOrUnreviewed⟩,
      c1344NoSuspensionForBatch005⟩ := by
  apply canon1344i2_2021_unrepaired_inflicted_harm_no_first_ground _
  · simp [HarmRepairRequirementByCanon1344i2]
  · intro civil
    exact civil.2.2.1

-- c.1344 n.3 (1983): identified period and actual suspension distinct from candidate.
def c1344SuspensionForBatch005
    (actual : Prop) (relapsePosition : Nat)
    (prescription : PriorPenalActionPrescriptionStatusByCanon1344i3) : JudicialDiscretionByCanon1344 :=
  ⟨⟨True, true, fun _ => True, fun _ => True, none⟩, ⟨1, 2, False, False⟩,
    .noUrgentNeed, c1344NoMitigationForBatch005,
    ⟨1, 2, 3, 4, 5, True, True, True, True,
      some ⟨5, 4, 10, 20, True⟩, actual,
      some ⟨1, 6, True, relapsePosition, 3, 22, 22, True, prescription⟩⟩⟩

example : OriginalOptionAvailableByCanon1344
    ⟨c1344SuspensionForBatch005 False 12 .notPrescribedAtRelevantTime⟩ .suspendExpiatory :=
  canon1344i3_1983_first_offense_suspension_preserves_relapse_condition _
    ⟨True.intro, True.intro, True.intro⟩
    ⟨True.intro, True.intro, True.intro, True.intro,
      ⟨⟨5, 4, 10, 20, True⟩, rfl, rfl, rfl, by decide, True.intro⟩⟩ rfl

example : ¬ RelapseRequiresPenaltyForBothOffensesByCanon1344i3
    (c1344SuspensionForBatch005 False 12 .notPrescribedAtRelevantTime) :=
  canon1344i3_no_actual_suspension_no_cumulative_relapse_duty _ id

example : RelapseRequiresPenaltyForBothOffensesByCanon1344i3
    (c1344SuspensionForBatch005 True 19 .notPrescribedAtRelevantTime) :=
  canon1344i3_relapse_under_actual_suspension_and_unprescribed_prior_action _
    True.intro ⟨True.intro, True.intro, True.intro⟩
    ⟨⟨True.intro, True.intro, True.intro, True.intro,
      ⟨⟨5, 4, 10, 20, True⟩, rfl, rfl, rfl, by decide, True.intro⟩⟩, rfl⟩
    ⟨1, 6, True, 19, 3, 22, 22, True, .notPrescribedAtRelevantTime⟩
    ⟨rfl, rfl, by decide, True.intro,
      ⟨⟨5, 4, 10, 20, True⟩, ⟨rfl, rfl, rfl, by decide, True.intro⟩, by decide, by decide⟩⟩
    ⟨rfl, rfl, True.intro, rfl⟩

example : ¬ RelapseRequiresPenaltyForBothOffensesByCanon1344i3
    (c1344SuspensionForBatch005 True 20 .notPrescribedAtRelevantTime) := by
  rintro ⟨_, _, _, relapse, within, _⟩
  have same : relapse = ⟨1, 6, True, 20, 3, 22, 22, True, .notPrescribedAtRelevantTime⟩ :=
    Option.some.inj within.1.symm
  subst relapse
  rcases within.2.2.2.2 with ⟨period, matched, _, beforeEnd⟩
  have samePeriod : period = ⟨5, 4, 10, 20, True⟩ := Option.some.inj matched.1.symm
  subst period
  have impossible : 20 < 20 := beforeEnd
  omega

example : ¬ RelapseRequiresPenaltyForBothOffensesByCanon1344i3
    (c1344SuspensionForBatch005 True 12 .prescribedAtRelevantTime) :=
  canon1344i3_prescribed_prior_action_excludes_cumulative_retroactive_penalty _
    ⟨1, 6, True, 12, 3, 22, 22, True, .prescribedAtRelevantTime⟩ rfl rfl

-- c.1344 n.3 (2021): same typed eligibility and exact within-period duty.
example : RevisedOptionAvailableByCanon1344
    (c1344SuspensionForBatch005 False 10 .notPrescribedAtRelevantTime) .suspendExpiatory :=
  canon1344i3_2021_first_offense_suspension_with_reviewed_period _
    ⟨True.intro, True.intro, True.intro⟩
    ⟨True.intro, True.intro, True.intro, True.intro,
      ⟨⟨5, 4, 10, 20, True⟩, rfl, rfl, rfl, by decide, True.intro⟩⟩ rfl

example : RelapseRequiresPenaltyForBothOffensesByCanon1344i3
    (c1344SuspensionForBatch005 True 10 .notPrescribedAtRelevantTime) :=
  canon1344i3_relapse_under_actual_suspension_and_unprescribed_prior_action _
    True.intro ⟨True.intro, True.intro, True.intro⟩
    ⟨⟨True.intro, True.intro, True.intro, True.intro,
      ⟨⟨5, 4, 10, 20, True⟩, rfl, rfl, rfl, by decide, True.intro⟩⟩, rfl⟩
    ⟨1, 6, True, 10, 3, 22, 22, True, .notPrescribedAtRelevantTime⟩
    ⟨rfl, rfl, by decide, True.intro,
      ⟨⟨5, 4, 10, 20, True⟩, ⟨rfl, rfl, rfl, by decide, True.intro⟩, by decide, by decide⟩⟩
    ⟨rfl, rfl, True.intro, rfl⟩

example : ¬ RelapseRequiresPenaltyForBothOffensesByCanon1344i3
    (c1344SuspensionForBatch005 True 12 .notReviewed) := by
  rintro ⟨_, _, _, relapse, within, prior⟩
  have same : relapse = ⟨1, 6, True, 12, 3, 22, 22, True, .notReviewed⟩ :=
    Option.some.inj within.1.symm
  subst relapse
  exact PriorPenalActionPrescriptionStatusByCanon1344i3.noConfusion prior.2.2.2

example : ¬ MaySuspendExpiatoryPenaltyByCanon1344i3
    {c1344SuspensionForBatch005 True 12 .notPrescribedAtRelevantTime with
      suspensionReview := c1344NoSuspensionForBatch005} :=
  fun ground => ground.1.1

-- c.1345 (1983): actual listed grounds, not a type label alone.
example : OriginalMayAbstainByCanon1345
    ⟨True, 1, 2, True, False, True, False, False, False, False, 1, 2, True, False⟩ :=
  canon1345_1983_each_listed_ground_allows_reform_based_abstention _
    True.intro True.intro (Or.inr (Or.inl True.intro)) ⟨rfl, rfl, True.intro⟩

example : OriginalMayAbstainByCanon1345
    ⟨True, 1, 2, True, False, False, False, False, True, False, 1, 2, True, False⟩ :=
  canon1345_1983_each_listed_ground_allows_reform_based_abstention _
    True.intro True.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro))))) ⟨rfl, rfl, True.intro⟩

example : ¬ OriginalMayAbstainByCanon1345
    ⟨True, 1, 2, True, False, False, False, False, False, False, 1, 2, True, False⟩ :=
  canon1345_1983_no_listed_ground_no_abstention_screen _
    (by simp [OriginalAbstentionGroundByCanon1345])

example : ¬ OriginalMayAbstainByCanon1345
    ⟨True, 1, 2, True, False, True, False, False, False, False, 3, 2, True, False⟩ :=
  canon1345_1983_no_better_reform_finding_blocks_this_permission _ (by
    intro finding
    have mismatch : (3 : Nat) = 1 := finding.1
    contradiction)

-- c.1345 (2021): actual qualified grounds and n4 conflict guarded across independent routes.
def c1345BaseForBatch005 (independent mental : Prop) : OriginalAbstentionCaseByCanon1345 :=
  ⟨True, 1, 2, True, independent, independent, independent, independent,
    mental, mental, 1, 2, True, False⟩

def c1345N4ForBatch005 (artfullySought : Bool) : AggravatingFactsByCanon1326p1 :=
  ⟨True, True, True, false, false, false, false, false, false, false,
    false, false, artfullySought, artfullySought, false,
    false, false, false, false, false, false⟩

def c1345RevisedForBatch005
    (independent mental : Prop) (n4 : Bool) (compatibility : Prop)
    (adequacy : PastoralEndAdequacyByCanon1341) : RevisedAbstentionCaseByCanon1345 :=
  ⟨c1345BaseForBatch005 independent mental, True, 1, 2, True,
    c1345N4ForBatch005 n4, compatibility, adequacy⟩

example : RevisedMayAbstainByCanon1345
    (c1345RevisedForBatch005 True False false False .sufficient) := by
  simp [RevisedMayAbstainByCanon1345, RevisedGroundRespectingCanon1326n4ByCanon1345,
    Canon1326n4ReviewMatchesAbstentionByCanon1345, Canon1326n4AggravationEstablishedByCanon1345,
    AggravationContextByCanon1326p1, DeliberateDisturbanceOrPassionGroundByCanon1326p1i4,
    RevisedIndependentGroundByCanon1345, BetterReformFindingForThisOffenderByCanon1345,
    c1345RevisedForBatch005, c1345BaseForBatch005, c1345N4ForBatch005]

example : ¬ RevisedMayAbstainByCanon1345
    (c1345RevisedForBatch005 False True true True .sufficient) :=
  canon1345_2021_c1326_intoxication_exception_blocks_abstention _
    (by simp [RevisedIndependentGroundByCanon1345, c1345RevisedForBatch005, c1345BaseForBatch005])
    ⟨⟨True.intro, True.intro, True.intro⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩

example : ¬ RevisedMayAbstainByCanon1345
    (c1345RevisedForBatch005 True True true False .sufficient) := by
  intro permitted
  rcases permitted.2.2.1.2 with ordinary | qualified
  · exact ordinary.2 ⟨⟨True.intro, True.intro, True.intro⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  · exact qualified.2.2

-- Only the independently qualified compatibility proposition allows the
-- overlapping independent ground despite an established n4 aggravation.
example : RevisedMayAbstainByCanon1345
    (c1345RevisedForBatch005 True True true True .sufficient) :=
  canon1345_2021_reviewed_ground_and_better_reform_and_other_repair_route_allow_abstention _
    True.intro True.intro
    ⟨⟨rfl, rfl, True.intro⟩, Or.inr
      ⟨Or.inl True.intro, ⟨⟨True.intro, True.intro, True.intro⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩, True.intro⟩⟩
    ⟨rfl, rfl, True.intro⟩ rfl

example : RevisedPunishmentRequiredByCanon1345
    (c1345RevisedForBatch005 True False false False .insufficient) :=
  canon1345_2021_necessity_of_justice_and_scandal_creates_punishment_duty _
    True.intro True.intro (Or.inl (Or.inl True.intro)) rfl

example : ¬ RevisedMayAbstainByCanon1345
    (c1345RevisedForBatch005 True False false False .notReviewed) :=
  fun permitted => PastoralEndAdequacyByCanon1341.noConfusion permitted.2.2.2.2

-- c.1346 (1983): same accused, distinct ferendae penalties, equitable moderation.
def c1346AggregateForBatch005 (secondMode : PenaltyMode) (secondOffense : Nat) :
    OffensePenaltyAggregationCaseByCanon1346 :=
  ⟨1, [2, 3], fun _ person => person = 1,
    [⟨10, 2, .ferendaeSententiae⟩, ⟨11, secondOffense, secondMode⟩]⟩

example : OriginalModerationPermittedByCanon1346
    ⟨c1346AggregateForBatch005 .ferendaeSententiae 3, [10, 11], True, True, True, True, False⟩ := by
  apply canon1346_1983_multiple_excessive_penalties_allow_equitable_moderation _
  · refine ⟨True.intro, ?_, List.Perm.refl _, True.intro⟩
    simp [FerendaeAccumulationScopeByCanon1346, ActualOffenseScopeByCanon1346, c1346AggregateForBatch005]
  · exact True.intro
  · exact True.intro

example : ¬ OriginalModerationPermittedByCanon1346
    ⟨c1346AggregateForBatch005 .lataeSententiae 3, [10, 11], True, True, True, True, False⟩ := by
  apply canon1346_1983_wrong_mode_or_unrelated_penalty_no_this_moderation _
  intro scope
  have wrongMode : PenaltyMode.lataeSententiae = .ferendaeSententiae :=
    (scope.2.2.2.2 ⟨11, 3, .lataeSententiae⟩ (by simp [c1346AggregateForBatch005])).2
  contradiction

example : ¬ OriginalModerationPermittedByCanon1346
    ⟨c1346AggregateForBatch005 .ferendaeSententiae 9, [10, 11], True, True, True, True, False⟩ := by
  apply canon1346_1983_wrong_mode_or_unrelated_penalty_no_this_moderation _
  intro scope
  have unrelated : (9 : Nat) ∈ [2, 3] :=
    (scope.2.2.2.2 ⟨11, 9, .ferendaeSententiae⟩ (by simp [c1346AggregateForBatch005])).1
  simp at unrelated

-- c.1346 §1 (2021): ordinary count and actual per-delict assignment.
example : OrdinaryPenaltyCountDirectiveByCanon1346p1
    ⟨1, [2, 3], fun _ person => person = 1, []⟩ 2 :=
  canon1346p1_2021_ordinary_count_is_per_offense _
    (by simp [ActualOffenseScopeByCanon1346])

example : OrdinaryOnePenaltyPerOffenseByCanon1346
    (c1346AggregateForBatch005 .lataeSententiae 3) :=
  canon1346p1_2021_identified_one_per_offense_assignment_fulfills_ordinary_rule _
    (by simp [ActualOffenseScopeByCanon1346, c1346AggregateForBatch005])
    (List.Perm.refl _) (by simp [c1346AggregateForBatch005])

example : ¬ OrdinaryOnePenaltyPerOffenseByCanon1346
    (c1346AggregateForBatch005 .ferendaeSententiae 2) := by
  intro allocated
  have membership : (3 : Nat) ∈ [2, 2] :=
    allocated.2.1.symm.mem_iff.mp (by simp [c1346AggregateForBatch005])
  simp at membership

example : ¬ OrdinaryOnePenaltyPerOffenseByCanon1346
    ⟨1, [2, 3], fun _ _ => True,
      [⟨10, 2, .ferendaeSententiae⟩, ⟨10, 3, .ferendaeSententiae⟩]⟩ := by
  intro allocated
  have duplicate : ([10, 10] : List Nat).Nodup := allocated.2.2
  simp at duplicate

-- c.1346 §2 (2021): optional moderation and vigilance, actual exercise separate.
def c1346ModeratorForBatch005 : OriginalPenaltyAggregationByCanon1346 :=
  ⟨c1346AggregateForBatch005 .ferendaeSententiae 3, [11, 10],
    True, True, True, True, False⟩

theorem c1346ReviewedPowerForBatch005 : OriginalModerationPowerByCanon1346 c1346ModeratorForBatch005 := by
  refine ⟨True.intro, ?_, ?_, True.intro⟩
  · simp [FerendaeAccumulationScopeByCanon1346, ActualOffenseScopeByCanon1346,
      c1346ModeratorForBatch005, c1346AggregateForBatch005]
  · exact List.Perm.swap 10 11 []

example : MayModerateExcessivePenaltyAccumulationByCanon1346p2
    ⟨c1346ModeratorForBatch005, 1, False, False⟩ :=
  canon1346p2_2021_judge_may_moderate_within_equitable_limits _
    c1346ReviewedPowerForBatch005 True.intro True.intro

example : MayPlaceOffenderUnderVigilanceByCanon1346p2
    ⟨c1346ModeratorForBatch005, 1, True, False⟩ :=
  canon1346p2_2021_judge_may_also_place_same_offender_under_vigilance _
    c1346ReviewedPowerForBatch005 rfl True.intro

example : ¬ MayPlaceOffenderUnderVigilanceByCanon1346p2
    ⟨c1346ModeratorForBatch005, 2, True, True⟩ := by
  intro vigilance
  have unrelated : (2 : Nat) = 1 := vigilance.2.1
  contradiction

-- c.1347 §1 (1983): actual qualifying warning and allotted repentance interval.
def c1347WarningForBatch005 : CensureWarningCaseByCanon1347 :=
  ⟨⟨"reus"⟩, ⟨"delict"⟩, ⟨"reus"⟩, ⟨"delict"⟩, 1, True, 2, 5, 5, True⟩

example : CensureValidityRequirementByCanon1347 c1347WarningForBatch005 :=
  canon1347p1_1983_warning_and_time_satisfy_censure_validity_requirement _
    rfl rfl (by decide) True.intro (by decide) (by decide) True.intro

example : ¬ CensureValidityRequirementByCanon1347
    { c1347WarningForBatch005 with warnedToWithdrawFromContumacy := False } :=
  fun h => h.2.2.2.1

example : ¬ CensureValidityRequirementByCanon1347
    { c1347WarningForBatch005 with warnedOffender := ⟨"other"⟩ } := by
  intro h
  have mismatch : ("other" : String) = "reus" := congrArg CanonLaw.Ontology.PhysicalPersonId.key h.1
  contradiction

example : ¬ CensureValidityRequirementByCanon1347
    { c1347WarningForBatch005 with impositionAt := 4 } := by
  intro h
  have early : 5 ≤ 4 := h.2.2.2.2.2.1
  omega

-- c.1347 §1 (2021): warning identity, absence and secondary precept context.
example : ¬ CensureValidityRequirementByCanon1347
    { c1347WarningForBatch005 with warningCount := 0 } :=
  canon1347p1_2021_warning_omission_blocks_censure_validity_requirement _ rfl

example : ¬ CensureValidityRequirementByCanon1347
    { c1347WarningForBatch005 with warnedDelict := ⟨"unrelated"⟩ } := by
  intro h
  have mismatch : ("unrelated" : String) = "delict" := congrArg CanonLaw.Ontology.EventId.key h.2.1
  contradiction

example : ¬ CensureValidityRequirementByCanon1347
    { c1347WarningForBatch005 with qualifyingWarningAt := 5 } := by
  intro h
  exact Nat.lt_irrefl 5 h.2.2.2.2.1

def c1347PreceptForBatch005 : RevisedPreceptWarningReviewByCanon1347 :=
  ⟨c1347WarningForBatch005, ⟨"precept"⟩, ⟨"reus"⟩, ⟨"delict"⟩,
    True, True, 2, True⟩

example : CensureValidityRequirementByCanon1347 c1347PreceptForBatch005.warning :=
  canon1347p1_2021_reviewed_precept_warning_witness_satisfies_local_requirement _
    ⟨True.intro, True.intro, rfl, rfl, rfl, True.intro,
      ⟨rfl, rfl, by decide, True.intro, by decide, by decide, True.intro⟩⟩

example : ¬ RevisedPreceptSuppliesWarningWitnessByCanon1347
    { c1347PreceptForBatch005 with qualifiedPreceptServesWarningFunction := False } :=
  fun h => h.2.2.2.2.2.1

-- c.1347 §2 (1983): true repentance and either both repairs or serious promise.
def c1347RepairForBatch005 : CensureContumacyCaseByCanon1347 :=
  ⟨⟨"reus"⟩, ⟨"delict"⟩, fun p d => p.key = "reus" ∧ d.key = "delict",
    fun _ _ => True, fun _ _ => True, fun _ _ => False⟩

example : ContumacyDepartedByCanon1347p2 c1347RepairForBatch005 :=
  canon1347p2_1983_repentance_and_reparation_or_promise_end_contumacy _
    ⟨rfl, rfl⟩ (Or.inl ⟨True.intro, True.intro⟩)

example : ContumacyDepartedByCanon1347p2
    { c1347RepairForBatch005 with
      adequatelyRepairedHarmOf := (fun _ _ => False)
      adequatelyRepairedScandalOf := (fun _ _ => False)
      seriouslyPromisedAdequateRepairOfHarmAndScandal := (fun _ _ => True) } :=
  canon1347p2_1983_repentance_and_reparation_or_promise_end_contumacy _
    ⟨rfl, rfl⟩ (Or.inr True.intro)

example : ¬ ContumacyDepartedByCanon1347p2
    { c1347RepairForBatch005 with adequatelyRepairedHarmOf := fun _ _ => False } := by
  intro h
  rcases h.2 with repaired | promised
  · exact repaired.1
  · exact promised

example : ¬ ContumacyDepartedByCanon1347p2
    { c1347RepairForBatch005 with delict := ⟨"other"⟩ } := by
  intro h
  have mismatch : ("other" : String) = "delict" := h.1.2
  contradiction

-- c.1347 §2 (2021): explicit serious promise to fulfill the same reparation.
example : ContumacyDepartedByCanon1347p2
    { c1347RepairForBatch005 with
      adequatelyRepairedHarmOf := (fun _ _ => False)
      adequatelyRepairedScandalOf := (fun _ _ => False)
      seriouslyPromisedAdequateRepairOfHarmAndScandal :=
        (fun p d => p.key = "reus" ∧ d.key = "delict") } :=
  canon1347p2_2021_repentance_and_repair_or_serious_promise_establish_departure _
    ⟨rfl, rfl⟩ (Or.inr ⟨rfl, rfl⟩)

example : ¬ ContumacyDepartedByCanon1347p2
    { c1347RepairForBatch005 with trulyRepentedOf := (fun _ _ => False) } :=
  canon1347p2_2021_missing_repentance_blocks_departure_from_contumacy _ id

example : ¬ ContumacyDepartedByCanon1347p2
    { c1347RepairForBatch005 with
      adequatelyRepairedHarmOf := (fun _ _ => False)
      seriouslyPromisedAdequateRepairOfHarmAndScandal :=
        (fun p d => p.key = "reus" ∧ d.key = "unrelated") } := by
  intro h
  rcases h.2 with repaired | promised
  · exact repaired.1
  · have mismatch : ("delict" : String) = "unrelated" := promised.2
    contradiction

end ComprehensiveSemantic.Worker3
