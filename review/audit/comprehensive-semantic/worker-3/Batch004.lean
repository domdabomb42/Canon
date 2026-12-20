import CanonLaw.Stage4.PenalLaw

namespace ComprehensiveSemantic.Worker3
open CanonLaw.Stage4.PenalLaw

-- c.1333 §1 item3 (1983): office-attached rights and duties separately scoped.
example (id : Nat) : OriginalSuspensionProhibitsByCanon1333p1
    ⟨true, True, ⟨.outsideSpecifiedScope, .outsideSpecifiedScope, .allActs,
      .particularActs (fun identity => identity = 2)⟩⟩ .exerciseOfficeAttachedRight id :=
  canon1333p1i3_1983_specified_office_right_or_duty_prohibited
    ⟨true, True, ⟨.outsideSpecifiedScope, .outsideSpecifiedScope, .allActs,
      .particularActs (fun identity => identity = 2)⟩⟩ .exerciseOfficeAttachedRight id
    rfl True.intro (Or.inl rfl) True.intro
example : OriginalSuspensionProhibitsByCanon1333p1
    ⟨true, True, ⟨.outsideSpecifiedScope, .outsideSpecifiedScope, .allActs,
      .particularActs (fun identity => identity = 2)⟩⟩ .exerciseOfficeAttachedFunctionOrDuty 2 :=
  canon1333p1i3_1983_specified_office_right_or_duty_prohibited
    ⟨true, True, ⟨.outsideSpecifiedScope, .outsideSpecifiedScope, .allActs,
      .particularActs (fun identity => identity = 2)⟩⟩ .exerciseOfficeAttachedFunctionOrDuty 2
    rfl True.intro (Or.inr rfl) rfl
example : ¬ OriginalSuspensionProhibitsByCanon1333p1
    ⟨true, True, ⟨.outsideSpecifiedScope, .outsideSpecifiedScope, .allActs,
      .particularActs (fun identity => identity = 2)⟩⟩ .exerciseOfficeAttachedFunctionOrDuty 3 := by
  apply canon1333p1i3_1983_unselected_office_attached_exercise_no_scope_prohibition
  · exact Or.inr rfl
  · simp [SuspensionEffectSpecifiedByCanon1333p1, SuspensionActIncludedByCanon1333p1]

-- c.1333 §1 item3 (2021): separate exact office-attached right/function scope.
example : SuspensionProhibitsByCanon1333p1
    ⟨True, ⟨.outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope,
      .particularActs (fun id => id = 5)⟩⟩ .exerciseOfficeAttachedFunctionOrDuty 5 :=
  canon1333p1_suspension_prohibits_specified_office_rights_or_duties
    ⟨True, ⟨.outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope,
      .particularActs (fun id => id = 5)⟩⟩ .exerciseOfficeAttachedFunctionOrDuty 5
    True.intro (Or.inr rfl) rfl
example : ¬ SuspensionProhibitsByCanon1333p1
    ⟨True, ⟨.outsideSpecifiedScope, .outsideSpecifiedScope, .outsideSpecifiedScope,
      .particularActs (fun id => id = 5)⟩⟩ .exerciseOfficeAttachedRight 5 := by
  apply canon1333p1i3_2021_unselected_office_attached_exercise_no_scope_prohibition
  · exact Or.inl rfl
  · simp [SuspensionEffectSpecifiedByCanon1333p1, SuspensionActIncludedByCanon1333p1]
example : ¬ SuspensionProhibitsByCanon1333p1
    ⟨True, ⟨.outsideSpecifiedScope, .outsideSpecifiedScope, .allActs,
      .particularActs (fun id => id = 5)⟩⟩ .exerciseOfficeAttachedFunctionOrDuty 6 := by
  apply canon1333p1i3_2021_unselected_office_attached_exercise_no_scope_prohibition
  · exact Or.inr rfl
  · simp [SuspensionEffectSpecifiedByCanon1333p1, SuspensionActIncludedByCanon1333p1]

-- c.1333 §2 (1983): original sentence and strict post-sentence chronology.
example (c : OriginalSuspensionGovernanceValidityCaseByCanon1333p2)
    (cleric : c.targetIsCleric)
    (sourceCase : SuspensionValidityRestrictionCaseByCanon1333p2 c.facts)
    (sentence : c.facts.decisionKind = .condemnatorySentence ∨
      c.facts.decisionKind = .declaratorySentence)
    (thisPenalty : c.decisionImposesOrDeclaresThisSuspension) :
    OriginalCannotValidlyPlaceGovernanceActByCanon1333p2 c :=
  canon1333p2_1983_governance_invalidity_needs_special_rule_and_sentence c cleric sourceCase sentence thisPenalty
example (c : OriginalSuspensionGovernanceValidityCaseByCanon1333p2)
    (decree : c.facts.decisionKind = .declaratoryDecree) :
    ¬ OriginalCannotValidlyPlaceGovernanceActByCanon1333p2 c :=
  canon1333p2_1983_decree_alone_outside_sentence_condition c (Or.inr decree)
example (c : OriginalSuspensionGovernanceValidityCaseByCanon1333p2)
    (atSentence : c.facts.governanceActPosition = c.facts.decisionPosition) :
    ¬ OriginalCannotValidlyPlaceGovernanceActByCanon1333p2 c :=
  canon1333p2_1983_before_or_at_sentence_no_incapacity_under_this_rule c (Nat.le_of_eq atSentence)
example : SuspensionValidityRestrictionMayBeSpecifiedByCanon1333p2 .law := Or.inl rfl
example : SuspensionValidityRestrictionMayBeSpecifiedByCanon1333p2 .precept := Or.inr rfl
example : ¬ SuspensionValidityRestrictionMayBeSpecifiedByCanon1333p2 .otherOrUnreviewed := by
  simp [SuspensionValidityRestrictionMayBeSpecifiedByCanon1333p2]

-- c.1333 §2 (2021): revised decree route applies only to this penalty after decision.
example (c : RevisedSuspensionGovernanceValidityCaseByCanon1333p2)
    (sourceCase : SuspensionValidityRestrictionCaseByCanon1333p2 c.facts)
    (listed : RevisedDecisionKindListedByCanon1333p2 c.facts.decisionKind)
    (penalty : c.decisionImposesOrDeclaresThisSuspension) :
    RevisedCannotValidlyPlaceGovernanceActByCanon1333p2 c :=
  canon1333p2_2021_special_rule_after_penalty_sentence_or_decree c sourceCase listed penalty
example (c : RevisedSuspensionGovernanceValidityCaseByCanon1333p2)
    (noRule : ¬ c.facts.applicableSpecialRuleRestrictsThisGovernanceAct) :
    ¬ RevisedCannotValidlyPlaceGovernanceActByCanon1333p2 c :=
  canon1333p2_2021_no_special_rule_no_incapacity_under_this_rule c noRule
example (c : RevisedSuspensionGovernanceValidityCaseByCanon1333p2)
    (notAfter : c.facts.governanceActPosition ≤ c.facts.decisionPosition) :
    ¬ RevisedCannotValidlyPlaceGovernanceActByCanon1333p2 c :=
  canon1333p2_2021_before_or_at_decision_no_incapacity_under_this_rule c notAfter
example (c : RevisedSuspensionGovernanceValidityCaseByCanon1333p2)
    (unrelated : ¬ c.decisionImposesOrDeclaresThisSuspension) :
    ¬ RevisedCannotValidlyPlaceGovernanceActByCanon1333p2 c :=
  canon1333p2_2021_unrelated_decision_no_incapacity_under_this_rule c unrelated
example : RevisedDecisionKindListedByCanon1333p2 .condemnatoryDecree :=
  Or.inr (Or.inr (Or.inl rfl))
example : RevisedDecisionKindListedByCanon1333p2 .declaratoryDecree :=
  Or.inr (Or.inr (Or.inr rfl))

-- c.1333 §3 (1983): any established exclusion defeats even otherwise scoped prohibition.
example (c : OriginalSuspensionRestrictionReviewByCanon1333p3)
    (effect : OriginalSuspensionExclusionByCanon1333p3)
    (excluded : OriginalSuspensionExclusionAppliesByCanon1333p3 c.exclusionFactsForSameRestriction effect) :
    ¬ OriginalSuspensionScopeSurvivesExclusionsByCanon1333p3 c :=
  canon1333p3_1983_any_established_exclusion_blocks_the_reviewed_scope_ground c effect excluded
example (c : OriginalSuspensionRestrictionReviewByCanon1333p3)
    (specifiedGround : OriginalSuspensionProhibitsByCanon1333p1 c.suspensionCase c.effectAtIssue c.actIdentity)
    (anyExcluded : AnyOriginalSuspensionExclusionByCanon1333p3 c.exclusionFactsForSameRestriction) :
    ¬ OriginalSuspensionScopeSurvivesExclusionsByCanon1333p3 c := by
  intro survives
  exact survives.2 anyExcluded

-- c.1333 §3 (2021): mandatory veto from any applicable same-target exclusion.
example (c : RevisedSuspensionRestrictionReviewByCanon1333p3)
    (effect : SuspensionExclusionKindByCanon1333p3)
    (excluded : RevisedSuspensionExclusionAppliesByCanon1333p3 c.exclusionFactsForSameRestriction effect) :
    ¬ RevisedSuspensionScopeSurvivesExclusionsByCanon1333p3 c :=
  canon1333p3_2021_any_established_exclusion_blocks_the_reviewed_scope_ground c effect excluded
example (c : RevisedSuspensionRestrictionReviewByCanon1333p3)
    (specifiedGround : SuspensionProhibitsByCanon1333p1 c.suspensionCase c.effectAtIssue c.actIdentity)
    (anyExcluded : AnyRevisedSuspensionExclusionByCanon1333p3 c.exclusionFactsForSameRestriction) :
    ¬ RevisedSuspensionScopeSurvivesExclusionsByCanon1333p3 c := by
  intro survives
  exact survives.2 anyExcluded

-- c.1333 §3 item1 (1983): specific office or governance power and constituting superior.
example (c : SuspensionExclusionByCanon1333p3)
    (office : c.restrictionObjectAtIssue = .office)
    (outside : c.outsideAuthorityOfSuperiorConstitutingThisPenalty = true) :
    OriginalSuspensionExclusionAppliesByCanon1333p3 c
      .officeOrGovernanceOutsideConstitutingSuperiorAuthority :=
  canon1333p3i1_1983_office_or_governance_outside_constituting_superior_unaffected
    c (Or.inl office) outside
example (c : SuspensionExclusionByCanon1333p3)
    (power : c.restrictionObjectAtIssue = .governancePower)
    (outside : c.outsideAuthorityOfSuperiorConstitutingThisPenalty = true) :
    OriginalSuspensionExclusionAppliesByCanon1333p3 c
      .officeOrGovernanceOutsideConstitutingSuperiorAuthority :=
  canon1333p3i1_1983_office_or_governance_outside_constituting_superior_unaffected
    c (Or.inr power) outside
example (c : SuspensionExclusionByCanon1333p3)
    (unrelated : c.restrictionObjectAtIssue = .otherObject) :
    ¬ OriginalSuspensionExclusionAppliesByCanon1333p3 c
      .officeOrGovernanceOutsideConstitutingSuperiorAuthority :=
  canon1333p3i1_1983_unrelated_object_no_this_exclusion c unrelated

-- c.1333 §3 item1 (2021): source exclusion conditional on exact object/superior.
example (c : SuspensionExclusionByCanon1333p3)
    (office : c.restrictionObjectAtIssue = .office)
    (outside : c.outsideAuthorityOfSuperiorConstitutingThisPenalty = true) :
    RevisedSuspensionExclusionAppliesByCanon1333p3 c
      .officeOrGovernanceOutsideConstitutingSuperiorAuthority :=
  canon1333p3i1_2021_office_or_governance_outside_constituting_superior_unaffected
    c (Or.inl office) outside
example (c : SuspensionExclusionByCanon1333p3)
    (power : c.restrictionObjectAtIssue = .governancePower)
    (outside : c.outsideAuthorityOfSuperiorConstitutingThisPenalty = true) :
    RevisedSuspensionExclusionAppliesByCanon1333p3 c
      .officeOrGovernanceOutsideConstitutingSuperiorAuthority :=
  canon1333p3i1_2021_office_or_governance_outside_constituting_superior_unaffected
    c (Or.inr power) outside
example (c : SuspensionExclusionByCanon1333p3)
    (unrelated : c.restrictionObjectAtIssue = .otherObject) :
    ¬ RevisedSuspensionExclusionAppliesByCanon1333p3 c
      .officeOrGovernanceOutsideConstitutingSuperiorAuthority :=
  canon1333p3i1_2021_unrelated_object_no_this_exclusion c unrelated

-- c.1333 §3 item2 (1983): actual held and office-based residence right.
example (c : SuspensionExclusionByCanon1333p3)
    (held : c.offenderHoldsResidenceRightAtIssue = true)
    (officeBased : c.residenceRightAtIssueHeldByReasonOfOffice = true) :
    OriginalSuspensionExclusionAppliesByCanon1333p3 c .officeAttachedResidenceRight :=
  canon1333p3i2_1983_office_attached_residence_is_unaffected c held officeBased
example (c : SuspensionExclusionByCanon1333p3)
    (notHeld : c.offenderHoldsResidenceRightAtIssue = false) :
    ¬ OriginalSuspensionExclusionAppliesByCanon1333p3 c .officeAttachedResidenceRight :=
  canon1333p3i2_1983_no_held_residence_right_no_this_exclusion c (Or.inl notHeld)
example (c : SuspensionExclusionByCanon1333p3)
    (notBasis : c.residenceRightAtIssueHeldByReasonOfOffice = false) :
    ¬ OriginalSuspensionExclusionAppliesByCanon1333p3 c .officeAttachedResidenceRight :=
  canon1333p3i2_1983_no_held_residence_right_no_this_exclusion c (Or.inr notBasis)

-- c.1333 §3 item2 (2021): positive existing office-based residence exclusion.
example (c : SuspensionExclusionByCanon1333p3)
    (held : c.offenderHoldsResidenceRightAtIssue = true)
    (officeBased : c.residenceRightAtIssueHeldByReasonOfOffice = true) :
    RevisedSuspensionExclusionAppliesByCanon1333p3 c .officeAttachedResidenceRight :=
  canon1333p3i2_2021_office_based_held_residence_right_unaffected c held officeBased
example (c : SuspensionExclusionByCanon1333p3)
    (notHeld : c.offenderHoldsResidenceRightAtIssue = false) :
    ¬ RevisedSuspensionExclusionAppliesByCanon1333p3 c .officeAttachedResidenceRight :=
  canon1333p3i2_2021_missing_held_residence_right_or_office_basis_no_this_exclusion
    c (Or.inl notHeld)
example (c : SuspensionExclusionByCanon1333p3)
    (notOffice : c.residenceRightAtIssueHeldByReasonOfOffice = false) :
    ¬ RevisedSuspensionExclusionAppliesByCanon1333p3 c .officeAttachedResidenceRight :=
  canon1333p3i2_2021_missing_held_residence_right_or_office_basis_no_this_exclusion
    c (Or.inr notOffice)

-- c.1333 §3 n.3 (1983): the entitlement and office nexus are distinct.
example (c : SuspensionExclusionByCanon1333p3)
    (auto : c.lataeSententiaeSuspension = true)
    (right : c.offenderHoldsAdministrationRightAtIssue = true)
    (goods : c.goodsAtIssuePertainingToOffendersOwnOffice = true) :
    OriginalSuspensionExclusionAppliesByCanon1333p3 c
      .administrationOfOfficeGoodsUnderAutomaticPenalty :=
  canon1333p3i3_1983_automatic_penalty_excludes_office_goods_administration c auto right goods

example (c : SuspensionExclusionByCanon1333p3)
    (missing : c.offenderHoldsAdministrationRightAtIssue = false) :
    ¬ OriginalSuspensionExclusionAppliesByCanon1333p3 c
      .administrationOfOfficeGoodsUnderAutomaticPenalty :=
  canon1333p3i3_1983_missing_right_or_office_goods_no_this_exclusion c (Or.inl (by simp [missing]))

example (c : SuspensionExclusionByCanon1333p3)
    (missing : c.goodsAtIssuePertainingToOffendersOwnOffice = false) :
    ¬ OriginalSuspensionExclusionAppliesByCanon1333p3 c
      .administrationOfOfficeGoodsUnderAutomaticPenalty :=
  canon1333p3i3_1983_missing_right_or_office_goods_no_this_exclusion c (Or.inr (by simp [missing]))

-- c.1333 §3 n.3 (2021).
example (c : SuspensionExclusionByCanon1333p3)
    (auto : c.lataeSententiaeSuspension = true)
    (right : c.offenderHoldsAdministrationRightAtIssue = true)
    (goods : c.goodsAtIssuePertainingToOffendersOwnOffice = true) :
    RevisedSuspensionExclusionAppliesByCanon1333p3 c
      .administrationOfOfficeGoodsUnderAutomaticPenalty :=
  canon1333p3i3_2021_automatic_penalty_excludes_office_goods_administration_right c auto right goods

example (c : SuspensionExclusionByCanon1333p3)
    (missing : c.lataeSententiaeSuspension = false) :
    ¬ RevisedSuspensionExclusionAppliesByCanon1333p3 c
      .administrationOfOfficeGoodsUnderAutomaticPenalty :=
  canon1333p3i3_2021_missing_automatic_mode_right_or_office_goods_no_this_exclusion c (Or.inl (by simp [missing]))

example (c : SuspensionExclusionByCanon1333p3)
    (missing : c.offenderHoldsAdministrationRightAtIssue = false) :
    ¬ RevisedSuspensionExclusionAppliesByCanon1333p3 c
      .administrationOfOfficeGoodsUnderAutomaticPenalty :=
  canon1333p3i3_2021_missing_automatic_mode_right_or_office_goods_no_this_exclusion c (Or.inr (Or.inl (by simp [missing])))

-- c.1333 §4 (1983): actual pension receipt in good faith.
example : DutyToRestoreByCanon1333p4 ⟨.pension, true, true, true⟩ := by
  exact canon1333p4_1983_illicit_receipt_requires_restoration_even_in_good_faith
    ⟨.pension, true, true, true⟩ (by unfold ListedReceiptByCanon1333p4; decide) rfl rfl rfl

example : ¬ DutyToRestoreByCanon1333p4 ⟨.remuneration, false, true, true⟩ :=
  canon1333p4_1983_no_suspension_prohibition_of_receipt_no_this_duty
    ⟨.remuneration, false, true, true⟩ (by decide)

example : ¬ DutyToRestoreByCanon1333p4 ⟨.otherReceipt, true, true, false⟩ := by
  intro duty
  exact duty.1 rfl

-- c.1333 §4 (2021): remuneration and similar receipts included.
example : DutyToRestoreByCanon1333p4 ⟨.remuneration, true, true, true⟩ :=
  canon1333p4_bona_fides_does_not_cancel_restoration_duty
    ⟨.remuneration, true, true, true⟩
    (by unfold ListedReceiptByCanon1333p4; decide) rfl rfl rfl

example : DutyToRestoreByCanon1333p4 ⟨.similarReceipt, true, true, false⟩ :=
  canon1333p4_illicit_receipt_triggers_restoration_duty
    ⟨.similarReceipt, true, true, false⟩
    (by unfold ListedReceiptByCanon1333p4; decide) rfl rfl

example : ¬ DutyToRestoreByCanon1333p4 ⟨.pension, true, false, true⟩ := by
  intro duty
  exact Bool.noConfusion duty.2.2

-- c.1334 §1 (1983): each listed source and the preceding canon's limits.
example : SuspensionScopeDeterminedByCanon1334p1 ⟨True, False, False, False, True⟩ :=
  canon1334p1_1983_law_precept_sentence_or_decree_sets_limited_scope
    ⟨True, False, False, False, True⟩ trivial (Or.inr (Or.inr (Or.inr trivial)))

example : ¬ SuspensionScopeDeterminedByCanon1334p1 ⟨False, True, False, False, False⟩ :=
  fun scope => scope.1

example : ¬ SuspensionScopeDeterminedByCanon1334p1 ⟨True, False, False, False, False⟩ := by
  intro scope
  rcases scope.2 with law | precept | sentence | decree
  · exact law
  · exact precept
  · exact sentence
  · exact decree

-- c.1334 §1 (2021): actual decree and precept branches in revised proofs.
example : SuspensionScopeDeterminedByCanon1334p1 ⟨True, False, False, False, True⟩ :=
  canon1334p1_scope_may_be_fixed_by_sentence_or_decree
    ⟨True, False, False, False, True⟩ (Or.inr trivial) trivial

example : SuspensionScopeDeterminedByCanon1334p1 ⟨True, False, True, False, False⟩ :=
  canon1334p1_2021_scope_may_be_fixed_by_law_or_precept
    ⟨True, False, True, False, False⟩ (Or.inr trivial) trivial

example : ¬ SuspensionScopeDeterminedByCanon1334p1 ⟨False, False, False, True, False⟩ :=
  fun scope => canon1334p1_scope_must_be_determined_within_canon1333_limits
    ⟨False, False, False, True, False⟩ scope

-- c.1334 §2 (1983): prospective law/precept distinction and full scope.
example : MayConstituteUndeterminedAutomaticSuspensionByCanon1334p2 ⟨.law, true, true, true, false⟩ :=
  canon1334p2_1983_law_may_establish_unrestricted_automatic_suspension
    ⟨.law, true, true, true, false⟩ rfl rfl rfl rfl

example : ¬ MayConstituteUndeterminedAutomaticSuspensionByCanon1334p2 ⟨.precept, true, true, true, true⟩ :=
  canon1334p2_precept_cannot_establish_undetermined_automatic_suspension
    ⟨.precept, true, true, true, true⟩ rfl

example (effect : SuspensionEffectByCanon1333p1) (id : Nat) :
    SuspensionEffectSpecifiedByCanon1333p1 UndeterminedAutomaticSuspensionFullScopeByCanon1334p2 effect id :=
  (canon1334p2_1983_unrestricted_automatic_suspension_has_each_c1333p1_effect
    ⟨.law, true, true, true, true⟩ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ effect).2 id

example : ¬ OriginalUndeterminedSuspensionEffectByCanon1334p2
    ⟨.law, true, true, true, false⟩ .orderPowerActs :=
  canon1334p2_1983_proposal_alone_has_no_constituted_penalty_effects
    ⟨.law, true, true, true, false⟩ .orderPowerActs (by decide)

-- c.1334 §2 (2021): law-only prospective authority and all actual scope.
example : MayConstituteUndeterminedAutomaticSuspensionByCanon1334p2
    ⟨.law, true, true, true, false⟩ :=
  canon1334p2_2021_law_may_establish_unrestricted_automatic_suspension
    ⟨.law, true, true, true, false⟩ rfl rfl rfl rfl

example : ¬ MayConstituteUndeterminedAutomaticSuspensionByCanon1334p2
    ⟨.law, true, false, true, true⟩ :=
  fun qualifies => Bool.noConfusion qualifies.2.2.1

example : ¬ MayConstituteUndeterminedAutomaticSuspensionByCanon1334p2
    ⟨.law, true, true, false, true⟩ :=
  fun qualifies => Bool.noConfusion qualifies.2.2.2

example (effect : SuspensionEffectByCanon1333p1) (id : Nat) :
    SuspensionEffectSpecifiedByCanon1333p1 UndeterminedAutomaticSuspensionFullScopeByCanon1334p2 effect id :=
  (canon1334p2_2021_unrestricted_automatic_suspension_has_each_c1333p1_effect
    ⟨.law, true, true, true, true⟩ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ effect).2 id

example : ¬ RevisedUndeterminedSuspensionEffectByCanon1334p2
    ⟨.law, true, true, true, false⟩ .exerciseOfficeAttachedRight :=
  fun applies => Bool.noConfusion applies.1.2

-- c.1335 (1983): listed specific acts, necessity and separate request permission.
example : ProhibitionSuspendedByCanon1335p2
    ⟨.placeGovernanceAct, true, true, true, false, true, false, false, false, False⟩ :=
  canon1335_1983_danger_of_death_suspends_prohibition
    ⟨.placeGovernanceAct, true, true, true, false, true, false, false, false, False⟩
    (Or.inr (Or.inr rfl)) rfl rfl rfl

example : ¬ ProhibitionSuspendedByCanon1335p2
    ⟨.receiveSacrament, true, true, true, true, false, true, true, true, False⟩ := by
  apply canon1335_1983_unlisted_act_no_this_suspension
  unfold CensureExceptionActWithinSourceByCanon1335
  decide

example : FaithfulRequestPermittedByCanon1335
    ⟨.celebrateSacrament, true, false, false, true, false, true, false, true, False⟩ :=
  canon1335_1983_faithful_may_request_for_any_just_cause
    ⟨.celebrateSacrament, true, false, false, true, false, true, false, true, False⟩
    (Or.inl rfl) rfl rfl rfl rfl rfl

example : ¬ ProhibitionSuspendedByCanon1335p2
    ⟨.celebrateSacrament, true, false, false, true, false, true, false, true, False⟩ := by
  intro suspended
  rcases suspended.2.2 with emergency | request
  · exact Bool.noConfusion emergency.1
  · exact Bool.noConfusion request.2.2.2.1

example : ProhibitionSuspendedByCanon1335p2
    ⟨.celebrateSacramental, true, false, false, true, false, true, true, true, False⟩ :=
  canon1335_1983_undeclared_automatic_censure_suspends_on_just_request
    ⟨.celebrateSacramental, true, false, false, true, false, true, true, true, False⟩
    (Or.inr (Or.inl rfl)) rfl rfl rfl rfl rfl rfl

-- c.1335 §1 (2021): permission to add even when actual addition is false.
example : ExpiatoryAdditionPermittedByCanon1335p1
    ⟨True, .declaration, .extrajudicialDecree, True, True, False, True, False⟩ :=
  canon1335p1_2021_competent_judgment_permits_expiatory_addition
    ⟨True, .declaration, .extrajudicialDecree, True, True, False, True, False⟩
    trivial trivial (Or.inr rfl) trivial (Or.inr trivial)

example : ExpiatoryAdditionPermittedByCanon1335p1
    ⟨True, .imposition, .judicialProcess, True, True, True, False, False⟩ :=
  canon1335p1_2021_competent_judgment_permits_expiatory_addition
    ⟨True, .imposition, .judicialProcess, True, True, True, False, False⟩
    trivial trivial (Or.inl rfl) trivial (Or.inl trivial)

example : ¬ ExpiatoryAdditionPermittedByCanon1335p1
    ⟨True, .imposition, .otherRoute, True, True, True, False, False⟩ :=
  canon1335p1_2021_other_route_no_this_permission
    ⟨True, .imposition, .otherRoute, True, True, True, False, False⟩ rfl

example : ¬ ExpiatoryAdditionPermittedByCanon1335p1
    ⟨True, .imposition, .judicialProcess, True, True, False, False, True⟩ :=
  canon1335p1_2021_no_necessity_judgment_blocks_this_permission
    ⟨True, .imposition, .judicialProcess, True, True, False, False, True⟩
    (fun none => none.elim id id)

-- c.1335 §2 (2021): same-act necessity and request permission.
example : FaithfulRequestPermittedByCanon1335
    ⟨.placeGovernanceAct, true, false, false, true, false, true, false, true, False⟩ :=
  canon1335p2_2021_faithful_may_request_for_any_just_cause
    ⟨.placeGovernanceAct, true, false, false, true, false, true, false, true, False⟩
    (Or.inr (Or.inr rfl)) rfl rfl rfl rfl rfl

example : ProhibitionSuspendedByCanon1335p2
    ⟨.celebrateSacrament, true, false, false, true, false, true, true, true, False⟩ :=
  canon1335p2_undeclared_latae_censure_suspends_on_just_request
    ⟨.celebrateSacrament, true, false, false, true, false, true, true, true, False⟩
    (Or.inl rfl) rfl rfl rfl rfl rfl rfl

example : ¬ ProhibitionSuspendedByCanon1335p2
    ⟨.celebrateSacrament, true, false, false, true, true, true, true, true, False⟩ := by
  intro suspended
  rcases suspended.2.2 with emergency | request
  · exact Bool.noConfusion emergency.1
  · exact Bool.noConfusion request.2.1

example : ¬ ProhibitionSuspendedByCanon1335p2
    ⟨.unrelatedAct, true, true, true, true, false, true, true, true, False⟩ := by
  apply canon1335p2_2021_unlisted_act_no_this_suspension
  unfold CensureExceptionActWithinSourceByCanon1335
  decide

example : ProhibitionSuspendedByCanon1335p2
    ⟨.placeGovernanceAct, true, false, false, true, false, true, true, false, True⟩ :=
  ⟨Or.inr (Or.inr rfl), rfl, Or.inr ⟨rfl, rfl, rfl, rfl, Or.inr trivial⟩⟩

-- c.1336 §1 (1983): open statutory list, three duration types and offender.
example : OriginalExpiatoryPenaltyMayAffectOffenderByCanon1336p1
    ⟨none, true, .indeterminateTerm, true⟩ :=
  canon1336p1_1983_listed_or_other_law_constituted_penalty_qualifies_catalogue
    ⟨none, true, .indeterminateTerm, true⟩ rfl (Or.inr rfl)

example : OriginalExpiatoryPenaltyMayAffectOffenderByCanon1336p1
    ⟨some .deprivationOfOfficePowerRightOrHonor, false, .fixedTerm, true⟩ :=
  canon1336p1_1983_listed_or_other_law_constituted_penalty_qualifies_catalogue
    ⟨some .deprivationOfOfficePowerRightOrHonor, false, .fixedTerm, true⟩ rfl (Or.inl rfl)

example : ¬ OriginalExpiatoryPenaltyMayAffectOffenderByCanon1336p1
    ⟨none, false, .perpetual, true⟩ :=
  canon1336p1_1983_no_listed_or_law_constituted_kind_no_catalogue_ground _ rfl rfl

example : ¬ OriginalExpiatoryPenaltyMayAffectOffenderByCanon1336p1
    ⟨some .dismissalFromClericalState, false, .perpetual, false⟩ :=
  fun may => Bool.noConfusion may.1

-- c.1336 §1 (2021): the listed descriptor is not a closed universe of penalties.
example : RevisedExpiatoryPenaltyMayAffectOffenderByCanon1336p1
    ⟨none, true, .perpetual, true⟩ :=
  canon1336p1_2021_listed_or_other_law_constituted_penalty_qualifies_catalogue
    ⟨none, true, .perpetual, true⟩ rfl (Or.inr rfl)

example : RevisedExpiatoryPenaltyMayAffectOffenderByCanon1336p1
    ⟨some .ecclesiasticalFine, false, .fixedTerm, true⟩ :=
  canon1336p1_2021_listed_or_other_law_constituted_penalty_qualifies_catalogue
    ⟨some .ecclesiasticalFine, false, .fixedTerm, true⟩ rfl (Or.inl rfl)

example : ¬ RevisedExpiatoryPenaltyMayAffectOffenderByCanon1336p1
    ⟨none, false, .indeterminateTerm, true⟩ :=
  canon1336p1_2021_no_listed_or_law_constituted_kind_no_catalogue_ground _ rfl rfl

example : ¬ RevisedExpiatoryPenaltyMayAffectOffenderByCanon1336p1
    ⟨some .prescribeResidence, false, .fixedTerm, false⟩ :=
  fun may => Bool.noConfusion may.1

-- c.1336 §1 n.1 (1983): both residence modes and specified locations.
example : OriginalResidencePenaltyCatalogueEntryByCanon1336p1i1
    ⟨.prohibitResidence, some (.specifiedPlace 1)⟩ :=
  canon1336p1i1_1983_either_residence_mode_requires_a_specified_location
    ⟨.prohibitResidence, some (.specifiedPlace 1)⟩ (Or.inl rfl) rfl

example : OriginalResidencePenaltyCatalogueEntryByCanon1336p1i1
    ⟨.prescribeResidence, some (.specifiedTerritory 2)⟩ :=
  canon1336p1i1_1983_either_residence_mode_requires_a_specified_location
    ⟨.prescribeResidence, some (.specifiedTerritory 2)⟩ (Or.inr rfl) rfl

example : ¬ OriginalResidencePenaltyCatalogueEntryByCanon1336p1i1
    ⟨.prohibitResidence, none⟩ :=
  canon1336p1i1_1983_no_specified_location_no_this_catalogue_entry _ rfl

-- c.1336 §1 n.2 (1983): distinct objects and purely honorary inclusion.
example : OriginalDeprivationCatalogueEntryByCanon1336p1i2 ⟨.faculty, 4, false⟩ :=
  canon1336p1i2_1983_each_listed_object_is_a_deprivation_catalogue_entry
    ⟨.faculty, 4, false⟩ (by decide)

example : OriginalDeprivationCatalogueEntryByCanon1336p1i2 ⟨.insignia, 6, true⟩ :=
  canon1336p1i2_1983_each_listed_object_is_a_deprivation_catalogue_entry
    ⟨.insignia, 6, true⟩ (by decide)

example : OriginalDeprivationCatalogueEntryByCanon1336p1i2 ⟨.favor, 9, false⟩ :=
  canon1336p1i2_1983_each_listed_object_is_a_deprivation_catalogue_entry
    ⟨.favor, 9, false⟩ (by decide)

example : ¬ OriginalDeprivationCatalogueEntryByCanon1336p1i2 ⟨.unrelated, 6, true⟩ :=
  canon1336p1i2_1983_unrelated_object_no_deprivation_catalogue_entry _ rfl

-- c.1336 §1 n.3 (1983): exact item2 object and geographic coverage.
example : OriginalExerciseProhibitionCoversByCanon1336p1i3
    ⟨⟨.faculty, 1, false⟩, .withinSpecifiedPlace 3⟩ ⟨.faculty, 1, false⟩
      (fun place => place == 3) := by
  exact ⟨⟨by unfold OriginalDeprivationCatalogueEntryByCanon1336p1i2; decide, by decide⟩, rfl, rfl, rfl⟩

example : ¬ OriginalExerciseProhibitionCoversByCanon1336p1i3
    ⟨⟨.faculty, 1, false⟩, .withinSpecifiedPlace 3⟩ ⟨.faculty, 1, false⟩
      (fun place => place == 4) :=
  fun covered => Bool.noConfusion covered.2.2.2

example : OriginalExerciseProhibitionCoversByCanon1336p1i3
    ⟨⟨.faculty, 1, false⟩, .outsideSpecifiedPlace 3⟩ ⟨.faculty, 1, false⟩
      (fun place => place == 4) := by
  exact ⟨⟨by unfold OriginalDeprivationCatalogueEntryByCanon1336p1i2; decide, by decide⟩, rfl, rfl, rfl⟩

example : ¬ OriginalExerciseProhibitionCoversByCanon1336p1i3
    ⟨⟨.faculty, 1, false⟩, .unrestrictedPlace⟩ ⟨.faculty, 2, false⟩
      (fun _ => true) :=
  canon1336p1i3_1983_different_object_no_this_exercise_prohibition _ _ _ (by decide)

example (c : OriginalExerciseProhibitionByCanon1336p1i3)
    (actual : OriginalExpiatoryObjectAtIssueByCanon1336p1i2) (location : Nat → Bool)
    (covered : OriginalExerciseProhibitionCoversByCanon1336p1i3 c actual location) :
    OriginalExerciseProhibitionUnderNullityByCanon1336p1i3 = false :=
  canon1336p1i3_1983_covered_exercise_has_no_nullity_from_this_prohibition c actual location covered

-- c.1336 §1 n.4 (1983): transfer means another office and penal character.
example : OriginalPenalOfficeTransferCatalogueEntryByCanon1336p1i4
    ⟨⟨"source"⟩, ⟨"destination"⟩, true, true⟩ :=
  canon1336p1i4_1983_penal_transfer_to_distinct_office_is_catalogue_entry
    ⟨⟨"source"⟩, ⟨"destination"⟩, true, true⟩ rfl rfl (by decide)

example : ¬ OriginalPenalOfficeTransferCatalogueEntryByCanon1336p1i4
    ⟨⟨"source"⟩, ⟨"source"⟩, true, true⟩ :=
  canon1336p1i4_1983_same_office_no_this_penal_transfer _ rfl

example : ¬ OriginalPenalOfficeTransferCatalogueEntryByCanon1336p1i4
    ⟨⟨"source"⟩, ⟨"destination"⟩, true, false⟩ :=
  fun entry => Bool.noConfusion entry.2.1

-- c.1336 §1 n.5 (1983): dismissal from state differs from office transfer/deprivation.
example : OriginalListedExpiatoryKindByCanon1336.dismissalFromClericalState ∈
    originalExpiatoryKindsByCanon1336 :=
  canon1336p1i5_1983_clerical_dismissal_is_listed

example : OriginalListedExpiatoryKindByCanon1336.dismissalFromClericalState ≠
    .penalTransferToAnotherOffice := by decide

example : OriginalListedExpiatoryKindByCanon1336.dismissalFromClericalState ≠
    .deprivationOfOfficePowerRightOrHonor := by decide

-- c.1336 §2 (1983): historical exact item3 reference, not a generic other-law route.
example : OriginalAutomaticExpiatoryCatalogueGateByCanon1336p2
    ⟨⟨some .prohibitionOfExercise, false, .fixedTerm, true⟩,
      some ⟨⟨.faculty, 1, false⟩, .withinSpecifiedPlace 2⟩⟩ := by
  exact ⟨rfl, ⟨⟨⟨.faculty, 1, false⟩, .withinSpecifiedPlace 2⟩, rfl,
    ⟨by unfold OriginalDeprivationCatalogueEntryByCanon1336p1i2; decide, by decide⟩⟩⟩

example : ¬ OriginalAutomaticExpiatoryCatalogueGateByCanon1336p2
    ⟨⟨some .prohibitionOfExercise, false, .fixedTerm, true⟩, none⟩ :=
  canon1336p2_1983_no_item3_prohibition_no_automatic_catalogue_ground _ rfl

example : ¬ OriginalAutomaticExpiatoryCatalogueGateByCanon1336p2
    ⟨⟨none, true, .perpetual, true⟩,
      some ⟨⟨.faculty, 1, false⟩, .unrestrictedPlace⟩⟩ := by
  intro candidate
  have impossible : (none : Option OriginalListedExpiatoryKindByCanon1336) =
      some .prohibitionOfExercise := candidate.1
  contradiction

-- c.1336 §2 (2021): named order group is distinct from prohibition.
example : Canon1336ParagraphOfPenaltyKind .prescribeResidence = .prescription := rfl
example : Canon1336ParagraphOfPenaltyKind .ecclesiasticalFine = .prescription := rfl
example : Canon1336ParagraphOfPenaltyKind .prohibitResidence ≠ .prescription := by decide

-- c.1336 §2 n.1 (2021): prescribed residence at specified target.
example : RevisedResidencePrescriptionCatalogueEntryByCanon1336p2i1
    ⟨.prescribeResidence, some (.specifiedTerritory 4)⟩ :=
  canon1336p2i1_2021_prescription_to_specified_location_is_catalogue_entry _ rfl rfl

example : ¬ RevisedResidencePrescriptionCatalogueEntryByCanon1336p2i1
    ⟨.prescribeResidence, none⟩ :=
  canon1336p2i1_2021_unspecified_residence_no_this_catalogue_entry _ rfl

example : ¬ RevisedResidencePrescriptionCatalogueEntryByCanon1336p2i1
    ⟨.prohibitResidence, some (.specifiedPlace 2)⟩ := by
  intro entry
  cases entry.1

-- c.1336 §2 n.2 (2021): both payment forms require Church purposes and guidelines.
example : MonetaryOrderCatalogueEntryByCanon1336p2i2 ⟨.monetaryFine, true, true⟩ :=
  canon1336p2i2_2021_monetary_order_for_church_purposes_follows_conference_guidelines
    _ (Or.inl rfl) rfl rfl

example : MonetaryOrderCatalogueEntryByCanon1336p2i2 ⟨.otherSumOfMoney, true, true⟩ :=
  canon1336p2i2_2021_monetary_order_for_church_purposes_follows_conference_guidelines
    _ (Or.inr rfl) rfl rfl

example : ¬ MonetaryOrderCatalogueEntryByCanon1336p2i2 ⟨.monetaryFine, false, true⟩ :=
  canon1336p2i2_2021_missing_purposes_or_guidelines_no_this_order _ (Or.inl (by decide))

example : ¬ MonetaryOrderCatalogueEntryByCanon1336p2i2 ⟨.otherSumOfMoney, true, false⟩ :=
  canon1336p2i2_2021_missing_purposes_or_guidelines_no_this_order _ (Or.inr (by decide))

-- c.1336 §3 (2021): prohibition is a distinct listed paragraph.
example : Canon1336ParagraphOfPenaltyKind .prohibitEcclesiasticalOrReligiousDress = .prohibition := rfl
example : (Canon1336ParagraphOfPenaltyKind .prohibitOfficeOrFunction != .deprivation) = true :=
  canon1336p3_prohibitions_are_distinct_from_deprivations .prohibitOfficeOrFunction rfl

example : Canon1336ParagraphOfPenaltyKind .depriveOfficeOrFunction ≠ .prohibition := by decide

-- c.1336 §3 n.1 (2021): mode and specified location.
example : RevisedResidenceProhibitionCatalogueEntryByCanon1336p3i1
    ⟨.prohibitResidence, some (.specifiedPlace 1)⟩ :=
  canon1336p3i1_2021_prohibition_in_specified_location_is_catalogue_entry _ rfl rfl
example : ¬ RevisedResidenceProhibitionCatalogueEntryByCanon1336p3i1
    ⟨.prohibitResidence, none⟩ :=
  canon1336p3i1_2021_unspecified_residence_no_this_catalogue_entry _ rfl
example : ¬ RevisedResidenceProhibitionCatalogueEntryByCanon1336p3i1
    ⟨.prescribeResidence, some (.specifiedTerritory 2)⟩ := by
  intro entry
  cases entry.1

-- c.1336 §3 n.2 (2021): limited task identity vs whole office and location.
example : RevisedOfficeExerciseProhibitionCoversByCanon1336p3i2
    ⟨.onlyCertainAttachedTasks (fun t => t = .taskAttachedToOffice 2 1),
      .inside (.specifiedTerritory 7)⟩ (.taskAttachedToOffice 2 1)
        (fun loc => loc == .specifiedTerritory 7) :=
  canon1336p3i2_2021_covered_object_and_location_establish_scope _ _ _
    ⟨trivial, rfl⟩ rfl

example : ¬ RevisedOfficeExerciseProhibitionCoversByCanon1336p3i2
    ⟨.onlyCertainAttachedTasks (fun t => t = .taskAttachedToOffice 2 1),
      .inside (.specifiedTerritory 7)⟩ (.taskAttachedToOffice 2 2)
        (fun loc => loc == .specifiedTerritory 7) := by
  intro covered
  have differentTask : RevisedOfficeExerciseTargetByCanon1336p3i2.taskAttachedToOffice 2 2 =
      .taskAttachedToOffice 2 1 := covered.1.2
  contradiction

example : RevisedOfficeExerciseProhibitionCoversByCanon1336p3i2
    ⟨.specifiedOfficesDutiesMinistriesFunctions (fun t => t = .office 2),
      .outside (.specifiedPlace 7)⟩ (.taskAttachedToOffice 2 1)
      (fun loc => loc == .specifiedPlace 8) :=
  canon1336p3i2_2021_covered_object_and_location_establish_scope _ _ _
    ⟨trivial, rfl⟩ rfl

example : ¬ RevisedOfficeExerciseProhibitionCoversByCanon1336p3i2
    ⟨.allOfficesDutiesMinistriesFunctions, .inside (.specifiedPlace 7)⟩ (.ministry 1)
      (fun loc => loc == .specifiedPlace 8) := by
  intro covered
  exact Bool.noConfusion covered.2

-- c.1336 §3 n.3 (2021): order act class and particular selection.
example : RevisedOrderActProhibitionCoversByCanon1336p3i3
    ⟨.orderPower, 1, .particularActs (fun id => id = 1)⟩ :=
  canon1336p3i3_2021_selected_order_act_within_prohibition_scope _ rfl rfl

example : ¬ RevisedOrderActProhibitionCoversByCanon1336p3i3
    ⟨.orderPower, 2, .particularActs (fun id => id = 1)⟩ := by
  intro covered
  have impossible : (2 : Nat) = 1 := covered.2
  contradiction

example : ¬ RevisedOrderActProhibitionCoversByCanon1336p3i3
    ⟨.governancePower, 1, .allActs⟩ :=
  canon1336p3i3_2021_unselected_or_nonorder_act_no_this_scope _ (Or.inl (by decide))

-- c.1336 §3 n.4 (2021): exact governance act, not orders.
example : RevisedGovernanceActProhibitionCoversByCanon1336p3i4
    ⟨.governancePower, 7, .allActs⟩ :=
  canon1336p3i4_2021_selected_governance_act_within_prohibition_scope _ rfl trivial

example : ¬ RevisedGovernanceActProhibitionCoversByCanon1336p3i4
    ⟨.governancePower, 8, .particularActs (fun id => id = 7)⟩ := by
  intro covered
  have impossible : (8 : Nat) = 7 := covered.2
  contradiction

example : ¬ RevisedGovernanceActProhibitionCoversByCanon1336p3i4
    ⟨.orderPower, 7, .allActs⟩ :=
  canon1336p3i4_2021_unselected_or_nongovernance_act_no_this_scope _ (Or.inl (by decide))

-- c.1336 §3 n.5 (2021): source-listed operation and specified object.
example : RevisedRightOrInsigniaProhibitionCoversByCanon1336p3i5
    ⟨fun action => action = .useInsignia 1⟩ (.useInsignia 1) :=
  canon1336p3i5_2021_exact_listed_exercise_or_use_within_prohibition _ _ trivial rfl

example : ¬ RevisedRightOrInsigniaProhibitionCoversByCanon1336p3i5
    ⟨fun action => action = .useInsignia 1⟩ (.useTitle 1) := by
  intro covered
  have impossible : RevisedRightOrInsigniaExerciseByCanon1336p3i5.useTitle 1 =
      .useInsignia 1 := covered.2
  cases impossible

example : RevisedRightOrInsigniaProhibitionCoversByCanon1336p3i5
    ⟨fun action => action = .exercisePrivilege 2⟩ (.exercisePrivilege 2) :=
  canon1336p3i5_2021_exact_listed_exercise_or_use_within_prohibition _ _ trivial rfl

example : ¬ RevisedRightOrInsigniaProhibitionCoversByCanon1336p3i5
    ⟨fun _ => True⟩ (.otherAction 1) :=
  canon1336p3i5_2021_unlisted_or_unspecified_action_no_covered_scope _ _ (Or.inl id)

-- c.1336 §3 n.6 (2021): passive voice, vote entitlement not cast vote.
example : ElectoralOrCollegialProhibitionCoversByCanon1336p3i6
    ⟨.passiveVoice 1, fun target => target = .passiveVoice 1, true, false, false⟩ :=
  canon1336p3i6_2021_listed_voice_or_voting_participation_in_selected_scope _ rfl rfl

example : ElectoralOrCollegialProhibitionCoversByCanon1336p3i6
    ⟨.collegeParticipation 2, fun target => target = .collegeParticipation 2,
      false, true, true⟩ :=
  canon1336p3i6_2021_listed_voice_or_voting_participation_in_selected_scope _ ⟨rfl, rfl⟩ rfl

example : ¬ ElectoralOrCollegialProhibitionCoversByCanon1336p3i6
    ⟨.councilParticipation 2, fun _ => True, false, true, false⟩ := by
  intro covered
  exact Bool.noConfusion covered.1.2

example : ¬ ElectoralOrCollegialProhibitionCoversByCanon1336p3i6
    ⟨.activeVoice 1, fun target => target = .passiveVoice 1, true, false, false⟩ := by
  intro covered
  have impossible : ElectoralOrCollegialTargetByCanon1336p3i6.activeVoice 1 =
      .passiveVoice 1 := covered.2
  cases impossible

-- c.1336 §3 n.7 (2021): wearing specified kind, rather than mere ownership.
example : DressWearingProhibitionCoversByCanon1336p3i7
    ⟨.religiousDress, true, fun kind => kind = .religiousDress⟩ :=
  canon1336p3i7_2021_specified_ecclesiastical_or_religious_wearing_is_covered
    _ (Or.inr rfl) rfl rfl

example : DressWearingProhibitionCoversByCanon1336p3i7 ⟨.ecclesiasticalDress, true, fun _ => True⟩ :=
  canon1336p3i7_2021_specified_ecclesiastical_or_religious_wearing_is_covered
    _ (Or.inl rfl) rfl trivial

example : ¬ DressWearingProhibitionCoversByCanon1336p3i7 ⟨.ecclesiasticalDress, false, fun _ => True⟩ :=
  canon1336p3i7_2021_nonwearing_no_this_prohibition_scope _ (by decide)

example : ¬ DressWearingProhibitionCoversByCanon1336p3i7 ⟨.otherDress, true, fun _ => True⟩ := by
  intro covered
  rcases covered.1 with ecclesiastical | religious
  · cases ecclesiastical
  · cases religious

-- c.1336 §4 (2021): deprivation group only, not exercise prohibition.
example : Canon1336ParagraphOfPenaltyKind .depriveDelegatedGovernancePower = .deprivation := rfl
example : Canon1336ParagraphOfPenaltyKind .prohibitGovernanceAct ≠ .deprivation := by decide
example : Canon1336ParagraphOfPenaltyKind .dismissFromClericalState ≠ .deprivation := by decide

-- c.1336 §4 n.1 (2021): held task and whole office deprivation differ.
example : RevisedOfficeObjectDeprivationCoversByCanon1336p4i1
    ⟨.onlyCertainAttachedTasks (fun t => t = .taskAttachedToDuty 4 1),
      .taskAttachedToDuty 4 1, true⟩ :=
  canon1336p4i1_2021_selected_held_object_within_deprivation_scope _ rfl ⟨trivial, rfl⟩

example : ¬ RevisedOfficeObjectDeprivationCoversByCanon1336p4i1
    ⟨.onlyCertainAttachedTasks (fun t => t = .taskAttachedToDuty 4 1),
      .taskAttachedToDuty 4 2, true⟩ := by
  intro covered
  have impossible : RevisedOfficeExerciseTargetByCanon1336p3i2.taskAttachedToDuty 4 2 =
      .taskAttachedToDuty 4 1 := covered.2.2
  contradiction

example : ¬ RevisedOfficeObjectDeprivationCoversByCanon1336p4i1
    ⟨.allOfficesDutiesMinistriesFunctions, .office 1, false⟩ :=
  canon1336p4i1_2021_unheld_or_unselected_object_no_this_scope _ (Or.inl (by decide))

-- c.1336 §4 n.2 (2021): held faculty, not an actual exercise.
example : FacultyDeprivationCoversByCanon1336p4i2
    ⟨.hearConfessions 1, true, fun faculty => faculty = .hearConfessions 1⟩ :=
  canon1336p4i2_2021_held_specified_confession_or_preaching_faculty_covered _ trivial rfl rfl

example : FacultyDeprivationCoversByCanon1336p4i2
    ⟨.preach 2, true, fun _ => True⟩ :=
  canon1336p4i2_2021_held_specified_confession_or_preaching_faculty_covered _ trivial rfl trivial

example : ¬ FacultyDeprivationCoversByCanon1336p4i2
    ⟨.hearConfessions 1, false, fun _ => True⟩ :=
  canon1336p4i2_2021_unheld_or_unspecified_faculty_no_this_scope _ (Or.inl (by decide))

example : ¬ FacultyDeprivationCoversByCanon1336p4i2
    ⟨.otherFaculty 1, true, fun _ => True⟩ := fun covered => covered.1

-- c.1336 §4 n.3 (2021): delegated governance power only.
example : DelegatedGovernancePowerDeprivationCoversByCanon1336p4i3
    ⟨.delegatedGovernancePower 1, true, fun power => power = .delegatedGovernancePower 1⟩ :=
  canon1336p4i3_2021_held_specified_delegated_power_covered _ trivial rfl rfl

example : ¬ DelegatedGovernancePowerDeprivationCoversByCanon1336p4i3
    ⟨.ordinaryGovernancePower 1, true, fun _ => True⟩ :=
  canon1336p4i3_2021_nondelegated_power_no_this_deprivation_scope _ id

example : ¬ DelegatedGovernancePowerDeprivationCoversByCanon1336p4i3
    ⟨.delegatedGovernancePower 2, true, fun power => power = .delegatedGovernancePower 1⟩ := by
  intro covered
  have impossible : PowerDeprivationTargetByCanon1336p4i3.delegatedGovernancePower 2 =
      .delegatedGovernancePower 1 := covered.2.2
  contradiction

-- c.1336 §4 n.4 (2021): narrow four-object deprivation subset.
example : RevisedRightOrInsigniaDeprivationCoversByCanon1336p4i4
    ⟨⟨.title, 3, true⟩, true, fun object => object.identity = 3 ∧ object.kind = .title⟩ :=
  canon1336p4i4_2021_held_specified_listed_object_deprivation
    _ (Or.inr (Or.inr (Or.inr rfl))) rfl ⟨rfl, rfl⟩

example : ¬ RevisedRightOrInsigniaDeprivationCoversByCanon1336p4i4
    ⟨⟨.favor, 3, false⟩, true, fun _ => True⟩ := by
  intro covered
  rcases covered.1 with right | privilege | insignia | title <;> contradiction

example : ¬ RevisedRightOrInsigniaDeprivationCoversByCanon1336p4i4
    ⟨⟨.right, 1, false⟩, false, fun _ => True⟩ := by
  intro covered
  exact Bool.noConfusion covered.2.1

-- c.1336 §4 n.5 (2021): whole or part and same-penalty c.1350 §1 support.
def c1336RemunerationForBatch004 (extent : RemunerationDeprivationExtentByCanon1336p4i5)
    (ecclesiastical guidelines : Bool) (preserved : Prop) : RemunerationDeprivationByCanon1336p4i5 :=
  ⟨1, true, ecclesiastical, extent, guidelines, True, ⟨"subject"⟩, ⟨"deprivation"⟩,
    ⟨⟨"subject"⟩, ⟨"deprivation"⟩, True, True, .otherThanDismissal,
      fun _ _ => True, fun _ _ _ => preserved⟩⟩

example : RemunerationDeprivationCatalogueGateByCanon1336p4i5
    (c1336RemunerationForBatch004 .entireRemuneration true true True) :=
  canon1336p4i5_2021_held_ecclesiastical_remuneration_guidelines_and_support
    _ rfl rfl rfl (fun _ => ⟨rfl, rfl, rfl, ⟨True.intro, True.intro, by decide⟩, fun _ _ => trivial⟩)

example : ¬ RemunerationDeprivationCatalogueGateByCanon1336p4i5
    (c1336RemunerationForBatch004 (.specifiedPart 2) true true False) :=
  canon1336p4i5_2021_cleric_lacking_necessary_sustenance_no_this_gate _ trivial
    (fun review => review.2.2.2.2 0 True.intro)

example : ¬ RemunerationDeprivationCatalogueGateByCanon1336p4i5
    (c1336RemunerationForBatch004 (.specifiedPart 2) true false True) := by
  intro gate
  exact Bool.noConfusion gate.2.2.1

example : ¬ RemunerationDeprivationCatalogueGateByCanon1336p4i5
    (c1336RemunerationForBatch004 .entireRemuneration false true True) := by
  intro gate
  exact Bool.noConfusion gate.2.1

example : ¬ RemunerationDeprivationCatalogueGateByCanon1336p4i5
    { c1336RemunerationForBatch004 .entireRemuneration true true True with proposedPenalty := ⟨"other"⟩ } := by
  intro gate
  have mismatch : ("deprivation" : String) = "other" :=
    congrArg CanonLaw.Ontology.EventId.key (gate.2.2.2 True.intro).2.1
  contradiction

-- c.1336 §5 (2021): dismissal classification separate.
example : Canon1336ParagraphOfPenaltyKind .dismissFromClericalState = .clericalDismissal :=
  canon1336p5_dismissal_is_its_own_penalty_classification

example : Canon1336ParagraphOfPenaltyKind .depriveOfficeOrFunction ≠ .clericalDismissal := by decide

-- c.1337 §1 (1983): all clerics vs secular clerics, independent religious status.
example : TargetCoveredByResidencePenaltyByCanon1337p1 .prohibitResidence
    ⟨.otherCleric, false⟩ false :=
  canon1337p1_1983_residence_prohibition_covers_cleric_and_religious _ false (Or.inl (by decide))

example : TargetCoveredByResidencePenaltyByCanon1337p1 .prohibitResidence
    ⟨.nonCleric, true⟩ false :=
  canon1337p1_1983_residence_prohibition_covers_cleric_and_religious _ false (Or.inr rfl)

example : ¬ TargetCoveredByResidencePenaltyByCanon1337p1 .prescribeResidence
    ⟨.nonCleric, true⟩ false :=
  canon1337p1_1983_residence_prescription_for_religious_needs_constitutional_scope _ (by decide) false rfl

example : OriginalResidencePenaltyPersonalAndLocationScopeByCanon1337p1
    ⟨.prescribeResidence, some (.specifiedTerritory 3)⟩ ⟨.nonCleric, true⟩ true :=
  canon1337p1_1983_specified_residence_and_personal_scope_qualify _ _ _ rfl (Or.inr ⟨rfl, rfl⟩)

example : ¬ TargetCoveredByResidencePenaltyByCanon1337p1 .prohibitResidence
    ⟨.nonCleric, false⟩ false :=
  canon1337p1_residence_penalty_excludes_noncleric_nonreligious .prohibitResidence

-- c.1337 §1 (2021): specified territory and distinct subject branches.
example : RevisedResidencePenaltyPersonalAndLocationScopeByCanon1337p1
    ⟨.prohibitResidence, some (.specifiedTerritory 8)⟩ ⟨.otherCleric, false⟩ false :=
  canon1337p1_2021_specified_residence_and_personal_scope_qualify _ _ _ rfl (Or.inl (by decide))

example : RevisedResidencePenaltyPersonalAndLocationScopeByCanon1337p1
    ⟨.prescribeResidence, some (.specifiedTerritory 9)⟩ ⟨.nonCleric, true⟩ true :=
  canon1337p1_2021_specified_residence_and_personal_scope_qualify _ _ _ rfl (Or.inr ⟨rfl, rfl⟩)

example : ¬ RevisedResidencePenaltyPersonalAndLocationScopeByCanon1337p1
    ⟨.prescribeResidence, none⟩ ⟨.secularCleric, false⟩ false :=
  fun covered => Bool.noConfusion covered.1

example : ¬ TargetCoveredByResidencePenaltyByCanon1337p1
    .prescribeResidence ⟨.otherCleric, false⟩ true := by
  intro covered
  have religious : (⟨.otherCleric, false⟩ : ResidencePenaltyTargetByCanon1337p1).isReligious = true :=
    canon1337p1_2021_nonsecular_target_prescription_needs_religious_constitution_scope _ (by decide) covered
  contradiction

-- c.1337 §2 (1983): same location consent or exact designated destination.
example : ResidencePrescriptionPermittedByCanon1337p2
    ⟨some (.specifiedPlace 1), true, some (.specifiedPlace 1), none, none,
      false, false, false, false⟩ :=
  canon1337p2_1983_local_consent_or_designated_house_permits_prescription _ rfl (Or.inl ⟨rfl, rfl⟩)

example : ResidencePrescriptionPermittedByCanon1337p2
    ⟨some (.specifiedTerritory 1), false, none, some 4, some 4,
      true, false, true, true⟩ :=
  canon1337p2_1983_local_consent_or_designated_house_permits_prescription _ rfl
    (Or.inr ⟨rfl, rfl, rfl, Or.inr rfl, rfl⟩)

example : ¬ ResidencePrescriptionPermittedByCanon1337p2
    ⟨some (.specifiedPlace 1), true, some (.specifiedPlace 2), some 4, some 5,
      true, true, false, true⟩ := by
  intro permitted
  rcases permitted.2 with consent | house
  · have locations : (some (.specifiedPlace 2) : Option ResidencePenaltyLocationByCanon1336) =
      some (.specifiedPlace 1) := consent.2
    contradiction
  · have houses : (some 4 : Option Nat) = some 5 := house.2.1
    contradiction

example : ¬ ResidencePrescriptionPermittedByCanon1337p2
    ⟨some (.specifiedPlace 1), false, none, some 4, some 4,
      true, true, false, false⟩ := by
  intro permitted
  rcases permitted.2 with consent | house
  · exact Bool.noConfusion consent.1
  · exact Bool.noConfusion house.2.2.2.2

end ComprehensiveSemantic.Worker3
