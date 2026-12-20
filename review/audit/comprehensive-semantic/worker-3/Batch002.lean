import CanonLaw.Stage4.PenalLaw

namespace ComprehensiveSemantic.Worker3
open CanonLaw.Stage4.PenalLaw

-- c.1323 heading (2021): either listed ground is enough to exclude this gate.
example (a : OffenseAssessment) (g : Canon1323ExemptionGrounds)
    (age : ExemptFromPenaltyByCanon1323 g.age) :
    ¬ PunishableAfterCanon1323Review a g := by
  intro h
  exact h.2 (Or.inl age)
example (a : OffenseAssessment) (g : Canon1323ExemptionGrounds)
    (ignorance : IgnoranceExemptionByCanon1323i2 g.ignorance) :
    ¬ PunishableAfterCanon1323Review a g := by
  intro h
  exact h.2 (Or.inr (Or.inl ignorance))

-- c.1323 item 1 (1983): exact completed-year boundary.
example : ExemptFromPenaltyByCanon1323 ⟨15⟩ := by
  simp [ExemptFromPenaltyByCanon1323, UnderSixteenByCanon1323]
example : ¬ ExemptFromPenaltyByCanon1323 ⟨16⟩ := by
  simp [ExemptFromPenaltyByCanon1323, UnderSixteenByCanon1323]

-- c.1323 item 1 (2021): strict under-sixteen test.
example : ExemptFromPenaltyByCanon1323 ⟨15⟩ := by
  simp [ExemptFromPenaltyByCanon1323, UnderSixteenByCanon1323]
example : ¬ ExemptFromPenaltyByCanon1323 ⟨16⟩ := by
  simp [ExemptFromPenaltyByCanon1323, UnderSixteenByCanon1323]
example : ¬ ExemptFromPenaltyByCanon1323 ⟨17⟩ := by
  simp [ExemptFromPenaltyByCanon1323, UnderSixteenByCanon1323]

-- c.1323 item 2 (1983): ignorance, inadvertence and error share no-fault requirement.
example : IgnoranceExemptionByCanon1323i2 ⟨true, false, false, true⟩ := by
  simp [IgnoranceExemptionByCanon1323i2]
example : IgnoranceExemptionByCanon1323i2 ⟨false, true, false, true⟩ := by
  simp [IgnoranceExemptionByCanon1323i2]
example : IgnoranceExemptionByCanon1323i2 ⟨false, false, true, true⟩ := by
  simp [IgnoranceExemptionByCanon1323i2]
example : ¬ IgnoranceExemptionByCanon1323i2 ⟨false, false, true, false⟩ := by
  simp [IgnoranceExemptionByCanon1323i2]
example : ¬ IgnoranceExemptionByCanon1323i2 ⟨false, false, false, true⟩ := by
  simp [IgnoranceExemptionByCanon1323i2]

-- c.1323 item 2 (2021): the three alternatives and common fault bar.
example : IgnoranceExemptionByCanon1323i2 ⟨false, true, false, true⟩ := by
  simp [IgnoranceExemptionByCanon1323i2]
example : IgnoranceExemptionByCanon1323i2 ⟨false, false, true, true⟩ := by
  simp [IgnoranceExemptionByCanon1323i2]
example : ¬ IgnoranceExemptionByCanon1323i2 ⟨true, false, false, false⟩ := by
  simp [IgnoranceExemptionByCanon1323i2]
example : ¬ IgnoranceExemptionByCanon1323i2 ⟨false, true, false, false⟩ := by
  simp [IgnoranceExemptionByCanon1323i2]

-- c.1323 item 3 (1983): physical force and either chance-occurence inability.
example : ForceOrFortuitousExemptionByCanon1323i3 ⟨true, false, false, false⟩ := by
  simp [ForceOrFortuitousExemptionByCanon1323i3]
example : ForceOrFortuitousExemptionByCanon1323i3 ⟨false, true, true, false⟩ := by
  simp [ForceOrFortuitousExemptionByCanon1323i3]
example : ForceOrFortuitousExemptionByCanon1323i3 ⟨false, true, false, true⟩ := by
  simp [ForceOrFortuitousExemptionByCanon1323i3]
example : ¬ ForceOrFortuitousExemptionByCanon1323i3 ⟨false, true, false, false⟩ := by
  simp [ForceOrFortuitousExemptionByCanon1323i3]
example : ¬ ForceOrFortuitousExemptionByCanon1323i3 ⟨false, false, true, true⟩ := by
  simp [ForceOrFortuitousExemptionByCanon1323i3]

-- c.1323 item 3 (2021): causal force, unavoidable foreseen event, unrelated event.
example : ForceOrFortuitousExemptionByCanon1323i3
    { actedUnderPhysicalForce := true, actedDueToFortuitousEvent := false,
      couldNotForeseeEvent := false, couldNotAvoidAfterForeseeing := false } := by
  simp [ForceOrFortuitousExemptionByCanon1323i3]
example : ForceOrFortuitousExemptionByCanon1323i3
    { actedUnderPhysicalForce := false, actedDueToFortuitousEvent := true,
      couldNotForeseeEvent := false, couldNotAvoidAfterForeseeing := true } := by
  simp [ForceOrFortuitousExemptionByCanon1323i3]
example : ¬ ForceOrFortuitousExemptionByCanon1323i3
    { actedUnderPhysicalForce := false, actedDueToFortuitousEvent := false,
      couldNotForeseeEvent := true, couldNotAvoidAfterForeseeing := false } := by
  simp [ForceOrFortuitousExemptionByCanon1323i3]

-- c.1323 item 4 (1983 normalized witness): each pressure route and each exclusion.
example : NecessityExemptionByCanon1323i4 ⟨false, true, false, false, false, false⟩ := by
  simp [NecessityExemptionByCanon1323i4, QualifyingPressureByCanon1323i4]
example : NecessityExemptionByCanon1323i4 ⟨false, false, true, false, false, false⟩ := by
  simp [NecessityExemptionByCanon1323i4, QualifyingPressureByCanon1323i4]
example : NecessityExemptionByCanon1323i4 ⟨false, false, false, true, false, false⟩ := by
  simp [NecessityExemptionByCanon1323i4, QualifyingPressureByCanon1323i4]
example : ¬ NecessityExemptionByCanon1323i4 ⟨false, true, false, false, true, false⟩ := by
  simp [NecessityExemptionByCanon1323i4, QualifyingPressureByCanon1323i4]
example : ¬ NecessityExemptionByCanon1323i4 ⟨false, true, false, false, false, true⟩ := by
  simp [NecessityExemptionByCanon1323i4, QualifyingPressureByCanon1323i4]
example : ¬ NecessityExemptionByCanon1323i4 ⟨false, false, false, false, false, false⟩ := by
  simp [NecessityExemptionByCanon1323i4, QualifyingPressureByCanon1323i4]

-- c.1323 item 4 (2021): pressure in each qualified form and two independent blockers.
example : NecessityExemptionByCanon1323i4 ⟨true, false, false, false, false, false⟩ := by
  simp [NecessityExemptionByCanon1323i4, QualifyingPressureByCanon1323i4]
example : NecessityExemptionByCanon1323i4 ⟨false, true, false, false, false, false⟩ := by
  simp [NecessityExemptionByCanon1323i4, QualifyingPressureByCanon1323i4]
example : NecessityExemptionByCanon1323i4 ⟨false, false, false, true, false, false⟩ := by
  simp [NecessityExemptionByCanon1323i4, QualifyingPressureByCanon1323i4]
example : ¬ NecessityExemptionByCanon1323i4 ⟨false, false, true, false, true, false⟩ := by
  simp [NecessityExemptionByCanon1323i4, QualifyingPressureByCanon1323i4]
example : ¬ NecessityExemptionByCanon1323i4 ⟨false, false, true, false, false, true⟩ := by
  simp [NecessityExemptionByCanon1323i4, QualifyingPressureByCanon1323i4]

-- c.1323 item 5 (1983): lawful self/other defense, unjust aggression, moderation.
example : DefenseExemptionByCanon1323i5 ⟨true, false, true, true⟩ := by
  simp [DefenseExemptionByCanon1323i5]
example : DefenseExemptionByCanon1323i5 ⟨false, true, true, true⟩ := by
  simp [DefenseExemptionByCanon1323i5]
example : ¬ DefenseExemptionByCanon1323i5 ⟨false, false, true, true⟩ := by
  simp [DefenseExemptionByCanon1323i5]
example : ¬ DefenseExemptionByCanon1323i5 ⟨true, false, false, true⟩ := by
  simp [DefenseExemptionByCanon1323i5]
example : ¬ DefenseExemptionByCanon1323i5 ⟨false, true, true, false⟩ := by
  simp [DefenseExemptionByCanon1323i5]

-- c.1323 item 5 (2021): defense of another is not excluded, distinct from excessive defense.
example : DefenseExemptionByCanon1323i5 ⟨false, true, true, true⟩ := by
  simp [DefenseExemptionByCanon1323i5]
example : ¬ DefenseExemptionByCanon1323i5 ⟨false, true, true, false⟩ :=
  canon1323i5_excessive_defense_is_outside_this_exemption _ rfl
example : ¬ DefenseExemptionByCanon1323i5 ⟨false, false, true, true⟩ := by
  simp [DefenseExemptionByCanon1323i5]

-- c.1323 item 6 (1983): original reference conditions stay version-specific.
example : OriginalLackOfReasonExemptionByCanon1323i6 ⟨true, false, false⟩ := by
  simp [OriginalLackOfReasonExemptionByCanon1323i6]
example : ¬ OriginalLackOfReasonExemptionByCanon1323i6 ⟨true, true, false⟩ := by
  simp [OriginalLackOfReasonExemptionByCanon1323i6]
example : ¬ OriginalLackOfReasonExemptionByCanon1323i6 ⟨true, false, true⟩ := by
  simp [OriginalLackOfReasonExemptionByCanon1323i6]
example : ¬ OriginalLackOfReasonExemptionByCanon1323i6 ⟨false, false, false⟩ := by
  simp [OriginalLackOfReasonExemptionByCanon1323i6]
example (a : OffenseAssessment) (g : Canon1323OriginalExemptionGrounds)
    (h : OriginalLackOfReasonExemptionByCanon1323i6 g.lackOfReason) :
    ¬ PunishableAfterOriginalCanon1323Review a g := by
  intro p
  exact p.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

-- c.1323 item 6 (2021): revised specified restrictions independently.
example : ExemptForLackOfReasonByCanon1323i6 ⟨true, false, false⟩ := by
  simp [ExemptForLackOfReasonByCanon1323i6]
example : ¬ ExemptForLackOfReasonByCanon1323i6 ⟨true, true, false⟩ := by
  simp [ExemptForLackOfReasonByCanon1323i6]
example : ¬ ExemptForLackOfReasonByCanon1323i6 ⟨true, false, true⟩ :=
  canon1323i6_revised_canon1326p1i4_restriction_blocks_lack_of_reason_ground _ rfl
example : ¬ ExemptForLackOfReasonByCanon1323i6 ⟨false, false, false⟩ := by
  simp [ExemptForLackOfReasonByCanon1323i6]

-- c.1323 item 7 (1983): belief rather than actual circumstance.
example : ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7 ⟨true, true⟩ := by
  simp [ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7]
example : ¬ ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7 ⟨true, false⟩ := by
  simp [ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7]
example : ¬ ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7 ⟨false, true⟩ := by
  simp [ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7]

-- c.1323 item 7 (2021): cited-circumstance belief and fault qualification.
example : ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7 ⟨true, true⟩ := by
  simp [ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7]
example : ¬ ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7 ⟨false, true⟩ := by
  simp [ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7]
example : ¬ ExemptByInculpableMistakeAboutCircumstancesByCanon1323i7 ⟨true, false⟩ :=
  canon1323i7_culpable_mistake_does_not_meet_exemption _ rfl

-- c.1324 §1 heading (1983): bare circumstances cannot create a directive.
example (c : MitigationResponseByCanon1324p1) (notCommitted : ¬ c.delictCommitted) :
    ¬ MitigationDirectiveByCanon1324 .original1983 c :=
  canon1324p1_no_committed_delict_no_mitigation_directive _ c notCommitted
example (c : MitigationResponseByCanon1324p1) (notPrescribed : ¬ c.penaltyPrescribedByLawOrPrecept) :
    ¬ MitigationDirectiveByCanon1324 .original1983 c :=
  canon1324p1_no_prescribed_penalty_no_mitigation_directive _ c notPrescribed
example (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted) (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (ground : ListedMitigationGroundByCanon1324 c .original1983) (tempered : c.prescribedPenaltyTempered) :
    MitigationDirectiveCompliedWithByCanon1324 .original1983 c :=
  ⟨.fromListedGround committed prescribed ground, Or.inl tempered⟩
example (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted) (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (ground : ListedMitigationGroundByCanon1324 c .original1983) (substituted : c.penanceSubstitutedForPrescribedPenalty) :
    MitigationDirectiveCompliedWithByCanon1324 .original1983 c :=
  ⟨.fromListedGround committed prescribed ground, Or.inr substituted⟩

-- c.1324 §1 heading (2021): committed delict and prescribed penalty condition actual response.
example (c : MitigationResponseByCanon1324p1) (notCommitted : ¬ c.delictCommitted) :
    ¬ MitigationDirectiveByCanon1324 .revised2021 c :=
  canon1324p1_no_committed_delict_no_mitigation_directive _ _ notCommitted
example (c : MitigationResponseByCanon1324p1) (notPrescribed : ¬ c.penaltyPrescribedByLawOrPrecept) :
    ¬ MitigationDirectiveByCanon1324 .revised2021 c :=
  canon1324p1_no_prescribed_penalty_no_mitigation_directive _ _ notPrescribed
example (c : MitigationResponseByCanon1324p1)
    (noTempering : ¬ c.prescribedPenaltyTempered)
    (noSubstitution : ¬ c.penanceSubstitutedForPrescribedPenalty) :
    ¬ MitigationDirectiveCompliedWithByCanon1324 .revised2021 c := by
  intro h
  exact h.2.elim noTempering noSubstitution

-- c.1324 §1 item 1 (1983): impairment grounded directive requires committed offense.
example (c : MitigationResponseByCanon1324p1) (committed : c.delictCommitted)
    (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (imperfect : c.facts.imperfectUseOfReason = true) :
    MitigationDirectiveByCanon1324 .original1983 c :=
  canon1324p1i1_1983_imperfect_reason_creates_directive c committed prescribed imperfect
example (f : MitigatingFactsByCanon1324p1) (notImperfect : f.imperfectUseOfReason = false) :
    ¬ MitigatesByCanon1324p1i1 f := by
  simp [MitigatesByCanon1324p1i1, notImperfect]

-- c.1324 §1 item 1 (2021): partial reason is a ground with supplied offense prerequisites.
example (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted) (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (imperfect : c.facts.imperfectUseOfReason = true) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  canon1324p1i1_2021_imperfect_reason_creates_directive c committed prescribed imperfect
example (c : MitigationResponseByCanon1324p1) (noDelict : ¬ c.delictCommitted) :
    ¬ MitigationDirectiveByCanon1324 .revised2021 c :=
  canon1324p1_no_committed_delict_no_mitigation_directive _ _ noDelict

-- c.1324 §1 item 2 (1983): causal loss of reason and original-specific supplied restriction.
example (f : MitigatingFactsByCanon1324p1)
    (noIntoxicationLoss : f.reasonAbsentDueToIntoxication = false)
    (noOtherLoss : f.reasonAbsentDueToSimilarMentalDisturbance = false) :
    ¬ OriginalMitigatesByCanon1324p1i2 f := by
  simp [OriginalMitigatesByCanon1324p1i2, CulpableReasonLossByCanon1324p1i2,
    noIntoxicationLoss, noOtherLoss]
example (f : MitigatingFactsByCanon1324p1)
    (loss : f.reasonAbsentDueToIntoxication = true)
    (culpable : f.causingDisturbanceCulpable = true)
    (noOriginalRestriction : f.originalCanon1325RestrictsMitigation = false)
    (_revisedRestriction : f.revisedCanon1326p1i4RestrictsMitigation = true) :
    OriginalMitigatesByCanon1324p1i2 f :=
  ⟨⟨Or.inl loss, culpable⟩, noOriginalRestriction⟩
example (f : MitigatingFactsByCanon1324p1)
    (originalRestriction : f.originalCanon1325RestrictsMitigation = true) :
    ¬ OriginalMitigatesByCanon1324p1i2 f := by
  simp [OriginalMitigatesByCanon1324p1i2, originalRestriction]

-- c.1324 §1 item 2 (2021): similar-disturbance cause, culpability and revised restriction.
example (f : MitigatingFactsByCanon1324p1)
    (loss : f.reasonAbsentDueToSimilarMentalDisturbance = true)
    (culpable : f.causingDisturbanceCulpable = true)
    (noRevisedRestriction : f.revisedCanon1326p1i4RestrictsMitigation = false)
    (_originalRestriction : f.originalCanon1325RestrictsMitigation = true) :
    MitigatesByCanon1324p1i2 f :=
  ⟨⟨Or.inr loss, culpable⟩, noRevisedRestriction⟩
example (f : MitigatingFactsByCanon1324p1) (notCulpable : f.causingDisturbanceCulpable = false) :
    ¬ MitigatesByCanon1324p1i2 f := by
  simp [MitigatesByCanon1324p1i2, CulpableReasonLossByCanon1324p1i2, notCulpable]
example (f : MitigatingFactsByCanon1324p1)
    (restriction : f.revisedCanon1326p1i4RestrictsMitigation = true) :
    ¬ MitigatesByCanon1324p1i2 f := by
  simp [MitigatesByCanon1324p1i2, restriction]

-- c.1324 §1 item 3 (1983): grave passion cause and both voluntary exclusions.
example (f : MitigatingFactsByCanon1324p1)
    (cause : f.actedFromGraveHeatOfPassion = true)
    (qualified : f.passionDidNotPrecedeAndHinderAllDeliberationAndConsent = true)
    (notExcited : f.passionVoluntarilyExcited = false)
    (notNourished : f.passionVoluntarilyNourished = false) :
    MitigatesByCanon1324p1i3 f :=
  ⟨cause, qualified, notExcited, notNourished⟩
example (f : MitigatingFactsByCanon1324p1)
    (voluntary : f.passionVoluntarilyExcited = true) :
    ¬ MitigatesByCanon1324p1i3 f :=
  canon1324p1i3_voluntarily_excited_passion_is_excluded f voluntary
example (f : MitigatingFactsByCanon1324p1)
    (qualifierFails : f.passionDidNotPrecedeAndHinderAllDeliberationAndConsent = false) :
    ¬ MitigatesByCanon1324p1i3 f := by
  simp [MitigatesByCanon1324p1i3, qualifierFails]

-- c.1324 §1 item 3 (2021): both voluntary restrictions, actual causal pressure.
example (f : MitigatingFactsByCanon1324p1)
    (voluntary : f.passionVoluntarilyNourished = true) :
    ¬ MitigatesByCanon1324p1i3 f :=
  canon1324p1i3_voluntarily_nourished_passion_is_excluded f voluntary
example (f : MitigatingFactsByCanon1324p1)
    (voluntary : f.passionVoluntarilyExcited = true) :
    ¬ MitigatesByCanon1324p1i3 f :=
  canon1324p1i3_voluntarily_excited_passion_is_excluded f voluntary
example (f : MitigatingFactsByCanon1324p1)
    (noCause : f.actedFromGraveHeatOfPassion = false) :
    ¬ MitigatesByCanon1324p1i3 f := by
  simp [MitigatesByCanon1324p1i3, noCause]

-- c.1324 §1 item 4 (1983): closed-open minor age band.
example : ¬ MinorMitigatingCircumstanceByCanon1324p1i4 ⟨15⟩ := by
  simp [MinorMitigatingCircumstanceByCanon1324p1i4]
example : MinorMitigatingCircumstanceByCanon1324p1i4 ⟨16⟩ := by
  simp [MinorMitigatingCircumstanceByCanon1324p1i4]
example : MinorMitigatingCircumstanceByCanon1324p1i4 ⟨17⟩ := by
  simp [MinorMitigatingCircumstanceByCanon1324p1i4]
example : ¬ MinorMitigatingCircumstanceByCanon1324p1i4 ⟨18⟩ := by
  simp [MinorMitigatingCircumstanceByCanon1324p1i4]

-- c.1324 §1 item 4 (2021): same numeric band and heading prerequisites.
example : MinorMitigatingCircumstanceByCanon1324p1i4 ⟨16⟩ := by
  simp [MinorMitigatingCircumstanceByCanon1324p1i4]
example : ¬ MinorMitigatingCircumstanceByCanon1324p1i4 ⟨18⟩ := by
  simp [MinorMitigatingCircumstanceByCanon1324p1i4]
example (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted) (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (minor : 16 ≤ c.completedAge ∧ c.completedAge < 18) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  canon1324p1i4_2021_minor_over_sixteen_creates_directive c committed prescribed minor

-- c.1324 §1 item 5 (1983): pressure and positive exclusion conditions.
example (f : MitigatingFactsByCanon1324p1)
    (pressure : f.pressureFacts.actedUnderRelativelyGraveFear = true)
    (evil : f.pressureFacts.actIntrinsicallyEvil = true) :
    MitigatesByCanon1324p1i5 f :=
  ⟨Or.inr (Or.inl pressure), Or.inl evil⟩
example (f : MitigatingFactsByCanon1324p1)
    (pressure : f.pressureFacts.actedOutOfGraveInconvenience = true)
    (harm : f.pressureFacts.actTendsToHarmSouls = true) :
    MitigatesByCanon1324p1i5 f :=
  ⟨Or.inr (Or.inr (Or.inr pressure)), Or.inr harm⟩
example (f : MitigatingFactsByCanon1324p1)
    (notEvil : f.pressureFacts.actIntrinsicallyEvil = false)
    (noHarm : f.pressureFacts.actTendsToHarmSouls = false) :
    ¬ MitigatesByCanon1324p1i5 f :=
  canon1324p1i5_without_intrinsic_evil_or_soul_harm_is_not_this_ground f notEvil noHarm

-- c.1324 §1 item 5 (2021): either positive excluded act and qualified pressure.
example (f : MitigatingFactsByCanon1324p1)
    (necessity : f.pressureFacts.actedOutOfNecessity = true)
    (harm : f.pressureFacts.actTendsToHarmSouls = true) :
    MitigatesByCanon1324p1i5 f :=
  ⟨Or.inr (Or.inr (Or.inl necessity)), Or.inr harm⟩
example (f : MitigatingFactsByCanon1324p1)
    (noPressure : ¬ QualifyingPressureByCanon1323i4 f.pressureFacts) :
    ¬ MitigatesByCanon1324p1i5 f := by
  intro h
  exact noPressure h.1
example (f : MitigatingFactsByCanon1324p1)
    (notEvil : f.pressureFacts.actIntrinsicallyEvil = false)
    (noHarm : f.pressureFacts.actTendsToHarmSouls = false) :
    ¬ MitigatesByCanon1324p1i5 f :=
  canon1324p1i5_without_intrinsic_evil_or_soul_harm_is_not_this_ground f notEvil noHarm

-- c.1324 §1 item 6 (1983): defense purpose does not establish due moderation.
example (f : MitigatingFactsByCanon1324p1)
    (other : f.defenseFacts.actedForLawfulDefenseOfAnother = true)
    (aggressor : f.defenseFacts.againstUnjustAggressor = true)
    (excessive : f.defenseFacts.dueModerationObserved = false) :
    MitigatesByCanon1324p1i6 f :=
  ⟨Or.inr other, aggressor, excessive⟩
example (f : MitigatingFactsByCanon1324p1)
    (moderate : f.defenseFacts.dueModerationObserved = true) :
    ¬ MitigatesByCanon1324p1i6 f := by
  simp [MitigatesByCanon1324p1i6, moderate]
example (f : MitigatingFactsByCanon1324p1)
    (notUnjust : f.defenseFacts.againstUnjustAggressor = false) :
    ¬ MitigatesByCanon1324p1i6 f := by
  simp [MitigatesByCanon1324p1i6, notUnjust]

-- c.1324 §1 item 6 (2021): either defensive purpose and excessive act.
example (f : MitigatingFactsByCanon1324p1)
    (self : f.defenseFacts.actedForLawfulSelfDefense = true)
    (aggressor : f.defenseFacts.againstUnjustAggressor = true)
    (excessive : f.defenseFacts.dueModerationObserved = false) :
    MitigatesByCanon1324p1i6 f :=
  ⟨Or.inl self, aggressor, excessive⟩
example (f : MitigatingFactsByCanon1324p1)
    (noSelf : f.defenseFacts.actedForLawfulSelfDefense = false)
    (noOther : f.defenseFacts.actedForLawfulDefenseOfAnother = false) :
    ¬ MitigatesByCanon1324p1i6 f := by
  simp [MitigatesByCanon1324p1i6, noSelf, noOther]

-- c.1324 §1 item 7 (1983): same target and independent grave/unjust qualifiers.
example (f : MitigatingFactsByCanon1324p1)
    (target : f.actedAgainstProvoker = true)
    (grave : f.provocationGrave = true)
    (unjust : f.provocationUnjust = true) :
    MitigatesByCanon1324p1i7 f := ⟨target, grave, unjust⟩
example (f : MitigatingFactsByCanon1324p1)
    (other : f.actedAgainstProvoker = false) :
    ¬ MitigatesByCanon1324p1i7 f := by
  simp [MitigatesByCanon1324p1i7, other]
example (f : MitigatingFactsByCanon1324p1)
    (slight : f.provocationGrave = false) :
    ¬ MitigatesByCanon1324p1i7 f := by
  simp [MitigatesByCanon1324p1i7, slight]

-- c.1324 §1 item 7 (2021): qualifying provocation, same target.
example (f : MitigatingFactsByCanon1324p1)
    (target : f.actedAgainstProvoker = true)
    (grave : f.provocationGrave = true)
    (just : f.provocationUnjust = false) :
    ¬ MitigatesByCanon1324p1i7 f := by
  simp [MitigatesByCanon1324p1i7, just]
example (f : MitigatingFactsByCanon1324p1)
    (other : f.actedAgainstProvoker = false)
    (grave : f.provocationGrave = true)
    (unjust : f.provocationUnjust = true) :
    ¬ MitigatesByCanon1324p1i7 f := by
  simp [MitigatesByCanon1324p1i7, other]

-- c.1324 §1 item 8 (1983): specifically items 4 or 5, plus own fault.
example (f : MitigatingFactsByCanon1324p1)
    (belief : f.erroneousBeliefAboutCircumstanceUnderCanon1323Item4Or5 = true)
    (fault : f.errorWasCulpable = true) :
    MitigatesByCanon1324p1i8 f := ⟨belief, fault⟩
example (f : MitigatingFactsByCanon1324p1)
    (other : f.erroneousBeliefAboutCircumstanceUnderCanon1323Item4Or5 = false) :
    ¬ MitigatesByCanon1324p1i8 f := by
  simp [MitigatesByCanon1324p1i8, other]
example (f : MitigatingFactsByCanon1324p1)
    (faultless : f.errorWasCulpable = false) :
    ¬ MitigatesByCanon1324p1i8 f :=
  canon1324p1i8_faultless_error_does_not_fit_the_culpable_error_ground f faultless

-- c.1324 §1 item 8 (2021): no qualifying referenced belief or no culpability blocks.
example (f : MitigatingFactsByCanon1324p1)
    (other : f.erroneousBeliefAboutCircumstanceUnderCanon1323Item4Or5 = false)
    (fault : f.errorWasCulpable = true) :
    ¬ MitigatesByCanon1324p1i8 f := by
  simp [MitigatesByCanon1324p1i8, other]
example (f : MitigatingFactsByCanon1324p1)
    (belief : f.erroneousBeliefAboutCircumstanceUnderCanon1323Item4Or5 = true)
    (fault : f.errorWasCulpable = true) :
    MitigatesByCanon1324p1i8 f := ⟨belief, fault⟩

-- c.1324 §1 item 9 (1983): sanction attachment ignorance without fault.
example (f : MitigatingFactsByCanon1324p1)
    (ignorance : f.ignoranceOfPenaltyAttachedToLawOrPrecept = true)
    (faultless : f.ignoranceWasWithoutFault = true) :
    MitigatesByCanon1324p1i9 f := ⟨ignorance, faultless⟩
example (f : MitigatingFactsByCanon1324p1) (fault : f.ignoranceWasWithoutFault = false) :
    ¬ MitigatesByCanon1324p1i9 f :=
  canon1324p1i9_faulty_ignorance_does_not_fit_the_unavoidable_ignorance_ground f fault
example (f : MitigatingFactsByCanon1324p1)
    (knows : f.ignoranceOfPenaltyAttachedToLawOrPrecept = false) :
    ¬ MitigatesByCanon1324p1i9 f := by
  simp [MitigatesByCanon1324p1i9, knows]

-- c.1324 §1 item 9 (2021): bare no-fault judgment cannot supply ignorance.
example (f : MitigatingFactsByCanon1324p1)
    (knows : f.ignoranceOfPenaltyAttachedToLawOrPrecept = false)
    (faultless : f.ignoranceWasWithoutFault = true) :
    ¬ MitigatesByCanon1324p1i9 f := by
  simp [MitigatesByCanon1324p1i9, knows]
example (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted) (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (ground : MitigatesByCanon1324p1i9 c.facts) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  canon1324p1i9_2021_inculpable_penalty_ignorance_creates_directive c committed prescribed ground

-- c.1324 §1 item 10 (1983): incomplete and nevertheless grave.
example (f : MitigatingFactsByCanon1324p1)
    (partialImputation : f.imputabilityLessThanFull = true)
    (grave : f.imputabilityRemainsGrave = true) :
    MitigatesByCanon1324p1i10 f := ⟨partialImputation, grave⟩
example (f : MitigatingFactsByCanon1324p1) (nonGrave : f.imputabilityRemainsGrave = false) :
    ¬ MitigatesByCanon1324p1i10 f := by
  simp [MitigatesByCanon1324p1i10, nonGrave]
example (f : MitigatingFactsByCanon1324p1) (full : f.imputabilityLessThanFull = false) :
    ¬ MitigatesByCanon1324p1i10 f := by
  simp [MitigatesByCanon1324p1i10, full]

-- c.1324 §1 item 10 (2021): direct separate antecedents and revised directive gate.
example (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted) (prescribed : c.penaltyPrescribedByLawOrPrecept)
    (partialImputation : c.facts.imputabilityLessThanFull = true)
    (grave : c.facts.imputabilityRemainsGrave = true) :
    MitigationDirectiveByCanon1324 .revised2021 c :=
  canon1324p1i10_2021_grave_incomplete_imputability_creates_directive c committed prescribed
    ⟨partialImputation, grave⟩
example (f : MitigatingFactsByCanon1324p1) (nonGrave : f.imputabilityRemainsGrave = false) :
    ¬ MitigatesByCanon1324p1i10 f :=
  canon1324p1i10_non_grave_imputability_is_not_this_partial_imputability_ground f nonGrave

-- c.1324 §2 (1983): permission even when neither discretionary action is taken.
example : OtherMitigationPermissionByCanon1324p2 ⟨True, True, True, True, False, False⟩ :=
  .reducedGravity ⟨True.intro, True.intro, True.intro, True.intro⟩
example : JudgeMayApplyOtherMitigationByCanon1324p2 ⟨True, True, True, True, False, False⟩ :=
  ⟨True.intro, True.intro, True.intro, True.intro⟩
example (c : OtherMitigationByCanon1324p2) (noAuthority : ¬ c.judgeCompetentInThisCase) :
    ¬ OtherMitigationPermissionByCanon1324p2 c := by
  intro h
  cases h with
  | reducedGravity conditions => exact noAuthority conditions.1

-- c.1324 §2 (2021): qualified judge may leave both actual response flags false.
example : OtherMitigationPermissionByCanon1324p2 ⟨True, True, True, True, False, False⟩ :=
  canon1324p2_2021_other_gravity_reducing_circumstance_permits_judge _
    True.intro True.intro True.intro True.intro
example (c : OtherMitigationByCanon1324p2)
    (noGround : ¬ c.otherCircumstanceDiminishesOffenseGravity) :
    ¬ OtherMitigationPermissionByCanon1324p2 c := by
  intro h
  cases h with
  | reducedGravity conditions => exact noGround conditions.2.2.2

-- c.1324 §3 (1983): qualifying circumstance positively excludes automatic binding.
example (c : MitigationResponseByCanon1324p1)
    (committed : c.delictCommitted)
    (ground : ListedMitigationGroundByCanon1324 c .original1983) :
    OriginalLataeExclusionGroundByCanon1324p3 c .lataeSententiae :=
  canon1324p3_1983_listed_mitigation_precludes_automatic_binding c _ rfl committed ground
example (c : MitigationResponseByCanon1324p1) :
    ¬ OriginalLataeExclusionGroundByCanon1324p3 c .ferendaeSententiae := by
  simp [OriginalLataeExclusionGroundByCanon1324p3]
example (c : MitigationResponseByCanon1324p1)
    (noGround : ¬ ListedMitigationGroundByCanon1324 c .original1983) :
    ¬ OriginalLataeExclusionGroundByCanon1324p3 c .lataeSententiae := by
  simp [OriginalLataeExclusionGroundByCanon1324p3, noGround]

-- c.1324 §3 (2021): exclusion separate from named optional-response purpose and actual exercise.
example (mit : MitigationResponseByCanon1324p1) (committed : mit.delictCommitted)
    (ground : ListedMitigationGroundByCanon1324 mit .revised2021) :
    RevisedLataeExclusionGroundByCanon1324p3 ⟨mit, .lataeSententiae, False, False, False, False⟩ :=
  ⟨rfl, committed, ground⟩
example (mit : MitigationResponseByCanon1324p1) (committed : mit.delictCommitted)
    (ground : ListedMitigationGroundByCanon1324 mit .revised2021) :
    MilderPenaltyOrPenancePermittedByCanon1324p3
      ⟨mit, .lataeSententiae, False, True, False, False⟩ :=
  ⟨⟨rfl, committed, ground⟩, Or.inr True.intro⟩
example (mit : MitigationResponseByCanon1324p1) (committed : mit.delictCommitted)
    (ground : ListedMitigationGroundByCanon1324 mit .revised2021) :
    MilderPenaltyOrPenancePermittedByCanon1324p3
      ⟨mit, .lataeSententiae, True, False, False, False⟩ :=
  ⟨⟨rfl, committed, ground⟩, Or.inl True.intro⟩
example (mit : MitigationResponseByCanon1324p1) :
    ¬ MilderPenaltyOrPenancePermittedByCanon1324p3
      ⟨mit, .lataeSententiae, False, False, False, False⟩ := by
  intro h
  exact h.2.elim id id

-- c.1325 (1983): each specified circumstance screened independently.
example : MayCountUnderOriginalCanon1325 (.ignorance ⟨false, false, false⟩) ∧
    ¬ MayCountUnderOriginalCanon1325 (.passion false true) := by
  simp [MayCountUnderOriginalCanon1325, IgnoranceConsideredUnder1323or1324ByCanon1325]
example : ¬ MayCountUnderOriginalCanon1325 (.disturbance false true) := by
  simp [MayCountUnderOriginalCanon1325]
example : ¬ MayCountUnderOriginalCanon1325 (.disturbance true false) := by
  simp [MayCountUnderOriginalCanon1325]
example : ¬ MayCountUnderOriginalCanon1325 (.passion true false) := by
  simp [MayCountUnderOriginalCanon1325]
example : ¬ MayCountUnderOriginalCanon1325 (.ignorance ⟨false, true, false⟩) := by
  simp [MayCountUnderOriginalCanon1325, IgnoranceConsideredUnder1323or1324ByCanon1325]

-- c.1325 (2021): any one disqualifying quality suffices.
example : ¬ IgnoranceConsideredUnder1323or1324ByCanon1325 ⟨true, false, false⟩ := by
  simp [IgnoranceConsideredUnder1323or1324ByCanon1325]
example : ¬ IgnoranceConsideredUnder1323or1324ByCanon1325 ⟨false, true, false⟩ := by
  simp [IgnoranceConsideredUnder1323or1324ByCanon1325]
example : ¬ IgnoranceConsideredUnder1323or1324ByCanon1325 ⟨false, false, true⟩ := by
  simp [IgnoranceConsideredUnder1323or1324ByCanon1325]
example : IgnoranceConsideredUnder1323or1324ByCanon1325 ⟨false, false, false⟩ := by
  simp [IgnoranceConsideredUnder1323or1324ByCanon1325]

-- c.1326 §1 heading (1983): permission scoped to competent judge and penalty case.
example (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (ground : OriginalAggravatingGroundByCanon1326p1 c) :
    OriginalMayIncreasePenaltyByCanon1326p1 c :=
  canon1326p1_1983_any_original_ground_permits_aggravation c context ground
example (c : AggravatingFactsByCanon1326p1)
    (noJudge : ¬ c.judgeCompetentForPenalty) :
    ¬ OriginalMayIncreasePenaltyByCanon1326p1 c := by
  apply canon1326p1_1983_no_context_no_aggravation_permission
  intro h
  exact noJudge h.1
example (c : AggravatingFactsByCanon1326p1)
    (noPrescribed : ¬ c.prescribedPenaltyEstablished) :
    ¬ OriginalMayIncreasePenaltyByCanon1326p1 c := by
  apply canon1326p1_1983_no_context_no_aggravation_permission
  intro h
  exact noPrescribed h.2.2

-- c.1326 §1 heading (2021): local duty and separate reviewed increased selection.
example (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (ground : AggravatingCircumstanceByCanon1326p1 c) :
    RevisedMustIncreasePenaltyByCanon1326p1 c :=
  canon1326p1_2021_listed_ground_creates_aggravation_duty c context ground
example (c : AggravatingFactsByCanon1326p1) (noContext : ¬ AggravationContextByCanon1326p1 c) :
    ¬ RevisedMustIncreasePenaltyByCanon1326p1 c :=
  canon1326p1_2021_no_context_no_aggravation_duty c noContext
example (s : AggravatedPenaltySelectionByCanon1326p1)
    (noIncrease : ¬ s.selectedPenaltyReviewedMoreSevereThanPrescribed) :
    ¬ AggravatedSelectionCompliesByCanon1326p1 s :=
  canon1326p1_2021_unincreased_selection_fails_duty_compliance s noIncrease

-- c.1326 §1 item 1 (1983): conviction or declaration and prudent inference.
example (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (afterDeclaration : c.continuesOffendingAfterPenaltyDeclaration = true)
    (badWill : c.persistentBadWillPrudentlyInferable = true) :
    OriginalMayIncreasePenaltyByCanon1326p1 c :=
  canon1326p1_1983_first_ground_permits_aggravation c context (Or.inr afterDeclaration) badWill
example (c : AggravatingFactsByCanon1326p1)
    (afterConviction : c.continuesOffendingAfterConviction = true)
    (badWill : c.persistentBadWillPrudentlyInferable = true) :
    PersistentOffendingGroundByCanon1326p1i1 c :=
  ⟨Or.inl afterConviction, badWill⟩
example (c : AggravatingFactsByCanon1326p1)
    (noPrudentInference : c.persistentBadWillPrudentlyInferable = false) :
    ¬ PersistentOffendingGroundByCanon1326p1i1 c := by
  simp [PersistentOffendingGroundByCanon1326p1i1, noPrudentInference]
example (c : AggravatingFactsByCanon1326p1)
    (noConvictionContinuation : c.continuesOffendingAfterConviction = false)
    (noDeclarationContinuation : c.continuesOffendingAfterPenaltyDeclaration = false) :
    ¬ PersistentOffendingGroundByCanon1326p1i1 c := by
  simp [PersistentOffendingGroundByCanon1326p1i1, noConvictionContinuation, noDeclarationContinuation]

-- c.1326 §1 item 1 (2021): either subsequent offending route.
example (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (continued : c.continuesOffendingAfterConviction = true)
    (badWill : c.persistentBadWillPrudentlyInferable = true) :
    RevisedMustIncreasePenaltyByCanon1326p1 c :=
  canon1326p1i1_2021_persistent_bad_will_requires_aggravation c context (Or.inl continued) badWill
example (c : AggravatingFactsByCanon1326p1)
    (continued : c.continuesOffendingAfterPenaltyDeclaration = true)
    (badWill : c.persistentBadWillPrudentlyInferable = true) :
    PersistentOffendingGroundByCanon1326p1i1 c :=
  ⟨Or.inr continued, badWill⟩
example (c : AggravatingFactsByCanon1326p1)
    (noBadWillInference : c.persistentBadWillPrudentlyInferable = false) :
    ¬ PersistentOffendingGroundByCanon1326p1i1 c := by
  simp [PersistentOffendingGroundByCanon1326p1i1, noBadWillInference]

-- c.1326 §1 item 2 (1983): dignity or either form of abuse.
example (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (authority : c.abusedAuthorityToCommitOffense = true) :
    OriginalMayIncreasePenaltyByCanon1326p1 c :=
  canon1326p1_1983_dignity_or_office_abuse_permits_aggravation c context (Or.inr (Or.inl authority))
example (c : AggravatingFactsByCanon1326p1) (dignity : c.holdsDignity = true) :
    DignityOrAbuseGroundByCanon1326p1i2 c := Or.inl dignity
example (c : AggravatingFactsByCanon1326p1)
    (noDignity : c.holdsDignity = false)
    (noAuthority : c.abusedAuthorityToCommitOffense = false)
    (noOffice : c.abusedOfficeToCommitOffense = false) :
    ¬ DignityOrAbuseGroundByCanon1326p1i2 c := by
  simp [DignityOrAbuseGroundByCanon1326p1i2, noDignity, noAuthority, noOffice]

-- c.1326 §1 item 2 (2021): office and authority separately support duty.
example (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (office : c.abusedOfficeToCommitOffense = true) :
    RevisedMustIncreasePenaltyByCanon1326p1 c :=
  canon1326p1i2_2021_dignity_or_office_abuse_requires_aggravation c context (Or.inr (Or.inr office))
example (c : AggravatingFactsByCanon1326p1) (authority : c.abusedAuthorityToCommitOffense = true) :
    DignityOrAbuseGroundByCanon1326p1i2 c := Or.inr (Or.inl authority)

-- c.1326 §1 item 3 (1983): penalty for culpable offense, foresight of event, omitted precautions.
example (c : AggravatingFactsByCanon1326p1)
    (context : AggravationContextByCanon1326p1 c)
    (prescribed : c.penaltyEstablishedForCulpableOffense = true)
    (foreseen : c.eventForeseen = true)
    (omitted : c.omittedAvoidancePrecautionsAnyDiligentPersonWouldTake = true) :
    OriginalMayIncreasePenaltyByCanon1326p1 c :=
  canon1326p1_1983_foreseen_culpable_result_and_omitted_precautions_permit_aggravation
    c context prescribed foreseen omitted
example (c : AggravatingFactsByCanon1326p1) (noCulpablePenalty : c.penaltyEstablishedForCulpableOffense = false) :
    ¬ ForeseenCulpableOffenseGroundByCanon1326p1i3 c := by
  simp [ForeseenCulpableOffenseGroundByCanon1326p1i3, noCulpablePenalty]
example (c : AggravatingFactsByCanon1326p1) (notForeseen : c.eventForeseen = false) :
    ¬ ForeseenCulpableOffenseGroundByCanon1326p1i3 c := by
  simp [ForeseenCulpableOffenseGroundByCanon1326p1i3, notForeseen]

end ComprehensiveSemantic.Worker3
