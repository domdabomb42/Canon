import Std

/-! Source-specific conditional models for religious-member dismissal, cc.694–703.
The propositions expose clause conditions as explicit inputs; they do not decide
factual proof, imputability, proper-law content, or an individual case. -/
namespace CanonLaw.Stage4.ReligiousDismissal

inductive C694ConfirmationAuthority
  | holySee
  | bishopOfPrincipalSee
  | other
  deriving DecidableEq

inductive C694Ground where
  | notoriousDefection | marriage | absence
  deriving DecidableEq

inductive C694DeclarationReading where
  | atLeastOneEstablishedGround | allEstablishedGrounds
  deriving DecidableEq

structure C694Case where
  memberOfInstitute : Prop
  notoriouslyDefectedFromCatholicFaith : Prop
  contractedMarriage : Prop
  attemptedMarriage : Prop
  attemptedMarriageOnlyCivilly : Prop
  absentIllegitimatelyFromReligiousHouseAccordingToCanon665p2 : Prop
  continuousAbsenceCompletedMonths : Nat
  sameMemberCurrentlyUnlocatable : Prop
  sameMemberUnlocatableThroughoutRequiredContinuousPeriod : Prop
  absenceCaseWithinNonretroactiveScopeFrom10April2019 : Prop
  competentSuperiorConductsDiligentSearchesForMember : Prop
  competentSuperiorDocumentsSearchesAndContactAttemptsVerifiably : Prop
  searchesResultInMemberRemainingUnlocatable : Prop
  competentSuperiorWithOwnCouncilIssuesUnlocatabilityDeclarationEstablishingDayAQuo : Prop
  completedMonthsSinceEstablishedUnlocatabilityDayAQuo : Nat
  memberHeldDismissedIpsoFacto : Prop
  declarationOfFactIssuedByMajorSuperiorWithOwnCouncil : Prop
  proofsCollectedBeforeDeclaration : Prop
  declarationIssuedWithoutDelay : Prop
  declarationForJuridicalEstablishmentOfDismissal : Prop
  declarationIdentifier : Nat
  declaredGround : C694Ground → Prop
  juridicallyEstablishedGroundForDeclaration : Nat → C694Ground → Prop
  confirmationGrantedForDeclaration : Nat → Prop
  instituteOfDiocesanRight : Prop
  confirmingAuthorityForDeclaration : Nat → C694ConfirmationAuthority

/-- The official Dicastery circular of 8 September 2019, nn.2, 4--7,
requires actual illegitimate absence AND unlocatability, the established
day a quo of the latter, the uninterrupted period, and non-retroactivity.
The factual assessment of unlocatability and date reckoning is supplied. -/
def C694AbsenceTimingBy2019Circular (c : C694Case) : Prop :=
  c.absenceCaseWithinNonretroactiveScopeFrom10April2019 ∧
  c.competentSuperiorWithOwnCouncilIssuesUnlocatabilityDeclarationEstablishingDayAQuo ∧
  12 ≤ c.completedMonthsSinceEstablishedUnlocatabilityDayAQuo

def C694AbsenceGround (c : C694Case) : Prop :=
  c.absentIllegitimatelyFromReligiousHouseAccordingToCanon665p2 ∧
    12 ≤ c.continuousAbsenceCompletedMonths ∧
    c.sameMemberUnlocatableThroughoutRequiredContinuousPeriod ∧ C694AbsenceTimingBy2019Circular c

/-- Documentary search and the first declaration are independent from
a completed twelve-month dismissal ground. Failure to perform them
does not make an unlocatable absentee's case disappear. -/
def C694SearchAndUnlocatabilityDeclarationBy2019Circular (c : C694Case) : Prop :=
  c.memberOfInstitute ∧ c.absentIllegitimatelyFromReligiousHouseAccordingToCanon665p2 ∧
  c.sameMemberCurrentlyUnlocatable ∧ c.absenceCaseWithinNonretroactiveScopeFrom10April2019 →
    c.competentSuperiorConductsDiligentSearchesForMember ∧
    c.competentSuperiorDocumentsSearchesAndContactAttemptsVerifiably ∧
    (c.searchesResultInMemberRemainingUnlocatable →
      c.competentSuperiorWithOwnCouncilIssuesUnlocatabilityDeclarationEstablishingDayAQuo)

def C694MarriageGround (c : C694Case) : Prop :=
  c.contractedMarriage ∨ c.attemptedMarriage ∨ c.attemptedMarriageOnlyCivilly

def C694AutomaticGround (c : C694Case) : Prop :=
  c.notoriouslyDefectedFromCatholicFaith ∨ C694MarriageGround c ∨ C694AbsenceGround c

def C694AutomaticDismissalBy2019Witness (c : C694Case) : Prop :=
  c.memberOfInstitute ∧ C694AutomaticGround c → c.memberHeldDismissedIpsoFacto

theorem canon694_three_ground_2019_witness_requires_ipso_facto_dismissal_status
    (c : C694Case) (h : C694AutomaticDismissalBy2019Witness c)
    (member : c.memberOfInstitute) (ground : C694AutomaticGround c) :
    c.memberHeldDismissedIpsoFacto :=
  h ⟨member, ground⟩

theorem canon694p1i1_notorious_defection_is_a_dismissal_ground
    (c : C694Case) (defection : c.notoriouslyDefectedFromCatholicFaith) :
    C694AutomaticGround c :=
  Or.inl defection

theorem canon694p1i2_attempted_or_contracted_marriage_is_a_dismissal_ground
    (c : C694Case) (marriage : C694MarriageGround c) : C694AutomaticGround c :=
  Or.inr (Or.inl marriage)

theorem canon694p1i3_absence_ground_has_twelve_continuous_month_threshold
    (c : C694Case) (absence : c.absentIllegitimatelyFromReligiousHouseAccordingToCanon665p2)
    (months : 12 ≤ c.continuousAbsenceCompletedMonths)
    (unlocatability : c.sameMemberUnlocatableThroughoutRequiredContinuousPeriod)
    (timing : C694AbsenceTimingBy2019Circular c) :
    C694AutomaticGround c :=
  Or.inr (Or.inr ⟨absence, months, unlocatability, timing⟩)

def C694GroundApplies (c : C694Case) (ground : C694Ground) : Prop :=
  match ground with
  | .notoriousDefection => c.notoriouslyDefectedFromCatholicFaith
  | .marriage => C694MarriageGround c
  | .absence => C694AbsenceGround c

/-- Each case refers to one identified dismissal declaration. Ground
coverage concerns this same document, and juridical establishment and
confirmation are matched by its identity, not a separate proceeding. -/
def C694Case.declarationIssuedUnderAbsenceGround (c : C694Case) : Prop :=
  c.declarationOfFactIssuedByMajorSuperiorWithOwnCouncil ∧ c.declaredGround .absence

def C694Case.declarationJuridicallyEstablishedUnderAbsenceGround (c : C694Case) : Prop :=
  c.juridicallyEstablishedGroundForDeclaration c.declarationIdentifier .absence

def C694Case.declarationActuallyConfirmed (c : C694Case) : Prop :=
  c.confirmationGrantedForDeclaration c.declarationIdentifier

def C694Case.declarationConfirmingAuthority (c : C694Case) : C694ConfirmationAuthority :=
  c.confirmingAuthorityForDeclaration c.declarationIdentifier

def C694ActualDeclaredGroundsCoherent (c : C694Case) : Prop :=
  (∃ ground, c.declaredGround ground) ∧
    (∀ ground, c.declaredGround ground → C694GroundApplies c ground)

def C694Declaration (c : C694Case) : Prop :=
  c.memberOfInstitute ∧ C694AutomaticGround c →
    c.declarationOfFactIssuedByMajorSuperiorWithOwnCouncil ∧
    c.proofsCollectedBeforeDeclaration ∧ c.declarationIssuedWithoutDelay ∧
    c.declarationForJuridicalEstablishmentOfDismissal ∧ C694ActualDeclaredGroundsCoherent c

theorem canon694p2_declaration_includes_superior_council_and_collected_proofs
    (c : C694Case) (h : C694Declaration c)
    (member : c.memberOfInstitute) (ground : C694AutomaticGround c) :
    c.declarationOfFactIssuedByMajorSuperiorWithOwnCouncil ∧
      c.proofsCollectedBeforeDeclaration ∧ c.declarationIssuedWithoutDelay ∧
      c.declarationForJuridicalEstablishmentOfDismissal :=
  let result := h ⟨member, ground⟩
  ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1⟩

theorem canon694p2_absence_only_fact_declaration_identifies_absence_ground
    (c : C694Case) (h : C694Declaration c) (member : c.memberOfInstitute)
    (absence : C694AbsenceGround c) (notDefection : ¬ c.notoriouslyDefectedFromCatholicFaith)
    (notMarriage : ¬ C694MarriageGround c) : c.declarationIssuedUnderAbsenceGround := by
  have result := h ⟨member, Or.inr (Or.inr absence)⟩
  obtain ⟨ground, declared⟩ := result.2.2.2.2.1
  have applies := result.2.2.2.2.2 ground declared
  refine ⟨result.1, ?_⟩
  cases ground with
  | notoriousDefection => exact False.elim (notDefection applies)
  | marriage => exact False.elim (notMarriage applies)
  | absence => exact declared

def C694p3ConfirmationCompetence (c : C694Case) : Prop :=
  (¬ c.instituteOfDiocesanRight ∧ c.declarationConfirmingAuthority = .holySee) ∨
    (c.instituteOfDiocesanRight ∧ c.declarationConfirmingAuthority = .bishopOfPrincipalSee)

def C694p3Confirmation (c : C694Case) : Prop :=
  c.memberOfInstitute ∧ C694AbsenceGround c ∧
    (c.declarationIssuedUnderAbsenceGround ∨ c.declarationJuridicallyEstablishedUnderAbsenceGround) →
    c.declarationIssuedUnderAbsenceGround ∧ c.declarationActuallyConfirmed ∧ C694p3ConfirmationCompetence c

theorem canon694p3_confirmation_route_depends_on_institute_right
    (c : C694Case) (h : C694p3Confirmation c) (member : c.memberOfInstitute)
    (absence : C694AbsenceGround c) (issued : c.declarationIssuedUnderAbsenceGround) :
    c.declarationActuallyConfirmed ∧ C694p3ConfirmationCompetence c :=
  (h ⟨member, absence, Or.inl issued⟩).2

theorem canon694p3_juridical_establishment_under_absence_ground_requires_issued_confirmed_declaration
    (c : C694Case) (h : C694p3Confirmation c) (member : c.memberOfInstitute)
    (absence : C694AbsenceGround c) (established : c.declarationJuridicallyEstablishedUnderAbsenceGround) :
    c.declarationIssuedUnderAbsenceGround ∧ c.declarationActuallyConfirmed ∧ C694p3ConfirmationCompetence c :=
  h ⟨member, absence, Or.inr established⟩

/-- Conditional readings of concurrent grounds. Both use confirmation
only for a declaration that actually includes item 3 or asserts juridical
establishment on that same ground. The disputed point is whether an
otherwise qualifying independently sufficient declared ground can discharge
the declaration duty while item 3 also factually applies. -/
def C694ConcurrentDeclarationByReading (c : C694Case) (reading : C694DeclarationReading) : Prop :=
  C694Declaration c ∧ C694p3Confirmation c ∧
    match reading with
    | .atLeastOneEstablishedGround => True
    | .allEstablishedGrounds =>
      c.memberOfInstitute → ∀ ground, C694GroundApplies c ground → c.declaredGround ground

theorem canon694p2_all_ground_reading_includes_established_absence
    (c : C694Case) (h : C694ConcurrentDeclarationByReading c .allEstablishedGrounds)
    (member : c.memberOfInstitute) (absence : C694AbsenceGround c) :
    c.declarationIssuedUnderAbsenceGround :=
  ⟨(h.1 ⟨member, Or.inr (Or.inr absence)⟩).1, h.2.2 member .absence absence⟩

theorem canon694p3_same_declaration_confirmation_under_either_reading
    (c : C694Case) (reading : C694DeclarationReading) (h : C694ConcurrentDeclarationByReading c reading)
    (member : c.memberOfInstitute) (absence : C694AbsenceGround c)
    (issued : c.declarationIssuedUnderAbsenceGround) :
    c.confirmationGrantedForDeclaration c.declarationIdentifier ∧ C694p3ConfirmationCompetence c :=
  (h.2.1 ⟨member, absence, Or.inl issued⟩).2

theorem canon694_circular_requires_search_and_first_declaration
    (c : C694Case) (h : C694SearchAndUnlocatabilityDeclarationBy2019Circular c)
    (member : c.memberOfInstitute) (absence : c.absentIllegitimatelyFromReligiousHouseAccordingToCanon665p2)
    (unlocatable : c.sameMemberCurrentlyUnlocatable)
    (nonretroactive : c.absenceCaseWithinNonretroactiveScopeFrom10April2019)
    (negative : c.searchesResultInMemberRemainingUnlocatable) :
    c.competentSuperiorDocumentsSearchesAndContactAttemptsVerifiably ∧
      c.competentSuperiorWithOwnCouncilIssuesUnlocatabilityDeclarationEstablishingDayAQuo :=
  let result := h ⟨member, absence, unlocatable, nonretroactive⟩
  ⟨result.2.1, result.2.2 negative⟩

inductive C695DelictKind
  | canon1395Paragraph2
  | canon1395Paragraph3
  | canon1395OtherParagraph
  | canon1397
  | canon1398Paragraph1
  | canon1398OtherParagraph
  | other
  deriving DecidableEq

structure C695Case (Delict : Type) where
  memberOfInstitute : Prop
  delictOfMemberEstablished : Delict → Prop
  delictKind : Delict → C695DelictKind
  majorSuperiorJudgesDismissalNotAbsolutelyNecessary : Delict → Prop
  majorSuperiorJudgesOtherMeansSufficeForMembersAmendment : Delict → Prop
  majorSuperiorJudgesOtherMeansSufficeForRestorationOfJustice : Delict → Prop
  majorSuperiorJudgesOtherMeansSufficeForRepairOfScandal : Delict → Prop
  memberRequiredToBeDismissedUnderCanon695p1 : Prop

/-- Source-specific classification of the delicts cited by the 2022 text.
Actual classification, evidence and penal interpretation remain supplied. -/
def C695CitedDelict (kind : C695DelictKind) : Prop :=
  kind ≠ .other

def C695ExceptionEligibleDelict (kind : C695DelictKind) : Prop :=
  kind = .canon1395Paragraph2 ∨ kind = .canon1395Paragraph3 ∨ kind = .canon1398Paragraph1

def C695NarrowException {Delict : Type} (c : C695Case Delict) (delict : Delict) : Prop :=
  C695ExceptionEligibleDelict (c.delictKind delict) ∧
    c.majorSuperiorJudgesDismissalNotAbsolutelyNecessary delict ∧
    c.majorSuperiorJudgesOtherMeansSufficeForMembersAmendment delict ∧
    c.majorSuperiorJudgesOtherMeansSufficeForRestorationOfJustice delict ∧
    c.majorSuperiorJudgesOtherMeansSufficeForRepairOfScandal delict

/-- One independently qualifying delict without the narrow exception is enough
for this source-specific mandatory ground. An exception to another delict
cannot eliminate it. -/
def C695MandatoryDismissal {Delict : Type} (c : C695Case Delict) : Prop :=
  ∃ delict, c.delictOfMemberEstablished delict ∧ C695CitedDelict (c.delictKind delict) ∧
    ¬ C695NarrowException c delict

def C695DismissalDutyByCanon695p1 {Delict : Type} (c : C695Case Delict) : Prop :=
  c.memberOfInstitute ∧ C695MandatoryDismissal c → c.memberRequiredToBeDismissedUnderCanon695p1

theorem canon695p1_mandatory_grounds_and_narrow_exception_are_separate
    {Delict : Type} (c : C695Case Delict) (delict : Delict)
    (established : c.delictOfMemberEstablished delict) (cited : C695CitedDelict (c.delictKind delict))
    (noException : ¬ C695NarrowException c delict) :
    C695MandatoryDismissal c :=
  ⟨delict, established, cited, noException⟩

theorem canon695p1_narrow_exception_requires_all_three_aims_and_nonnecessity
    {Delict : Type} (c : C695Case Delict) (delict : Delict) (h : C695NarrowException c delict) :
    c.majorSuperiorJudgesDismissalNotAbsolutelyNecessary delict ∧
      c.majorSuperiorJudgesOtherMeansSufficeForMembersAmendment delict ∧
      c.majorSuperiorJudgesOtherMeansSufficeForRestorationOfJustice delict ∧
      c.majorSuperiorJudgesOtherMeansSufficeForRepairOfScandal delict :=
  h.2

theorem canon695p1_established_unexcepted_cited_delict_creates_dismissal_duty
    {Delict : Type} (c : C695Case Delict) (h : C695DismissalDutyByCanon695p1 c)
    (member : c.memberOfInstitute) (ground : C695MandatoryDismissal c) :
    c.memberRequiredToBeDismissedUnderCanon695p1 :=
  h ⟨member, ground⟩

structure C695DefenseProceeding (Act Response : Type) where
  memberCaseUnderCanon695p1ForDismissal : Prop
  majorSuperiorCollectedProofsRegardingFacts : Prop
  majorSuperiorCollectedProofsRegardingImputability : Prop
  majorSuperiorCommunicatesAccusationToMemberAfterProofCollection : Prop
  majorSuperiorCommunicatesProofsToMemberAfterProofCollection : Prop
  memberGivenOpportunityToDefendBeforeTransmission : Prop
  packetOfActsAndResponsesTransmittedToSupremeModerator : Prop
  actOfProceeding : Act → Prop
  majorSuperiorSignedAct : Act → Prop
  notarySignedAct : Act → Prop
  actIncludedInSameTransmittedPacket : Act → Prop
  responseOfMember : Response → Prop
  responseRecordedInWriting : Response → Prop
  sameMemberSignedResponse : Response → Prop
  responseIncludedInSameTransmittedPacket : Response → Prop

def C695DefenseProcess {Act Response : Type} (p : C695DefenseProceeding Act Response) : Prop :=
  p.memberCaseUnderCanon695p1ForDismissal →
    p.majorSuperiorCollectedProofsRegardingFacts ∧
    p.majorSuperiorCollectedProofsRegardingImputability ∧
    p.majorSuperiorCommunicatesAccusationToMemberAfterProofCollection ∧
    p.majorSuperiorCommunicatesProofsToMemberAfterProofCollection ∧
    p.memberGivenOpportunityToDefendBeforeTransmission ∧
    p.packetOfActsAndResponsesTransmittedToSupremeModerator ∧
    (∀ act, p.actOfProceeding act → p.majorSuperiorSignedAct act ∧ p.notarySignedAct act ∧
      p.actIncludedInSameTransmittedPacket act) ∧
    (∀ response, p.responseOfMember response → p.responseRecordedInWriting response ∧
      p.sameMemberSignedResponse response ∧ p.responseIncludedInSameTransmittedPacket response)

theorem canon695p2_process_preserves_imputability_defense_and_record_sequence
    {Act Response : Type} (p : C695DefenseProceeding Act Response) (h : C695DefenseProcess p)
    (inScope : p.memberCaseUnderCanon695p1ForDismissal) :
    p.majorSuperiorCollectedProofsRegardingFacts ∧
      p.majorSuperiorCollectedProofsRegardingImputability ∧
      p.majorSuperiorCommunicatesAccusationToMemberAfterProofCollection ∧
      p.majorSuperiorCommunicatesProofsToMemberAfterProofCollection ∧
      p.memberGivenOpportunityToDefendBeforeTransmission ∧
      p.packetOfActsAndResponsesTransmittedToSupremeModerator :=
  ⟨(h inScope).1, (h inScope).2.1, (h inScope).2.2.1, (h inScope).2.2.2.1,
    (h inScope).2.2.2.2.1, (h inScope).2.2.2.2.2.1⟩

theorem canon695p2_each_act_signed_by_major_superior_and_notary_and_transmitted
    {Act Response : Type} (p : C695DefenseProceeding Act Response) (h : C695DefenseProcess p)
    (inScope : p.memberCaseUnderCanon695p1ForDismissal) (act : Act) (included : p.actOfProceeding act) :
    p.majorSuperiorSignedAct act ∧ p.notarySignedAct act ∧ p.actIncludedInSameTransmittedPacket act :=
  (h inScope).2.2.2.2.2.2.1 act included

theorem canon695p2_member_responses_written_signed_and_transmitted_together
    {Act Response : Type} (p : C695DefenseProceeding Act Response) (h : C695DefenseProcess p)
    (inScope : p.memberCaseUnderCanon695p1ForDismissal) (response : Response) (included : p.responseOfMember response) :
    p.responseRecordedInWriting response ∧ p.sameMemberSignedResponse response ∧
      p.responseIncludedInSameTransmittedPacket response :=
  (h inScope).2.2.2.2.2.2.2 response included

structure C696CauseCase (Cause : Type) where
  memberOfInstitute : Prop
  memberInTemporaryVows : Prop
  causeGrave : Cause → Prop
  causeExternal : Cause → Prop
  causeImputable : Cause → Prop
  causeJuridicallyProven : Cause → Prop
  habitualNeglectOfConsecratedLifeObligations : Cause → Prop
  repeatedViolationsOfSacredBonds : Cause → Prop
  obstinateDisobedienceToLegitimatePrescriptsOfSuperiorsInGraveMatter : Cause → Prop
  graveScandalFromCulpableBehaviorOfMember : Cause → Prop
  obstinateUpholdingOfDoctrineCondemnedByChurchMagisterium : Cause → Prop
  obstinateDiffusionOfDoctrineCondemnedByChurchMagisterium : Cause → Prop
  publicAdherenceToIdeologyInfectedByMaterialism : Cause → Prop
  publicAdherenceToIdeologyInfectedByAtheism : Cause → Prop
  illegitimateAbsenceUnderCanon665p2 : Cause → Prop
  absencePeriodCompletedMonths : Cause → Nat
  otherCauseOfSimilarGravityDeterminedByInstituteProperLaw : Cause → Prop
  causeOfLesserGravity : Cause → Prop
  causeEstablishedInInstituteProperLaw : Cause → Prop
  dismissalUnderCanon696p1Occurred : Prop
  dismissalOnLesserGravityRouteUnderCanon696p2Occurred : Prop

def C696p1AbsenceCause {Cause : Type} (c : C696CauseCase Cause) (cause : Cause) : Prop :=
  c.illegitimateAbsenceUnderCanon665p2 cause ∧ 6 ≤ c.absencePeriodCompletedMonths cause

def C696p1ListedOrProperLawCause {Cause : Type} (c : C696CauseCase Cause) (cause : Cause) : Prop :=
  c.habitualNeglectOfConsecratedLifeObligations cause ∨ c.repeatedViolationsOfSacredBonds cause ∨
    c.obstinateDisobedienceToLegitimatePrescriptsOfSuperiorsInGraveMatter cause ∨
    c.graveScandalFromCulpableBehaviorOfMember cause ∨
    c.obstinateUpholdingOfDoctrineCondemnedByChurchMagisterium cause ∨
    c.obstinateDiffusionOfDoctrineCondemnedByChurchMagisterium cause ∨
    c.publicAdherenceToIdeologyInfectedByMaterialism cause ∨
    c.publicAdherenceToIdeologyInfectedByAtheism cause ∨
    C696p1AbsenceCause c cause ∨
    c.otherCauseOfSimilarGravityDeterminedByInstituteProperLaw cause

def C696p1Ground {Cause : Type} (c : C696CauseCase Cause) (cause : Cause) : Prop :=
  c.causeGrave cause ∧ c.causeExternal cause ∧ c.causeImputable cause ∧
    c.causeJuridicallyProven cause ∧ C696p1ListedOrProperLawCause c cause

/-- Grounds of a dismissal under this paragraph; the procedure prescribed
by the subsequent canons is considered separately. -/
def C696p1OtherGroundForPermittedDismissal {Cause : Type} (c : C696CauseCase Cause) : Prop :=
  c.memberOfInstitute ∧ ∃ cause, C696p1Ground c cause

def C696p1DismissalGroundRequirement {Cause : Type} (c : C696CauseCase Cause) : Prop :=
  c.dismissalUnderCanon696p1Occurred → C696p1OtherGroundForPermittedDismissal c

theorem canon696p1_other_ground_requires_serious_external_imputable_proven
    {Cause : Type} (c : C696CauseCase Cause) (cause : Cause) (h : C696p1Ground c cause) :
    c.causeGrave cause ∧ c.causeExternal cause ∧ c.causeImputable cause ∧
      c.causeJuridicallyProven cause ∧ C696p1ListedOrProperLawCause c cause :=
  h

theorem canon696p1_actual_dismissal_on_other_cause_requires_qualified_ground
    {Cause : Type} (c : C696CauseCase Cause) (h : C696p1DismissalGroundRequirement c)
    (dismissed : c.dismissalUnderCanon696p1Occurred) : C696p1OtherGroundForPermittedDismissal c :=
  h dismissed

/-- Paragraph 2 relaxes the gravity threshold for a temporary-vowed member
when proper law establishes the lesser cause. This is a source-specific
ground qualification; other procedural and proof conditions are separate. -/
def C696p2TemporaryVowCause {Cause : Type} (c : C696CauseCase Cause) (cause : Cause) : Prop :=
  c.memberOfInstitute ∧ c.memberInTemporaryVows ∧
    c.causeOfLesserGravity cause ∧ c.causeEstablishedInInstituteProperLaw cause

def C696p2LesserGravityDismissalGroundRequirement {Cause : Type} (c : C696CauseCase Cause) : Prop :=
  c.dismissalOnLesserGravityRouteUnderCanon696p2Occurred →
    ∃ cause, C696p2TemporaryVowCause c cause

theorem canon696p2_temporary_vow_route_depends_on_proper_law
    {Cause : Type} (c : C696CauseCase Cause) (cause : Cause)
    (member : c.memberOfInstitute) (temporary : c.memberInTemporaryVows)
    (lesser : c.causeOfLesserGravity cause) (properLaw : c.causeEstablishedInInstituteProperLaw cause) :
    C696p2TemporaryVowCause c cause :=
  ⟨member, temporary, lesser, properLaw⟩

theorem canon696p2_actual_lesser_gravity_route_requires_proper_law_cause
    {Cause : Type} (c : C696CauseCase Cause) (h : C696p2LesserGravityDismissalGroundRequirement c)
    (dismissed : c.dismissalOnLesserGravityRouteUnderCanon696p2Occurred) :
    ∃ cause, C696p2TemporaryVowCause c cause :=
  h dismissed

structure C697WarningRecord where
  issuedByMajorSuperiorToMember : Prop
  issuedInWriting : Prop
  witnessesPresent : Nat
  explicitlyThreatensSubsequentDismissalUnlessMemberReforms : Prop
  dismissalCauseClearlyCommunicated : Prop
  memberGivenFullOpportunityOfDefense : Prop

structure C697Proceeding where
  caseUnderCanon696 : Prop
  majorSuperiorsOwnCouncilHeardBeforeDecision : Prop
  majorSuperiorJudgedDismissalProcessShouldBegin : Prop
  dismissalProcessInitiatedUnderCanon697 : Prop
  majorSuperiorCollectedProofs : Prop
  majorSuperiorCompletedProofs : Prop
  firstWarning : C697WarningRecord
  firstWarningProvesFutile : Prop
  secondWarning : C697WarningRecord
  completeDaysBetweenWarnings : Nat

def C697ProcessScope (c : C697Proceeding) : Prop :=
  c.caseUnderCanon696 ∧ c.majorSuperiorsOwnCouncilHeardBeforeDecision ∧
    c.majorSuperiorJudgedDismissalProcessShouldBegin

def C697ProcessInitiationByCanon697 (c : C697Proceeding) : Prop :=
  c.dismissalProcessInitiatedUnderCanon697 → C697ProcessScope c

theorem canon697_process_scope_requires_696_case_council_hearing_and_major_superior_decision
    (c : C697Proceeding) (h : C697ProcessInitiationByCanon697 c)
    (initiated : c.dismissalProcessInitiatedUnderCanon697) :
    C697ProcessScope c :=
  h initiated

def C697p1ProofCollection (c : C697Proceeding) : Prop :=
  C697ProcessScope c → c.majorSuperiorCollectedProofs ∨ c.majorSuperiorCompletedProofs

theorem canon697i1_major_superior_collects_or_completes_proofs_after_qualified_decision
    (c : C697Proceeding) (h : C697p1ProofCollection c) (scope : C697ProcessScope c) :
    c.majorSuperiorCollectedProofs ∨ c.majorSuperiorCompletedProofs :=
  h scope

def C697WarningComplies (w : C697WarningRecord) : Prop :=
  w.issuedByMajorSuperiorToMember ∧ (w.issuedInWriting ∨ 2 ≤ w.witnessesPresent) ∧
    w.explicitlyThreatensSubsequentDismissalUnlessMemberReforms ∧
    w.dismissalCauseClearlyCommunicated ∧ w.memberGivenFullOpportunityOfDefense

def C697p2Warnings (c : C697Proceeding) : Prop :=
  C697ProcessScope c → C697WarningComplies c.firstWarning ∧
    (c.firstWarningProvesFutile →
      C697WarningComplies c.secondWarning ∧ 15 ≤ c.completeDaysBetweenWarnings)

theorem canon697i2_warning_requires_form_threat_cause_and_full_defense
    (c : C697Proceeding) (h : C697p2Warnings c) (scope : C697ProcessScope c) :
    C697WarningComplies c.firstWarning :=
  (h scope).1

theorem canon697i2_futile_first_warning_requires_second_warning_after_fifteen_days
    (c : C697Proceeding) (h : C697p2Warnings c) (scope : C697ProcessScope c)
    (futile : c.firstWarningProvesFutile) :
    C697WarningComplies c.secondWarning ∧ 15 ≤ c.completeDaysBetweenWarnings :=
  (h scope).2 futile

structure C697ReferralProceeding (Act Response : Type) where
  warningProceeding : C697Proceeding
  secondWarningAlsoProvesFutile : Prop
  majorSuperiorWithOwnCouncilJudgesIncorrigibilitySufficientlyEstablished : Prop
  majorSuperiorWithOwnCouncilJudgesMemberDefensesInsufficient : Prop
  completeDaysElapsingFromLastFutileWarning : Nat
  packetTransmittedByMajorSuperiorToSupremeModerator : Prop
  actOfProceeding : Act → Prop
  sameMajorSuperiorSignedAct : Act → Prop
  notarySignedAct : Act → Prop
  actIncludedInSameTransmittedPacket : Act → Prop
  responseOfMember : Response → Prop
  sameMemberSignedResponse : Response → Prop
  responseIncludedInSameTransmittedPacket : Response → Prop

def C697ReferralConditions {Act Response : Type} (p : C697ReferralProceeding Act Response) : Prop :=
  C697ProcessScope p.warningProceeding ∧
    p.warningProceeding.firstWarningProvesFutile ∧ p.secondWarningAlsoProvesFutile ∧
    p.majorSuperiorWithOwnCouncilJudgesIncorrigibilitySufficientlyEstablished ∧
    p.majorSuperiorWithOwnCouncilJudgesMemberDefensesInsufficient ∧
    15 ≤ p.completeDaysElapsingFromLastFutileWarning

def C697ReferralPacketComplies {Act Response : Type} (p : C697ReferralProceeding Act Response) : Prop :=
  p.packetTransmittedByMajorSuperiorToSupremeModerator ∧
    (∀ act, p.actOfProceeding act → p.sameMajorSuperiorSignedAct act ∧ p.notarySignedAct act ∧
      p.actIncludedInSameTransmittedPacket act) ∧
    (∀ response, p.responseOfMember response → p.sameMemberSignedResponse response ∧
      p.responseIncludedInSameTransmittedPacket response)

def C697p3Referral {Act Response : Type} (p : C697ReferralProceeding Act Response) : Prop :=
  (C697ReferralConditions p → C697ReferralPacketComplies p) ∧
  (p.packetTransmittedByMajorSuperiorToSupremeModerator → C697ReferralConditions p)

theorem canon697i3_referral_requires_both_failed_warnings_council_judgments_and_interval
    {Act Response : Type} (p : C697ReferralProceeding Act Response) (h : C697p3Referral p)
    (forwarded : p.packetTransmittedByMajorSuperiorToSupremeModerator) :
    C697ReferralConditions p :=
  h.2 forwarded

theorem canon697i3_qualified_referral_requires_all_signed_acts_and_responses
    {Act Response : Type} (p : C697ReferralProceeding Act Response) (h : C697p3Referral p)
    (conditions : C697ReferralConditions p) : C697ReferralPacketComplies p :=
  h.1 conditions

structure C698DefenseCase where
  memberCaseUnderCanon695 : Prop
  memberCaseUnderCanon696 : Prop
  membersRightToCommunicateWithSupremeModeratorRemainsIntact : Prop
  membersRightToPresentDefensesDirectlyToSupremeModeratorRemainsIntact : Prop

def C698DefenseRight (c : C698DefenseCase) : Prop :=
  c.memberCaseUnderCanon695 ∨ c.memberCaseUnderCanon696 →
    c.membersRightToCommunicateWithSupremeModeratorRemainsIntact ∧
    c.membersRightToPresentDefensesDirectlyToSupremeModeratorRemainsIntact

theorem canon698_direct_defense_route_survives_dismissal_process
    (c : C698DefenseCase) (h : C698DefenseRight c)
    (caseUnderEither : c.memberCaseUnderCanon695 ∨ c.memberCaseUnderCanon696) :
    c.membersRightToCommunicateWithSupremeModeratorRemainsIntact ∧
      c.membersRightToPresentDefensesDirectlyToSupremeModeratorRemainsIntact :=
  h caseUnderEither

structure C699p1Case where
  dismissalDecisionCaseUnderCanon699p1 : Prop
  supremeModeratorsCouncilMemberCount : Nat
  supremeModeratorWithOwnCouncilProceedsCollegially : Prop
  proofsAccuratelyConsidered : Prop
  argumentsAccuratelyConsidered : Prop
  defensesAccuratelyConsidered : Prop
  dismissalDecidedBySecretBallot : Prop
  dismissalDecreeIssued : Prop
  decreeIssuedBySupremeModerator : Prop
  collegialDecisionAssertedValid : Prop
  dismissalDecreeAssertedValid : Prop
  decreeStatesReasonsInLawAtLeastSummarily : Prop
  decreeStatesReasonsInFactAtLeastSummarily : Prop

def C699p1CouncilCompositionRequirement (c : C699p1Case) : Prop :=
  4 ≤ c.supremeModeratorsCouncilMemberCount

def C699p1DecreeReasonRequirements (c : C699p1Case) : Prop :=
  c.decreeStatesReasonsInLawAtLeastSummarily ∧ c.decreeStatesReasonsInFactAtLeastSummarily

def C699p1Decision (c : C699p1Case) : Prop :=
  c.dismissalDecisionCaseUnderCanon699p1 →
    c.supremeModeratorWithOwnCouncilProceedsCollegially ∧
    c.proofsAccuratelyConsidered ∧ c.argumentsAccuratelyConsidered ∧ c.defensesAccuratelyConsidered ∧
    (c.dismissalDecidedBySecretBallot → c.dismissalDecreeIssued ∧ c.decreeIssuedBySupremeModerator) ∧
    (c.dismissalDecreeIssued → c.dismissalDecidedBySecretBallot ∧ c.decreeIssuedBySupremeModerator) ∧
    (c.collegialDecisionAssertedValid ∨ c.dismissalDecreeAssertedValid → C699p1CouncilCompositionRequirement c) ∧
    (c.dismissalDecreeAssertedValid → c.dismissalDecreeIssued ∧ C699p1DecreeReasonRequirements c)

theorem canon699p1_supreme_moderator_and_council_collegially_review_proofs_arguments_defenses
    (c : C699p1Case) (h : C699p1Decision c) (inScope : c.dismissalDecisionCaseUnderCanon699p1) :
    c.supremeModeratorWithOwnCouncilProceedsCollegially ∧
      c.proofsAccuratelyConsidered ∧ c.argumentsAccuratelyConsidered ∧ c.defensesAccuratelyConsidered :=
  ⟨(h inScope).1, (h inScope).2.1, (h inScope).2.2.1, (h inScope).2.2.2.1⟩

theorem canon699p1_secret_ballot_dismissal_decision_requires_decree_by_supreme_moderator
    (c : C699p1Case) (h : C699p1Decision c) (inScope : c.dismissalDecisionCaseUnderCanon699p1)
    (decided : c.dismissalDecidedBySecretBallot) :
    c.dismissalDecreeIssued ∧ c.decreeIssuedBySupremeModerator :=
  (h inScope).2.2.2.2.1 decided

theorem canon699p1_asserted_valid_decree_requires_four_member_council_and_both_reasons
    (c : C699p1Case) (h : C699p1Decision c) (inScope : c.dismissalDecisionCaseUnderCanon699p1)
    (valid : c.dismissalDecreeAssertedValid) :
    C699p1CouncilCompositionRequirement c ∧ C699p1DecreeReasonRequirements c :=
  ⟨(h inScope).2.2.2.2.2.2.1 (Or.inr valid), ((h inScope).2.2.2.2.2.2.2 valid).2⟩

structure C699p2ArchiveCase where
  monasterySuiIurisUnderCanon615 : Prop
  dismissalCaseUnderArchiveCanon699p2 : Prop
  decisionAuthorityIsDiocesanBishop : Prop
  superiorsOwnCouncilReviewedActsBeforeSubmission : Prop
  superiorSubmittedReviewedActsToSameDiocesanBishop : Prop
  dismissalDecisionMadeUnderArchiveCanon699p2 : Prop

def C699p2ArchiveAuthority (c : C699p2ArchiveCase) : Prop :=
  c.monasterySuiIurisUnderCanon615 ∧ c.decisionAuthorityIsDiocesanBishop

def C699p2ArchiveDecision (c : C699p2ArchiveCase) : Prop :=
  (c.monasterySuiIurisUnderCanon615 ∧ c.dismissalCaseUnderArchiveCanon699p2 →
    c.superiorsOwnCouncilReviewedActsBeforeSubmission ∧
      c.superiorSubmittedReviewedActsToSameDiocesanBishop) ∧
  (c.dismissalDecisionMadeUnderArchiveCanon699p2 → C699p2ArchiveAuthority c ∧
    c.superiorsOwnCouncilReviewedActsBeforeSubmission ∧
    c.superiorSubmittedReviewedActsToSameDiocesanBishop)

theorem canon699p2_1983_selfgoverning_monastery_route_uses_diocesan_bishop
    (c : C699p2ArchiveCase) (monastery : c.monasterySuiIurisUnderCanon615)
    (bishop : c.decisionAuthorityIsDiocesanBishop) : C699p2ArchiveAuthority c :=
  ⟨monastery, bishop⟩

theorem canon699p2_archive_superior_submits_own_council_reviewed_acts_to_diocesan_bishop
    (c : C699p2ArchiveCase) (h : C699p2ArchiveDecision c)
    (monastery : c.monasterySuiIurisUnderCanon615) (inScope : c.dismissalCaseUnderArchiveCanon699p2) :
    c.superiorsOwnCouncilReviewedActsBeforeSubmission ∧
      c.superiorSubmittedReviewedActsToSameDiocesanBishop :=
  h.1 ⟨monastery, inScope⟩

structure C699p2RevisedCase where
  monasterySuiIurisUnderCanon615 : Prop
  memberProfessed : Prop
  decisionAuthorityIsMajorSuperior : Prop
  majorSuperiorsOwnCouncilConsents : Prop
  dismissalDecisionMadeUnderRevisedCanon699p2 : Prop

def C699p2RevisedAuthority (c : C699p2RevisedCase) : Prop :=
  c.monasterySuiIurisUnderCanon615 ∧ c.memberProfessed ∧
    c.decisionAuthorityIsMajorSuperior ∧ c.majorSuperiorsOwnCouncilConsents

def C699p2RevisedDecision (c : C699p2RevisedCase) : Prop :=
  c.dismissalDecisionMadeUnderRevisedCanon699p2 → C699p2RevisedAuthority c

theorem canon699p2_2022_route_uses_major_superior_and_council_consent
    (c : C699p2RevisedCase) (monastery : c.monasterySuiIurisUnderCanon615) (professed : c.memberProfessed)
    (superior : c.decisionAuthorityIsMajorSuperior) (consent : c.majorSuperiorsOwnCouncilConsents) :
    C699p2RevisedAuthority c :=
  ⟨monastery, professed, superior, consent⟩

theorem canon699p2_revised_actual_decision_requires_source_authority
    (c : C699p2RevisedCase) (h : C699p2RevisedDecision c)
    (decided : c.dismissalDecisionMadeUnderRevisedCanon699p2) :
    C699p2RevisedAuthority c :=
  h decided

/- The rescript of 25 March 2026, published by the Holy See Press Office
28 May 2026, adds a case-specific faculty. It refers to c.699 paragraph 2
and does not replace the ordinary 2022 text. Promulgation and individual
effective applicability require separate source review. -/
structure C699p2Rescript2026Case where
  caseUnderCanon699p2InAutonomousMonasteryCanon615 : Prop
  dismissalOfProfessedMemberAtIssue : Prop
  professedMemberIsMajorSuperiorOfSameMonastery : Prop
  bishopIsCompetentDiocesanBishopForCase : Prop
  competentDicasteryGrantedFacultyToThatBishop : Prop
  bishopIssuesDismissalDecreeUnderRescript : Prop

def C699p2Rescript2026DicasteryFaculty (c : C699p2Rescript2026Case) : Prop :=
  c.caseUnderCanon699p2InAutonomousMonasteryCanon615 ∧
    c.dismissalOfProfessedMemberAtIssue ∧ c.professedMemberIsMajorSuperiorOfSameMonastery ∧
    c.bishopIsCompetentDiocesanBishopForCase

def C699p2Rescript2026DicasteryGrantRequirement (c : C699p2Rescript2026Case) : Prop :=
  c.competentDicasteryGrantedFacultyToThatBishop → C699p2Rescript2026DicasteryFaculty c

def C699p2Rescript2026BishopFaculty (c : C699p2Rescript2026Case) : Prop :=
  C699p2Rescript2026DicasteryFaculty c ∧ c.competentDicasteryGrantedFacultyToThatBishop

def C699p2Rescript2026DecreeRequirement (c : C699p2Rescript2026Case) : Prop :=
  c.bishopIssuesDismissalDecreeUnderRescript → C699p2Rescript2026BishopFaculty c

theorem canon699p2_rescript2026_dicastery_may_authorize_competent_bishop_for_monastery_major_superior
    (c : C699p2Rescript2026Case)
    (caseScope : c.caseUnderCanon699p2InAutonomousMonasteryCanon615)
    (professed : c.dismissalOfProfessedMemberAtIssue)
    (major : c.professedMemberIsMajorSuperiorOfSameMonastery)
    (bishop : c.bishopIsCompetentDiocesanBishopForCase) :
    C699p2Rescript2026DicasteryFaculty c :=
  ⟨caseScope, professed, major, bishop⟩

theorem canon699p2_rescript2026_actual_bishop_decree_requires_dicastery_authorization
    (c : C699p2Rescript2026Case) (h : C699p2Rescript2026DecreeRequirement c)
    (issued : c.bishopIssuesDismissalDecreeUnderRescript) :
    C699p2Rescript2026BishopFaculty c :=
  h issued


structure C700NotificationCase where
  dismissalDecreeIssuedForProfessedMember : Prop
  decreeAssertedValid : Prop
  decreeNotifiedToMemberConcerned : Prop
  memberReceivedNotification : Prop
  decreeEffectiveFromNotificationUnderCanon700 : Prop
  decreeIndicatesRightOfRecourseToCompetentAuthority : Prop
  decreeIndicatesTenDayDeadlineFromReceiptOfNotification : Prop
  decreeIndicatesThirtyDayDeadlineFromReceiptOfNotification : Prop
  decreeIndicatesRecourseWithoutPriorCanon1734p1Petition : Prop
  priorCanon1734p1PetitionRequiredForRecourse : Prop
  recourseFiledToCompetentAuthority : Prop
  legallyCountedDaysSinceReceiptAtRecourse : Nat
  recourseHasSuspensiveEffect : Prop

/-- Notification is the effect trigger in the 2022 and 2023 texts.
Asserted validity and its express conditions are handled separately. -/
def C700NotificationEffect (c : C700NotificationCase) : Prop :=
  (c.dismissalDecreeIssuedForProfessedMember ∧ c.decreeAssertedValid ∧
    c.decreeNotifiedToMemberConcerned → c.decreeEffectiveFromNotificationUnderCanon700) ∧
  (c.decreeEffectiveFromNotificationUnderCanon700 → c.decreeNotifiedToMemberConcerned)

def C700RecourseWindow2022 (c : C700NotificationCase) : Prop :=
  c.dismissalDecreeIssuedForProfessedMember ∧ c.memberReceivedNotification ∧
    c.legallyCountedDaysSinceReceiptAtRecourse ≤ 10

def C700RecourseBy2022 (c : C700NotificationCase) : Prop :=
  C700NotificationEffect c ∧
  (c.dismissalDecreeIssuedForProfessedMember ∧ c.decreeAssertedValid →
    c.decreeIndicatesRightOfRecourseToCompetentAuthority ∧
      c.decreeIndicatesTenDayDeadlineFromReceiptOfNotification) ∧
  (C700RecourseWindow2022 c ∧ c.recourseFiledToCompetentAuthority → c.recourseHasSuspensiveEffect)

theorem canon700_2022_recoursal_term_is_ten_days
    (c : C700NotificationCase) (window : C700RecourseWindow2022 c) :
    c.legallyCountedDaysSinceReceiptAtRecourse ≤ 10 :=
  window.2.2

theorem canon700_2022_valid_decree_must_indicate_competent_authority_recourse_with_ten_day_term
    (c : C700NotificationCase) (h : C700RecourseBy2022 c)
    (issued : c.dismissalDecreeIssuedForProfessedMember) (valid : c.decreeAssertedValid) :
    c.decreeIndicatesRightOfRecourseToCompetentAuthority ∧
      c.decreeIndicatesTenDayDeadlineFromReceiptOfNotification :=
  h.2.1 ⟨issued, valid⟩

theorem canon700_2022_timely_actual_recourse_has_suspensive_effect
    (c : C700NotificationCase) (h : C700RecourseBy2022 c) (window : C700RecourseWindow2022 c)
    (filed : c.recourseFiledToCompetentAuthority) : c.recourseHasSuspensiveEffect :=
  h.2.2 ⟨window, filed⟩

theorem canon700_effect_on_notification_of_issued_valid_decree
    (c : C700NotificationCase) (h : C700NotificationEffect c)
    (issued : c.dismissalDecreeIssuedForProfessedMember) (valid : c.decreeAssertedValid)
    (notified : c.decreeNotifiedToMemberConcerned) : c.decreeEffectiveFromNotificationUnderCanon700 :=
  h.1 ⟨issued, valid, notified⟩

def C700RecourseWindow2023 (c : C700NotificationCase) : Prop :=
  c.dismissalDecreeIssuedForProfessedMember ∧ c.memberReceivedNotification ∧
    c.legallyCountedDaysSinceReceiptAtRecourse ≤ 30

def C700RecourseBy2023 (c : C700NotificationCase) : Prop :=
  C700NotificationEffect c ∧
  (c.dismissalDecreeIssuedForProfessedMember ∧ c.decreeAssertedValid →
    c.decreeIndicatesRightOfRecourseToCompetentAuthority ∧
      c.decreeIndicatesThirtyDayDeadlineFromReceiptOfNotification ∧
      c.decreeIndicatesRecourseWithoutPriorCanon1734p1Petition) ∧
  (c.dismissalDecreeIssuedForProfessedMember → ¬ c.priorCanon1734p1PetitionRequiredForRecourse) ∧
  (C700RecourseWindow2023 c ∧ c.recourseFiledToCompetentAuthority → c.recourseHasSuspensiveEffect)

theorem canon700_2023_recoursal_term_is_thirty_days
    (c : C700NotificationCase) (window : C700RecourseWindow2023 c) :
    c.legallyCountedDaysSinceReceiptAtRecourse ≤ 30 :=
  window.2.2

theorem canon700_2023_valid_decree_must_indicate_thirty_day_recourse_without_prior_petition
    (c : C700NotificationCase) (h : C700RecourseBy2023 c)
    (issued : c.dismissalDecreeIssuedForProfessedMember) (valid : c.decreeAssertedValid) :
    c.decreeIndicatesRightOfRecourseToCompetentAuthority ∧
      c.decreeIndicatesThirtyDayDeadlineFromReceiptOfNotification ∧
      c.decreeIndicatesRecourseWithoutPriorCanon1734p1Petition :=
  h.2.1 ⟨issued, valid⟩

theorem canon700_2023_prior_canon1734p1_petition_not_required
    (c : C700NotificationCase) (h : C700RecourseBy2023 c)
    (issued : c.dismissalDecreeIssuedForProfessedMember) :
    ¬ c.priorCanon1734p1PetitionRequiredForRecourse :=
  h.2.2.1 issued

theorem canon700_2023_timely_actual_recourse_has_suspensive_effect
    (c : C700NotificationCase) (h : C700RecourseBy2023 c) (window : C700RecourseWindow2023 c)
    (filed : c.recourseFiledToCompetentAuthority) : c.recourseHasSuspensiveEffect :=
  h.2.2.2 ⟨window, filed⟩

structure C701DismissalEffectCase (Right Obligation : Type) where
  memberLegitimatelyDismissed : Prop
  vowsCeaseIpsoFacto : Prop
  rightArisesFromProfession : Right → Prop
  rightCeasesIpsoFacto : Right → Prop
  obligationArisesFromProfession : Obligation → Prop
  obligationCeasesIpsoFacto : Obligation → Prop
  memberIsCleric : Prop
  bishopFoundReceivesMemberInDioceseAfterAppropriateProbationUnderCanon693 : Prop
  bishopFoundAtLeastPermitsExerciseOfSacredOrders : Prop
  memberCanExerciseSacredOrders : Prop

def C701OrderExerciseBarCondition {Right Obligation : Type} (c : C701DismissalEffectCase Right Obligation) : Prop :=
  c.memberIsCleric ∧
    ¬ c.bishopFoundReceivesMemberInDioceseAfterAppropriateProbationUnderCanon693 ∧
    ¬ c.bishopFoundAtLeastPermitsExerciseOfSacredOrders

def C701Effects {Right Obligation : Type} (c : C701DismissalEffectCase Right Obligation) : Prop :=
  c.memberLegitimatelyDismissed →
    c.vowsCeaseIpsoFacto ∧
    (∀ right, c.rightArisesFromProfession right → c.rightCeasesIpsoFacto right) ∧
    (∀ obligation, c.obligationArisesFromProfession obligation → c.obligationCeasesIpsoFacto obligation) ∧
    (C701OrderExerciseBarCondition c → ¬ c.memberCanExerciseSacredOrders)

theorem canon701_legitimate_dismissal_separates_profession_effects_and_order_route
    {Right Obligation : Type} (c : C701DismissalEffectCase Right Obligation)
    (h : C701Effects c) (dismissed : c.memberLegitimatelyDismissed) :
    c.vowsCeaseIpsoFacto ∧
      (∀ right, c.rightArisesFromProfession right → c.rightCeasesIpsoFacto right) ∧
      (∀ obligation, c.obligationArisesFromProfession obligation → c.obligationCeasesIpsoFacto obligation) :=
  ⟨(h dismissed).1, (h dismissed).2.1, (h dismissed).2.2.1⟩

theorem canon701_dismissed_cleric_barred_from_exercise_until_specified_bishop_route
    {Right Obligation : Type} (c : C701DismissalEffectCase Right Obligation)
    (h : C701Effects c) (dismissed : c.memberLegitimatelyDismissed)
    (barCondition : C701OrderExerciseBarCondition c) : ¬ c.memberCanExerciseSacredOrders :=
  (h dismissed).2.2.2 barCondition

structure C702SeparationCase (Work : Type) where
  legitimatelyDepartedFromReligiousInstitute : Prop
  legitimatelyDismissedFromReligiousInstitute : Prop
  workPerformedInThatInstitute : Work → Prop
  canClaimFromSameInstituteOnAccountOfWork : Work → Prop
  memberSeparatedFromInstituteInAnotherWay : Prop
  sameInstituteObservesEquityTowardSeparatedMember : Prop
  sameInstituteObservesEvangelicalCharityTowardSeparatedMember : Prop

def C702p1NoWorkClaim {Work : Type} (c : C702SeparationCase Work) : Prop :=
  c.legitimatelyDepartedFromReligiousInstitute ∨ c.legitimatelyDismissedFromReligiousInstitute →
    ∀ work, c.workPerformedInThatInstitute work → ¬ c.canClaimFromSameInstituteOnAccountOfWork work

theorem canon702p1_legitimate_separation_blocks_work_claim
    {Work : Type} (c : C702SeparationCase Work) (h : C702p1NoWorkClaim c)
    (separated : c.legitimatelyDepartedFromReligiousInstitute ∨ c.legitimatelyDismissedFromReligiousInstitute)
    (work : Work) (performed : c.workPerformedInThatInstitute work) :
    ¬ c.canClaimFromSameInstituteOnAccountOfWork work :=
  h separated work performed

def C702p2Equity {Work : Type} (c : C702SeparationCase Work) : Prop :=
  c.legitimatelyDepartedFromReligiousInstitute ∨ c.legitimatelyDismissedFromReligiousInstitute ∨
    c.memberSeparatedFromInstituteInAnotherWay →
    c.sameInstituteObservesEquityTowardSeparatedMember ∧
      c.sameInstituteObservesEvangelicalCharityTowardSeparatedMember

theorem canon702p2_institute_owes_equity_and_evangelical_charity_to_separated_member
    {Work : Type} (c : C702SeparationCase Work) (h : C702p2Equity c)
    (separated : c.legitimatelyDepartedFromReligiousInstitute ∨ c.legitimatelyDismissedFromReligiousInstitute ∨
      c.memberSeparatedFromInstituteInAnotherWay) :
    c.sameInstituteObservesEquityTowardSeparatedMember ∧
      c.sameInstituteObservesEvangelicalCharityTowardSeparatedMember :=
  h separated
inductive C703RemovalAuthority
  | majorSuperior
  | localSuperior
  | other
  deriving DecidableEq

structure C703Case where
  memberOfReligiousInstitute : Prop
  graveExternalScandal : Prop
  mostGraveHarmImminentToInstitute : Prop
  dangerInDelay : Prop
  localSuperiorsOwnCouncilConsents : Prop
  memberExpelledFromReligiousHouseUnderCanon703 : Prop
  expulsionImmediate : Prop
  expellingAuthority : C703RemovalAuthority
  followUpNecessary : Prop
  majorSuperiorEnsuresDismissalProcessInitiatedAccordingToLaw : Prop
  majorSuperiorRefersMatterToApostolicSee : Prop

def C703RemovalAuthorized (c : C703Case) (authority : C703RemovalAuthority) : Prop :=
  c.memberOfReligiousInstitute ∧ (c.graveExternalScandal ∨ c.mostGraveHarmImminentToInstitute) ∧
    (authority = .majorSuperior ∨
      (authority = .localSuperior ∧ c.dangerInDelay ∧ c.localSuperiorsOwnCouncilConsents))

def C703Removal (c : C703Case) : Prop :=
  c.memberExpelledFromReligiousHouseUnderCanon703 →
    C703RemovalAuthorized c c.expellingAuthority ∧ c.expulsionImmediate

theorem canon703_urgent_removal_keeps_superior_routes_and_local_consent_distinct
    (c : C703Case) (h : C703Removal c) (expelled : c.memberExpelledFromReligiousHouseUnderCanon703) :
    C703RemovalAuthorized c c.expellingAuthority ∧ c.expulsionImmediate :=
  h expelled

theorem canon703_local_superior_faculty_requires_danger_in_delay_and_own_council_consent
    (c : C703Case) (member : c.memberOfReligiousInstitute)
    (cause : c.graveExternalScandal ∨ c.mostGraveHarmImminentToInstitute)
    (danger : c.dangerInDelay) (consent : c.localSuperiorsOwnCouncilConsents) :
    C703RemovalAuthorized c .localSuperior :=
  ⟨member, cause, Or.inr ⟨rfl, danger, consent⟩⟩

def C703FollowUp (c : C703Case) : Prop :=
  c.memberExpelledFromReligiousHouseUnderCanon703 ∧ c.followUpNecessary →
    c.majorSuperiorEnsuresDismissalProcessInitiatedAccordingToLaw ∨ c.majorSuperiorRefersMatterToApostolicSee

theorem canon703_followup_is_dismissal_process_or_apostolic_referral
    (c : C703Case) (h : C703FollowUp c) (expelled : c.memberExpelledFromReligiousHouseUnderCanon703)
    (necessary : c.followUpNecessary) :
    c.majorSuperiorEnsuresDismissalProcessInitiatedAccordingToLaw ∨ c.majorSuperiorRefersMatterToApostolicSee :=
  h ⟨expelled, necessary⟩

/-- The 2019 witness for secular institutes refers to the first two
grounds of canon 694 paragraph 1, not its new prolonged-absence ground.
Canon 695 and procedural conditions require source-version selection and
qualified facts for the particular case. -/
structure C729SecularDismissalCase (Cause Delict Act Response Right Obligation : Type) where
  memberOfSecularInstitute : Prop
  automaticDismissalCase : C694Case
  penalDismissalCase : C695Case Delict
  penalDefenseCase : C695DefenseProceeding Act Response
  canon695DismissalProcedureCompleted : Prop
  constitutionDeterminesOtherDismissalCauses : Prop
  otherCauseStipulatedInConstitutions : Cause → Prop
  otherCauseProportionatelyGrave : Cause → Prop
  otherCauseExternal : Cause → Prop
  otherCauseImputable : Cause → Prop
  otherCauseJuridicallyProven : Cause → Prop
  procedure697to700ObservedForOtherCause : Cause → Prop
  dismissalEffectCase : C701DismissalEffectCase Right Obligation

def C729FirstTwoAutomaticGrounds (c : C694Case) : Prop :=
  c.notoriouslyDefectedFromCatholicFaith ∨ C694MarriageGround c

def C729OtherCause {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (cause : Cause) : Prop :=
  c.constitutionDeterminesOtherDismissalCauses ∧ c.otherCauseStipulatedInConstitutions cause ∧
    c.otherCauseProportionatelyGrave cause ∧ c.otherCauseExternal cause ∧
    c.otherCauseImputable cause ∧ c.otherCauseJuridicallyProven cause ∧
    c.procedure697to700ObservedForOtherCause cause

def C729SecularDismissalRoute {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation) : Prop :=
  C729FirstTwoAutomaticGrounds c.automaticDismissalCase ∨
    (C695MandatoryDismissal c.penalDismissalCase ∧ c.canon695DismissalProcedureCompleted) ∨
    (∃ cause, C729OtherCause c cause)

/-- The common operative conditional requirements. The distinct question
whether constitutions must additionally specify causes is exposed below. -/
def C729SecularDismissalRules {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation) : Prop :=
  c.memberOfSecularInstitute →
    (C729FirstTwoAutomaticGrounds c.automaticDismissalCase →
      c.automaticDismissalCase.memberHeldDismissedIpsoFacto ∧
      c.automaticDismissalCase.declarationOfFactIssuedByMajorSuperiorWithOwnCouncil ∧
      c.automaticDismissalCase.proofsCollectedBeforeDeclaration ∧
      c.automaticDismissalCase.declarationIssuedWithoutDelay ∧
      c.automaticDismissalCase.declarationForJuridicalEstablishmentOfDismissal) ∧
    (C695MandatoryDismissal c.penalDismissalCase →
      c.penalDismissalCase.memberRequiredToBeDismissedUnderCanon695p1 ∧
      c.penalDefenseCase.memberCaseUnderCanon695p1ForDismissal ∧ C695DefenseProcess c.penalDefenseCase) ∧
    (c.dismissalEffectCase.memberLegitimatelyDismissed → C729SecularDismissalRoute c) ∧
    C701Effects c.dismissalEffectCase

/-- A reading of the additional constitutional determination as an
affirmative duty, without deciding a concrete constitutional case. -/
def C729AdditionalConstitutionalDuty {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation) : Prop :=
  c.memberOfSecularInstitute → c.constitutionDeterminesOtherDismissalCauses

theorem canon729_dismissal_route_reuses_referenced_canons_and_proper_constitutions
    {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (h : C729SecularDismissalRules c) (member : c.memberOfSecularInstitute)
    (dismissed : c.dismissalEffectCase.memberLegitimatelyDismissed) : C729SecularDismissalRoute c :=
  (h member).2.2.1 dismissed

theorem canon729_dismissal_applies_canon701_effects
    {Cause Delict Act Response Right Obligation : Type}
    (c : C729SecularDismissalCase Cause Delict Act Response Right Obligation)
    (h : C729SecularDismissalRules c) (member : c.memberOfSecularInstitute) :
    C701Effects c.dismissalEffectCase := (h member).2.2.2

end CanonLaw.Stage4.ReligiousDismissal
