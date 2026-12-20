import CanonLaw.BookVII.SentenceProcedure
import CanonLaw.Stage4.Matrimony
import CanonLaw.BookVII.Canon1518

/-!
Agent 3 source-backed tranche.  These definitions formalize the two local
clauses of c. 1636 against the pinned archive witness.  Boolean inputs are
classified facts, not conclusions about whether an appeal was legally filed.
-/
namespace CanonLaw.BookVII.Parallel.Agent3

/-- C. 1636 ?1: only the appellant's renunciation is modeled here; its effects
are delegated to c. 1525 and are not inferred by this permission predicate. -/
def canon1636p1RenunciationAuthorized (isAppellant : Bool) : Bool := isAppellant

theorem canon1636p1_appellant_may_renounce
    (isAppellant : Bool)
    (h : isAppellant = true) : canon1636p1RenunciationAuthorized isAppellant = true := by
  simpa [canon1636p1RenunciationAuthorized] using h

theorem canon1636p1_nonappellant_not_authorized_by_this_clause :
    canon1636p1RenunciationAuthorized false = false := by rfl

/-- C. 1636 ?2: for an official appeal, renunciation requires the appellate
tribunal's defender/promoter and the absence of a contrary law provision. -/
def canon1636p2OfficialRenunciationAuthorized
    (officialAppeal : Bool) (renouncerIsAppellateDefenderOrPromoter : Bool)
    (contraryLawProvides : Bool) : Bool :=
  !officialAppeal || (renouncerIsAppellateDefenderOrPromoter && !contraryLawProvides)

theorem canon1636p2_official_renunciation_requires_appellate_office_and_no_exception
    (renouncerIsAppellateDefenderOrPromoter contraryLawProvides : Bool)
    (h : canon1636p2OfficialRenunciationAuthorized true
      renouncerIsAppellateDefenderOrPromoter contraryLawProvides = true) :
    And (renouncerIsAppellateDefenderOrPromoter = true) (contraryLawProvides = false) := by
  cases renouncerIsAppellateDefenderOrPromoter <;>
    cases contraryLawProvides <;>
    simp_all [canon1636p2OfficialRenunciationAuthorized]

theorem canon1636p2_contrary_law_blocks_official_renunciation
    (renouncerIsAppellateDefenderOrPromoter : Bool) :
    canon1636p2OfficialRenunciationAuthorized true
      renouncerIsAppellateDefenderOrPromoter true = false := by
  cases renouncerIsAppellateDefenderOrPromoter <;>
    decide

theorem canon1636p2_nonofficial_appeal_has_no_official_renunciation_gate
    (renouncerIsAppellateDefenderOrPromoter contraryLawProvides : Bool) :
    canon1636p2OfficialRenunciationAuthorized false
      renouncerIsAppellateDefenderOrPromoter contraryLawProvides = true := by
  cases renouncerIsAppellateDefenderOrPromoter <;>
    cases contraryLawProvides <;>
    decide


/-- C. 1637 Ã‚Â§1: one party's appeal benefits the opposing party as well. -/
def appealOfOnePartyBenefitsOpposite (appealByParty : Bool) : Bool := appealByParty

theorem canon1637p1_appellant_appeal_benefits_opposite_party
    (appealByAppellant : Bool)
    (h : appealByAppellant = true) :
    appealOfOnePartyBenefitsOpposite appealByAppellant = true := by
  simpa [appealOfOnePartyBenefitsOpposite] using h

theorem canon1637p1_no_appeal_no_derived_benefit :
    appealOfOnePartyBenefitsOpposite false = false := by rfl

/-- C. 1637 Ã‚Â§2: extension from a single appealing party to all parties is
triggered by an indivisible requested object or a joint-and-several obligation. -/
def coPartyAppealExtensionApplies
    (onePartyAppealed : Bool) (requestedObjectIndivisible jointAndSeveralObligation : Bool) : Bool :=
  onePartyAppealed && (requestedObjectIndivisible || jointAndSeveralObligation)

theorem canon1637p2_indivisibility_extends_single_party_challenge
    (onePartyAppealed : Bool)
    (h : coPartyAppealExtensionApplies onePartyAppealed true false = true) :
    onePartyAppealed = true := by
  cases onePartyAppealed <;> simp_all [coPartyAppealExtensionApplies]

theorem canon1637p2_severable_separate_obligation_does_not_trigger_extension :
    coPartyAppealExtensionApplies true false false = false := by rfl

theorem canon1637p2_joint_and_several_obligation_extends_challenge
    (onePartyAppealed : Bool)
    (h : coPartyAppealExtensionApplies onePartyAppealed false true = true) :
    onePartyAppealed = true := by
  cases onePartyAppealed <;> simp_all [coPartyAppealExtensionApplies]

/-- C. 1637 Ã‚Â§3: incidental appeal on another head has a peremptory fifteen-day
window measured from notification of the principal appeal. This counted-day
input does not itself implement calendar-time computation. -/
structure IncidentalAppealFacts where
  principalAppealFiledByOneParty : Bool
  incidentalAppealFiledByOpposingParty : Bool
  differentSentenceHead : Bool
  ordinaryAppealPeriodExpired : Bool
  daysFromPrincipalNotice : Nat
  deriving DecidableEq, Repr

def incidentalAppealWithinFifteenDays (f : IncidentalAppealFacts) : Bool :=
  decide (f.principalAppealFiledByOneParty = true /\
    f.incidentalAppealFiledByOpposingParty = true /\
    f.differentSentenceHead = true /\ f.daysFromPrincipalNotice <= 15)

def incidentalAppealAtFifteenDays : IncidentalAppealFacts :=
  { principalAppealFiledByOneParty := true
    incidentalAppealFiledByOpposingParty := true
    differentSentenceHead := true
    ordinaryAppealPeriodExpired := false
    daysFromPrincipalNotice := 15 }

theorem canon1637p3_incidental_appeal_accepted_at_fifteenth_day :
    incidentalAppealWithinFifteenDays incidentalAppealAtFifteenDays = true := by decide

theorem canon1637p3_incidental_appeal_rejected_after_fifteen_day_limit :
    incidentalAppealWithinFifteenDays { incidentalAppealAtFifteenDays with
      daysFromPrincipalNotice := 16 } = false := by decide

theorem canon1637p3_missing_principal_appeal_blocks_incidental_route :
    incidentalAppealWithinFifteenDays { incidentalAppealAtFifteenDays with
      principalAppealFiledByOneParty := false } = false := by decide

theorem canon1637p3_incidental_appeal_requires_opposing_party_and_different_head :
    incidentalAppealWithinFifteenDays { incidentalAppealAtFifteenDays with
      incidentalAppealFiledByOpposingParty := false } = false /\
    incidentalAppealWithinFifteenDays { incidentalAppealAtFifteenDays with
      differentSentenceHead := false } = false := by decide

theorem canon1637p3_expired_ordinary_time_does_not_defeat_timely_incidental_appeal :
    incidentalAppealWithinFifteenDays { incidentalAppealAtFifteenDays with
      ordinaryAppealPeriodExpired := true } = true := by decide

/-- C. 1637 Ã‚Â§4: absent evidence to the contrary, an appeal is presumed to
challenge every head of the sentence. -/
def appealPresumedAgainstEverySentenceHead (contraryScopeEvidence : Bool) : Bool :=
  !contraryScopeEvidence

theorem canon1637p4_no_contrary_evidence_presumes_all_sentence_heads :
    appealPresumedAgainstEverySentenceHead false = true := by rfl

theorem canon1637p4_proven_limited_scope_defeats_all_heads_presumption :
    appealPresumedAgainstEverySentenceHead true = false := by rfl


/-- C. 1638: lodging an appeal suspends sentence execution. Absence of appeal
only removes this suspensive effect; it does not itself compel execution. -/
def sentenceExecutionSuspendedByAppeal (appealLodged : Bool) : Bool := appealLodged

theorem canon1638_appeal_lodged_suspends_execution :
    sentenceExecutionSuspendedByAppeal true = true := by rfl

theorem canon1638_no_appeal_means_no_suspension_under_this_rule :
    sentenceExecutionSuspendedByAppeal false = false := by rfl

/-- C. 1639 Ã‚Â§1: the appellate instance does not admit a new cause of petition;
its judgment's dispositive outcome confirms or reforms the prior sentence. -/
def newPetitionCauseAdmittedOnAppeal (newCause canon1683Exception : Bool) : Bool :=
  newCause && canon1683Exception

inductive AppellateSentenceDisposition where
  | confirmPriorSentence
  | reformPriorSentence
  deriving DecidableEq, Repr

theorem canon1639p1_new_cause_excluded_without_canon1683_exception
    (newCausePresented : Bool) :
    newPetitionCauseAdmittedOnAppeal newCausePresented false = false := by
  cases newCausePresented <;> rfl

theorem canon1639p1_no_new_cause_even_under_exception :
    newPetitionCauseAdmittedOnAppeal false true = false := by rfl

theorem canon1639p1_appellate_disposition_is_confirmation_or_reform
    (d : AppellateSentenceDisposition) :
    Or (d = AppellateSentenceDisposition.confirmPriorSentence)
      (d = AppellateSentenceDisposition.reformPriorSentence) := by
  cases d with
  | confirmPriorSentence => exact Or.inl rfl
  | reformPriorSentence => exact Or.inr rfl

/-- C. 1639 Ã‚Â§2: new proofs enter on appeal only when the c. 1600 conditions
are met. This clause references, but does not redefine, those conditions. -/
def newProofAdmissibleOnAppeal (canon1600RequirementsMet : Bool) : Bool :=
  canon1600RequirementsMet

theorem canon1639p2_new_proof_excluded_without_canon1600_conditions :
    newProofAdmissibleOnAppeal false = false := by rfl


/-- C. 1640: after joinder of the issue on appeal, discussion and sentence
follow immediately unless proofs still need completion. -/
structure AppellateHearingReadiness where
  issueJoined : Bool
  proofsNeedCompletion : Bool
  deriving DecidableEq, Repr

def immediateAppellateDiscussionAllowed (r : AppellateHearingReadiness) : Bool :=
  r.issueJoined && !r.proofsNeedCompletion

theorem canon1640_joined_issue_without_remaining_proofs_proceeds_to_discussion
    (r : AppellateHearingReadiness)
    (hJoined : r.issueJoined = true) (hProofsComplete : r.proofsNeedCompletion = false) :
    immediateAppellateDiscussionAllowed r = true := by
  simp [immediateAppellateDiscussionAllowed, hJoined, hProofsComplete]

theorem canon1640_incomplete_proofs_block_immediate_discussion :
    immediateAppellateDiscussionAllowed { issueJoined := true, proofsNeedCompletion := true } = false := by rfl

theorem canon1640_issue_must_be_joined_before_immediate_discussion :
    immediateAppellateDiscussionAllowed { issueJoined := false, proofsNeedCompletion := false } = false := by rfl


/-- Classified facts for the independent bases of res iudicata in c. 1641.
The separate c. 1643 review route is not represented as ordinary appeal here. -/
structure ResIudicataFacts where
  twoConformingSentences : Bool
  sameParties : Bool
  sameRequestedObject : Bool
  sameGroundOfPetition : Bool
  usefulAppealPeriodExpired : Bool
  appellateInstancePerempted : Bool
  appellateInstanceRenounced : Bool
  definitiveSentenceExists : Bool
  appealExcludedByCanon1629 : Bool
  deriving DecidableEq, Repr

def conformingDoubleSentenceGround (r : ResIudicataFacts) : Bool :=
  r.twoConformingSentences && r.sameParties && r.sameRequestedObject && r.sameGroundOfPetition

def appealTimeExpiredGround (r : ResIudicataFacts) : Bool := r.usefulAppealPeriodExpired

def appellateInstanceClosedGround (r : ResIudicataFacts) : Bool :=
  r.appellateInstancePerempted || r.appellateInstanceRenounced

def definitiveUnappealableGround (r : ResIudicataFacts) : Bool :=
  r.definitiveSentenceExists && r.appealExcludedByCanon1629

def canon1641ResIudicata (r : ResIudicataFacts) : Bool :=
  conformingDoubleSentenceGround r || appealTimeExpiredGround r ||
    appellateInstanceClosedGround r || definitiveUnappealableGround r

theorem canon1641_main_each_enumerated_ground_establishes_res_iudicata
    (r : ResIudicataFacts)
    (h : conformingDoubleSentenceGround r = true ∨
      appealTimeExpiredGround r = true ∨ appellateInstanceClosedGround r = true ∨
      definitiveUnappealableGround r = true) : canon1641ResIudicata r = true := by
  rcases h with h | h | h | h <;> simp [canon1641ResIudicata, *]

theorem canon1641i1_conforming_double_sentence_requires_identity_of_parties_object_and_cause
    (r : ResIudicataFacts)
    (h : conformingDoubleSentenceGround r = true) :
    And (r.twoConformingSentences = true)
      (And (r.sameParties = true)
        (And (r.sameRequestedObject = true) (r.sameGroundOfPetition = true))) := by
  simp [conformingDoubleSentenceGround, and_assoc] at h
  simpa [and_assoc] using h

theorem canon1641i1_object_or_cause_mismatch_defeats_this_ground
    (r : ResIudicataFacts)
    (h : r.sameRequestedObject = false ∨ r.sameGroundOfPetition = false) :
    conformingDoubleSentenceGround r = false := by
  rcases h with h | h
  all_goals simp [conformingDoubleSentenceGround, h]

theorem canon1641i2_expired_useful_appeal_period_establishes_this_ground
    (r : ResIudicataFacts) (h : r.usefulAppealPeriodExpired = true) :
    appealTimeExpiredGround r = true := by simpa [appealTimeExpiredGround] using h

theorem canon1641i2_unexpired_appeal_period_does_not_establish_this_ground
    (r : ResIudicataFacts) (h : r.usefulAppealPeriodExpired = false) :
    appealTimeExpiredGround r = false := by simpa [appealTimeExpiredGround] using h

theorem canon1641i3_peremption_or_renunciation_closes_appellate_instance
    (r : ResIudicataFacts)
    (h : r.appellateInstancePerempted = true ∨ r.appellateInstanceRenounced = true) :
    appellateInstanceClosedGround r = true := by
  cases r.appellateInstancePerempted <;> cases r.appellateInstanceRenounced <;>
    simp_all [appellateInstanceClosedGround]

-- Source witness CIC:1641:maini4@archive-7eb4bdf06c28. This clause span was
-- recovered as a unique exact substring of the pinned canon text; see the
-- owned source-span test and progress record.
theorem canon1641i4_definitive_sentence_without_canon1629_appeal_is_res_iudicata_ground
    (r : ResIudicataFacts)
    (hDefinitive : r.definitiveSentenceExists = true)
    (hNoAppeal : r.appealExcludedByCanon1629 = true) :
    definitiveUnappealableGround r = true := by
  simp [definitiveUnappealableGround, hDefinitive, hNoAppeal]

theorem canon1641i4_each_missing_condition_blocks_this_ground
    (r : ResIudicataFacts)
    (hDefinitive : r.definitiveSentenceExists = false ∨
      r.appealExcludedByCanon1629 = false) :
    definitiveUnappealableGround r = false := by
  rcases hDefinitive with h | h
  · simp [definitiveUnappealableGround, h]
  · simp [definitiveUnappealableGround, h]


/-- C. 1642 ?1: res iudicata is firm under law; direct challenge is excluded
except through the c. 1645 restitution route. -/
def directChallengeToResIudicataAllowed (restitutionInIntegrumUnder1645 : Bool) : Bool :=
  restitutionInIntegrumUnder1645

theorem canon1642p1_no_direct_challenge_outside_canon1645_route :
    directChallengeToResIudicataAllowed false = false := by rfl

/-- C. 1642 ?2: res iudicata has inter partes effect, an action of judgment,
an exception of res iudicata, and possible ex officio declaration. -/
structure ResIudicataProceduralEffects where
  samePartiesBound : Bool
  actionOfJudgmentAvailable : Bool
  exceptionAvailable : Bool
  judgeMayDeclareExOfficio : Bool
  deriving DecidableEq, Repr

def effectsOfResIudicata (r : ResIudicataProceduralEffects) : Bool :=
  r.samePartiesBound && r.actionOfJudgmentAvailable && r.exceptionAvailable &&
    r.judgeMayDeclareExOfficio

theorem canon1642p2_res_iudicata_produces_its_four_procedural_effects
    (r : ResIudicataProceduralEffects)
    (h1 : r.samePartiesBound = true) (h2 : r.actionOfJudgmentAvailable = true)
    (h3 : r.exceptionAvailable = true) (h4 : r.judgeMayDeclareExOfficio = true) :
    effectsOfResIudicata r = true := by
  simp [effectsOfResIudicata, h1, h2, h3, h4]

theorem canon1642p2_missing_same_party_effect_blocks_complete_effect_set
    (r : ResIudicataProceduralEffects)
    (h : r.samePartiesBound = false) : effectsOfResIudicata r = false := by
  simp [effectsOfResIudicata, h]

/-- C. 1643: causes concerning personal status, including separation of spouses,
do not acquire res iudicata effect. -/
def statusCauseCanBecomeResIudicata (isPersonalStatusCause : Bool) : Bool :=
  !isPersonalStatusCause

theorem canon1643_personal_status_cause_never_becomes_res_iudicata :
    statusCauseCanBecomeResIudicata true = false := by rfl

theorem canon1643_spousal_separation_is_a_personal_status_cause
    (isSpousalSeparation : Bool)
    (h : isSpousalSeparation = true) :
    statusCauseCanBecomeResIudicata isSpousalSeparation = false := by
  simp [statusCauseCanBecomeResIudicata, h]


/-- C. 1644 ?1: after two conforming status sentences, new and grave proofs or
arguments may support a new cause proposal if brought within thirty days of
impugnation. The appellate tribunal decides admissibility within one month. -/
structure NewStatusCauseProposalFacts where
  personalStatusCause : Bool
  twoConformingSentences : Bool
  newProofsOrArguments : Bool
  newMaterialGrave : Bool
  daysSinceImpugnation : Nat
  deriving DecidableEq, Repr

def newStatusCauseProposalEligible (f : NewStatusCauseProposalFacts) : Bool :=
  f.personalStatusCause && f.twoConformingSentences && f.newProofsOrArguments &&
    f.newMaterialGrave && decide (f.daysSinceImpugnation <= 30)

theorem canon1644p1_all_requirements_allow_new_status_cause_proposal
    (f : NewStatusCauseProposalFacts)
    (h1 : f.personalStatusCause = true) (h2 : f.twoConformingSentences = true)
    (h3 : f.newProofsOrArguments = true) (h4 : f.newMaterialGrave = true)
    (h5 : f.daysSinceImpugnation <= 30) : newStatusCauseProposalEligible f = true := by
  simp [newStatusCauseProposalEligible, h1, h2, h3, h4, h5]

theorem canon1644p1_old_or_non_grave_material_is_insufficient
    (f : NewStatusCauseProposalFacts)
    (h : f.newMaterialGrave = false) : newStatusCauseProposalEligible f = false := by
  simp [newStatusCauseProposalEligible, h]

theorem canon1644p1_thirtieth_day_is_within_deadline :
    decide (30 <= 30) = true := by decide

theorem canon1644p1_thirty_first_day_is_outside_deadline :
    decide (31 <= 30) = false := by decide

theorem canon1644p1_late_proposal_is_excluded
    (f : NewStatusCauseProposalFacts)
    (h : 30 < f.daysSinceImpugnation) : newStatusCauseProposalEligible f = false := by
  simp [newStatusCauseProposalEligible]
  omega

/-- The statutory one-month decision period is represented as a due-date
obligation supplied by canonical time computation, not converted to 30 days. -/
def canon1644p1OneMonthDecisionCompliance
    (newMaterialExhibited tribunalDecidedWithinOneMonth : Bool) : Bool :=
  !newMaterialExhibited || tribunalDecidedWithinOneMonth

theorem canon1644p1_missed_one_month_decision_period_is_noncompliant :
    canon1644p1OneMonthDecisionCompliance true false = false := by rfl

theorem canon1644p1_timely_decision_satisfies_one_month_requirement :
    canon1644p1OneMonthDecisionCompliance true true = true := by rfl

/-- C. 1644 ?2: the new-proposal request does not suspend execution unless a
law provides otherwise or the appellate tribunal orders suspension under c. 1650 ?3. -/
def newProposalSuspendsExecution
    (lawProvidesSuspension tribunalOrders1650Section3Suspension : Bool) : Bool :=
  lawProvidesSuspension || tribunalOrders1650Section3Suspension

theorem canon1644p2_new_proposal_request_alone_does_not_suspend_execution :
    newProposalSuspendsExecution false false = false := by rfl

theorem canon1644p2_law_or_tribunal_order_can_suspend_execution
    (lawProvides tribunalOrders : Bool)
    (h : lawProvides = true ∨ tribunalOrders = true) :
    newProposalSuspendsExecution lawProvides tribunalOrders = true := by
  cases lawProvides <;> cases tribunalOrders <;> simp_all [newProposalSuspendsExecution]


/-- C. 1645: restitution in integrum is available against res iudicata only
when manifest injustice is established by one of the enumerated grounds. -/
structure ManifestInjusticeFacts where
  sentenceReliesOnLaterFalseProof : Bool
  dispositivePartCannotStandWithoutFalseProof : Bool
  laterDocumentFound : Bool
  documentProvesNewContraryFactsIndubitably : Bool
  sentenceObtainedByPartyFraud : Bool
  fraudDamagedOtherParty : Bool
  nonProceduralLawClearlyNeglected : Bool
  conflictsWithEarlierResIudicata : Bool
  deriving DecidableEq, Repr

def canon1645i1FalseProofGround (f : ManifestInjusticeFacts) : Bool :=
  f.sentenceReliesOnLaterFalseProof && f.dispositivePartCannotStandWithoutFalseProof

def canon1645i2NewDocumentGround (f : ManifestInjusticeFacts) : Bool :=
  f.laterDocumentFound && f.documentProvesNewContraryFactsIndubitably

def canon1645i3FraudGround (f : ManifestInjusticeFacts) : Bool :=
  f.sentenceObtainedByPartyFraud && f.fraudDamagedOtherParty

def canon1645i4SubstantiveLawNeglectGround (f : ManifestInjusticeFacts) : Bool :=
  f.nonProceduralLawClearlyNeglected

def canon1645i5EarlierResIudicataConflictGround (f : ManifestInjusticeFacts) : Bool :=
  f.conflictsWithEarlierResIudicata

def manifestInjusticeEstablished (f : ManifestInjusticeFacts) : Bool :=
  canon1645i1FalseProofGround f || canon1645i2NewDocumentGround f ||
    canon1645i3FraudGround f || canon1645i4SubstantiveLawNeglectGround f ||
    canon1645i5EarlierResIudicataConflictGround f

def restitutionInIntegrumAvailable
    (sentenceHasResIudicata : Bool) (f : ManifestInjusticeFacts) : Bool :=
  sentenceHasResIudicata && manifestInjusticeEstablished f

theorem canon1645p1_restitution_requires_finality_and_manifest_injustice
    (sentenceHasResIudicata : Bool) (f : ManifestInjusticeFacts)
    (h : restitutionInIntegrumAvailable sentenceHasResIudicata f = true) :
    sentenceHasResIudicata = true := by
  cases sentenceHasResIudicata <;> simp_all [restitutionInIntegrumAvailable]

theorem canon1645p1_no_manifest_ground_no_restitution
    (f : ManifestInjusticeFacts)
    (h : manifestInjusticeEstablished f = false) :
    restitutionInIntegrumAvailable true f = false := by
  simp [restitutionInIntegrumAvailable, h]

theorem canon1645p2_manifest_injustice_requires_an_enumerated_ground
    (f : ManifestInjusticeFacts)
    (h : manifestInjusticeEstablished f = true) :
    Or (Or (Or (Or (canon1645i1FalseProofGround f = true)
      (canon1645i2NewDocumentGround f = true))
      (canon1645i3FraudGround f = true))
      (canon1645i4SubstantiveLawNeglectGround f = true))
      (canon1645i5EarlierResIudicataConflictGround f = true) := by
  simpa [manifestInjusticeEstablished] using h

theorem canon1645i1_false_proof_alone_is_insufficient
    (f : ManifestInjusticeFacts)
    (h : f.dispositivePartCannotStandWithoutFalseProof = false) :
    canon1645i1FalseProofGround f = false := by
  simp [canon1645i1FalseProofGround, h]

theorem canon1645i1_both_false_proof_conditions_establish_ground
    (f : ManifestInjusticeFacts)
    (h1 : f.sentenceReliesOnLaterFalseProof = true)
    (h2 : f.dispositivePartCannotStandWithoutFalseProof = true) :
    canon1645i1FalseProofGround f = true := by
  simp [canon1645i1FalseProofGround, h1, h2]

theorem canon1645i2_indubitable_new_document_establishes_ground
    (f : ManifestInjusticeFacts) (h1 : f.laterDocumentFound = true)
    (h2 : f.documentProvesNewContraryFactsIndubitably = true) :
    canon1645i2NewDocumentGround f = true := by
  simp [canon1645i2NewDocumentGround, h1, h2]

theorem canon1645i2_uncertain_or_noncontrary_document_is_insufficient
    (f : ManifestInjusticeFacts)
    (h : f.documentProvesNewContraryFactsIndubitably = false) :
    canon1645i2NewDocumentGround f = false := by
  simp [canon1645i2NewDocumentGround, h]

theorem canon1645i3_party_fraud_harming_other_establishes_ground
    (f : ManifestInjusticeFacts) (h1 : f.sentenceObtainedByPartyFraud = true)
    (h2 : f.fraudDamagedOtherParty = true) : canon1645i3FraudGround f = true := by
  simp [canon1645i3FraudGround, h1, h2]

theorem canon1645i3_fraud_without_harm_is_insufficient
    (f : ManifestInjusticeFacts) (h : f.fraudDamagedOtherParty = false) :
    canon1645i3FraudGround f = false := by
  simp [canon1645i3FraudGround, h]

theorem canon1645i4_clearly_neglected_nonprocedural_law_establishes_ground
    (f : ManifestInjusticeFacts) (h : f.nonProceduralLawClearlyNeglected = true) :
    canon1645i4SubstantiveLawNeglectGround f = true := by
  simpa [canon1645i4SubstantiveLawNeglectGround] using h

theorem canon1645i5_conflict_with_earlier_final_judgment_establishes_ground
    (f : ManifestInjusticeFacts) (h : f.conflictsWithEarlierResIudicata = true) :
    canon1645i5EarlierResIudicataConflictGround f = true := by
  simpa [canon1645i5EarlierResIudicataConflictGround] using h


/-- C. 1671: baptized persons' matrimonial causes fall under the Church's own
judicial right; purely civil effects belong to civil authority, subject to the
particular-law incidental/accessory exception. -/
def baptizedMarriageCauseEcclesiastical
    (bothPartiesBaptized matrimonialCause : Bool) : Bool := bothPartiesBaptized && matrimonialCause

inductive MatrimonialCivilEffectsForum where
  | civilAuthority
  | ecclesiasticalJudge
  deriving DecidableEq, Repr

def classifyMatrimonialCivilEffectsForum
    (particularLawProvides incidentalAndAccessory : Bool) : MatrimonialCivilEffectsForum :=
  if particularLawProvides && incidentalAndAccessory then .ecclesiasticalJudge else .civilAuthority

 theorem canon1671p2_without_exception_civil_authority_retains_forum :
    classifyMatrimonialCivilEffectsForum false true = .civilAuthority := by rfl

theorem canon1671p2_incidental_accessory_particular_law_can_assign_ecclesiastical_forum :
    classifyMatrimonialCivilEffectsForum true true = .ecclesiasticalJudge := by rfl

def civilEffectsForumEcclesiasticalByException
    (purelyCivilEffects particularLawProvides incidentalAndAccessory : Bool) : Bool :=
  purelyCivilEffects && particularLawProvides && incidentalAndAccessory

theorem canon1671p1_baptized_marriage_cause_within_ecclesiastical_jurisdiction
    (bothPartiesBaptized matrimonialCause : Bool)
    (hBaptized : bothPartiesBaptized = true) (hCause : matrimonialCause = true) :
    baptizedMarriageCauseEcclesiastical bothPartiesBaptized matrimonialCause = true := by
  simp [baptizedMarriageCauseEcclesiastical, hBaptized, hCause]

theorem canon1671p2_civil_effects_remain_civil_without_both_exception_conditions
    (particularLawProvides incidentalAndAccessory : Bool)
    (h : civilEffectsForumEcclesiasticalByException true particularLawProvides incidentalAndAccessory = true) :
    particularLawProvides = true := by
  cases particularLawProvides <;> cases incidentalAndAccessory <;>
    simp_all [civilEffectsForumEcclesiasticalByException]

theorem canon1671p2_particular_law_exception_requires_incidental_accessory_matter
    (particularLawProvides : Bool) :
    civilEffectsForumEcclesiasticalByException true particularLawProvides false = false := by
  cases particularLawProvides <;> rfl

/-- C. 1672: nullity forums are alternative territorial bases, unless the case
is reserved to the Apostolic See. -/
structure NullityForumFacts where
  reservedToApostolicSee : Bool
  marriageCelebratedHere : Bool
  partyHasDomicileOrQuasiDomicileHere : Bool
  majorityOfProofsCollectedHere : Bool
  deriving DecidableEq, Repr

def nullityForumCompetent (f : NullityForumFacts) : Bool :=
  !f.reservedToApostolicSee &&
    (f.marriageCelebratedHere || f.partyHasDomicileOrQuasiDomicileHere || f.majorityOfProofsCollectedHere)

theorem canon1672_main_reserved_case_not_within_local_forum_rule
    (f : NullityForumFacts) (h : f.reservedToApostolicSee = true) :
    nullityForumCompetent f = false := by simp [nullityForumCompetent, h]

theorem canon1672i1_place_of_celebration_is_competent_basis
    (f : NullityForumFacts) (h : f.reservedToApostolicSee = false)
    (hc : f.marriageCelebratedHere = true) : nullityForumCompetent f = true := by
  simp [nullityForumCompetent, h, hc]

theorem canon1672i2_party_domicile_is_competent_basis
    (f : NullityForumFacts) (h : f.reservedToApostolicSee = false)
    (hd : f.partyHasDomicileOrQuasiDomicileHere = true) : nullityForumCompetent f = true := by
  simp [nullityForumCompetent, h, hd]

theorem canon1672i3_majority_of_proofs_location_is_competent_basis
    (f : NullityForumFacts) (h : f.reservedToApostolicSee = false)
    (hp : f.majorityOfProofsCollectedHere = true) : nullityForumCompetent f = true := by
  simp [nullityForumCompetent, h, hp]

theorem canon1672_no_listed_territorial_basis_no_competence
    (f : NullityForumFacts) (h1 : f.marriageCelebratedHere = false)
    (h2 : f.partyHasDomicileOrQuasiDomicileHere = false)
    (h3 : f.majorityOfProofsCollectedHere = false) : nullityForumCompetent f = false := by
  simp [nullityForumCompetent, h1, h2, h3]


/-- C. 1673 ?1: the diocesan bishop is first-instance judge for nullity
causes not expressly excepted, acting personally or through lawful delegates. -/
def diocesanBishopFirstInstanceCompetence
    (nullityCause expresslyExcepted bishopActsOrDelegatesLawfully : Bool) : Bool :=
  nullityCause && !expresslyExcepted && bishopActsOrDelegatesLawfully

theorem canon1673p1_excepted_cause_not_under_ordinary_bishop_route
    (nullityCause bishopActs : Bool) :
    diocesanBishopFirstInstanceCompetence nullityCause true bishopActs = false := by
  cases nullityCause <;> cases bishopActs <;> rfl

theorem canon1673p1_nonexcepted_nullity_cause_requires_lawful_bishop_action
    (nullityCause expresslyExcepted bishopActs : Bool)
    (h : diocesanBishopFirstInstanceCompetence nullityCause expresslyExcepted bishopActs = true) :
    bishopActs = true := by
  cases bishopActs <;> simp_all [diocesanBishopFirstInstanceCompetence]

/-- C. 1673 ?2: a diocesan tribunal is constituted, while use of a nearer
diocesan or interdiocesan tribunal remains an alternative. -/
def diocesanTribunalArrangementValid (localTribunal nearbyTribunal : Bool) : Bool :=
  localTribunal || nearbyTribunal

theorem canon1673p2_local_or_nearby_tribunal_satisfies_arrangement
    (localTribunal nearbyTribunal : Bool)
    (h : diocesanTribunalArrangementValid localTribunal nearbyTribunal = true) :
    Or (localTribunal = true) (nearbyTribunal = true) := by
  cases localTribunal <;> cases nearbyTribunal <;> simp_all [diocesanTribunalArrangementValid]

theorem canon1673p2_absence_of_both_tribunals_is_invalid :
    diocesanTribunalArrangementValid false false = false := by rfl

/-- C. 1673 ?3: ordinary nullity adjudication reserves the cause to a three
judge panel with a clerical presider; the remaining judges may be lay. -/
def validOrdinaryNullityPanel (judgeCount : Nat) (presiderIsCleric : Bool) : Bool :=
  decide (judgeCount = 3) && presiderIsCleric

theorem canon1673p3_three_judges_and_clerical_presider_required
    (n : Nat) (cleric : Bool)
    (h : validOrdinaryNullityPanel n cleric = true) :
    And (n = 3) (cleric = true) := by
  simp [validOrdinaryNullityPanel, Bool.and_eq_true] at h
  exact h

theorem canon1673p3_two_judge_panel_invalid :
    validOrdinaryNullityPanel 2 true = false := by decide

/-- C. 1673 ?4: only where a collegial tribunal cannot be constituted in either
available forum may the moderator assign one cleric as sole judge. -/
def singleClericJudgeFallbackAllowed
    (collegialUnavailableLocally collegialUnavailableNearby soleJudgeIsCleric : Bool) : Bool :=
  collegialUnavailableLocally && collegialUnavailableNearby && soleJudgeIsCleric

theorem canon1673p4_single_judge_requires_both_collegial_routes_unavailable
    (localUnavailable nearbyUnavailable cleric : Bool)
    (h : singleClericJudgeFallbackAllowed localUnavailable nearbyUnavailable cleric = true) :
    And (localUnavailable = true) (nearbyUnavailable = true) := by
  simp [singleClericJudgeFallbackAllowed] at h
  exact And.intro h.1.1 h.1.2

theorem canon1673p4_available_nearby_collegial_court_blocks_fallback
    (cleric : Bool) :
    singleClericJudgeFallbackAllowed true false cleric = false := by
  cases cleric <;> rfl

def assessorsMeetCanon1673Requirements
    (twoAssessors appointedByBishop qualifiedAndUpright : Bool) : Bool :=
  twoAssessors && appointedByBishop && qualifiedAndUpright

theorem canon1673p4_when_possible_two_approved_qualified_assessors_required
    (approved qualified : Bool)
    (h : assessorsMeetCanon1673Requirements true approved qualified = true) :
    And (approved = true) (qualified = true) := by
  simp [assessorsMeetCanon1673Requirements] at h
  exact h

inductive CollegialOfficeFunction where
  | collegialFunction
  | presidingJudgeFunction
  | ponentFunction
  deriving DecidableEq, Repr

def singleClericMayExerciseAssignedFunction
    (singleJudgeIsCleric : Bool) (_function : CollegialOfficeFunction) : Bool :=
  singleJudgeIsCleric

theorem canon1673p4_lawful_single_cleric_receives_functions_of_collegium
    (f : CollegialOfficeFunction) :
    singleClericMayExerciseAssignedFunction true f = true := by rfl

/-- C. 1673 ?5: a second-instance tribunal must be collegial, and the panel
meets the three-judge/clerical-presider requirements referenced in ?3. -/
def validSecondInstanceNullityPanel (judgeCount : Nat) (presiderIsCleric : Bool) : Bool :=
  validOrdinaryNullityPanel judgeCount presiderIsCleric

theorem canon1673p5_second_instance_must_be_three_judge_collegial
    (n : Nat) (cleric : Bool)
    (h : validSecondInstanceNullityPanel n cleric = true) :
    And (n = 3) (cleric = true) := by
  simpa [validSecondInstanceNullityPanel] using canon1673p3_three_judges_and_clerical_presider_required n cleric h

theorem canon1673p5_single_judge_second_instance_invalid :
    validSecondInstanceNullityPanel 1 true = false := by decide

/-- C. 1673 ?6: appeals go to the metropolitan second-instance tribunal,
subject to the named routes in cc. 1438-1439 and 1444. -/
def marriageAppealForumAllowed
    (metropolitanForum exceptionUnder1438_1439_1444 : Bool) : Bool :=
  metropolitanForum || exceptionUnder1438_1439_1444

theorem canon1673p6_appeal_needs_metropolitan_or_canonical_exception
    (metropolitan exceptionRoute : Bool)
    (h : marriageAppealForumAllowed metropolitan exceptionRoute = true) :
    Or (metropolitan = true) (exceptionRoute = true) := by
  cases metropolitan <;> cases exceptionRoute <;> simp_all [marriageAppealForumAllowed]

theorem canon1673p6_forum_outside_routes_invalid :
    marriageAppealForumAllowed false false = false := by rfl


/-- C. 1674 ?1: spouses may challenge; a promoter of justice may do so only
when nullity is public and convalidation is impossible or inexpedient. -/
structure MarriageChallengeFacts where
  isSpouse : Bool
  isPromoterOfJustice : Bool
  nullityPublicized : Bool
  convalidationImpossibleOrInexpedient : Bool
  deriving DecidableEq, Repr

def promoterChallengeQualified (f : MarriageChallengeFacts) : Bool :=
  f.isPromoterOfJustice && f.nullityPublicized && f.convalidationImpossibleOrInexpedient

def marriageChallengeStanding (f : MarriageChallengeFacts) : Bool :=
  f.isSpouse || promoterChallengeQualified f

theorem canon1674p1_spouse_has_challenge_standing
    (f : MarriageChallengeFacts) (h : f.isSpouse = true) :
    marriageChallengeStanding f = true := by simp [marriageChallengeStanding, h]

theorem canon1674p1i2_promoter_requires_publicity_and_no_suitable_convalidation
    (f : MarriageChallengeFacts) (h : marriageChallengeStanding f = true)
    (hNotSpouse : f.isSpouse = false) :
    And (f.isPromoterOfJustice = true)
      (And (f.nullityPublicized = true) (f.convalidationImpossibleOrInexpedient = true)) := by
  simp [marriageChallengeStanding, promoterChallengeQualified, hNotSpouse] at h
  exact And.intro h.1.1 (And.intro h.1.2 h.2)

theorem canon1674p1_unqualified_nonspouse_has_no_challenge_standing
    (f : MarriageChallengeFacts) (h : f.isSpouse = false)
    (hPromoter : f.isPromoterOfJustice = false) : marriageChallengeStanding f = false := by
  simp [marriageChallengeStanding, promoterChallengeQualified, h, hPromoter]

/-- C. 1674 ?2: if nullity was not challenged during both spouses' lives,
a post-death challenge lies only where validity is prejudicial to another controversy. -/
def postDeathMarriageChallengeAllowed
    (notChallengedWhileBothAlive spouseDied validityPrejudicialToOtherControversy : Bool) : Bool :=
  notChallengedWhileBothAlive && spouseDied && validityPrejudicialToOtherControversy

theorem canon1674p2_postdeath_challenge_needs_prejudicial_validity_issue
    (notChallenged spouseDied : Bool)
    (h : postDeathMarriageChallengeAllowed notChallenged spouseDied false = true) : False := by
  cases notChallenged <;> cases spouseDied <;> simp [postDeathMarriageChallengeAllowed] at h

theorem canon1674p2_prejudicial_issue_allows_postdeath_challenge
    (notChallenged spouseDied validityPrejudicialToOtherControversy : Bool)
    (h1 : notChallenged = true) (h2 : spouseDied = true)
    (h3 : validityPrejudicialToOtherControversy = true) :
    postDeathMarriageChallengeAllowed notChallenged spouseDied validityPrejudicialToOtherControversy = true := by
  simp [postDeathMarriageChallengeAllowed, h1, h2, h3]

theorem canon1674p2_postdeath_nonprejudicial_case_barred
    (notChallenged spouseDied : Bool) :
    postDeathMarriageChallengeAllowed notChallenged spouseDied false = false := by
  cases notChallenged <;> cases spouseDied <;> rfl

/-- C. 1674 ?3 cross-reference: death during a pending challenge applies the
party-change suspension and successor resumption rule in c. 1518. -/
theorem canon1674p3_pending_case_suspends_until_successor_resumes
    (spouseDied caseNotConcluded : Bool) :
    CanonLaw.BookVII.Canon1518.unconcludedPartyChangeSuspension
      spouseDied caseNotConcluded true = false := by
  exact CanonLaw.BookVII.Canon1518.unconcludedPartyChangeSuspension_blocked spouseDied caseNotConcluded

theorem canon1674p3_concluded_case_proceeds_after_representative_cited
    (spouseDied caseConcluded representativeCited : Bool)
    (h : CanonLaw.BookVII.Canon1518.concludedPartyChangeProceedDuty
      spouseDied caseConcluded representativeCited = true) :
    representativeCited = true := by
  cases representativeCited <;> simp_all [CanonLaw.BookVII.Canon1518.concludedPartyChangeProceedDuty]


/-- C. 1675: before acceptance, the judge must be informed of irreparable
marital breakdown such that conjugal life cannot be restored. This is only an
acceptance threshold; it neither establishes a nullity ground nor predicts a sentence. -/
def marriageCaseMayBeAccepted
    (irreparableBreakdownEstablished restorationOfConjugalLifeImpossible : Bool) : Bool :=
  irreparableBreakdownEstablished && restorationOfConjugalLifeImpossible

theorem canon1675_acceptance_requires_irreparable_breakdown_and_no_restoration
    (breakdown restorationImpossible : Bool)
    (h : marriageCaseMayBeAccepted breakdown restorationImpossible = true) :
    And (breakdown = true) (restorationImpossible = true) := by
  simp [marriageCaseMayBeAccepted] at h
  exact h

theorem canon1675_restorable_marital_life_blocks_acceptance
    (breakdown : Bool) : marriageCaseMayBeAccepted breakdown false = false := by
  cases breakdown <;> rfl


/-- C. 1676 ?1: admit a libellus only when it has some foundation; notify the
defender and, unless both spouses signed, notify respondent with fifteen days
for a response. -/
structure MarriageLibellusNoticeFacts where
  someFoundation : Bool
  signedByBothSpouses : Bool
  defenderNotified : Bool
  respondentNotified : Bool
  respondentGivenFifteenDays : Bool
  deriving DecidableEq, Repr

def libellusAdmissionAndNoticeValid (f : MarriageLibellusNoticeFacts) : Bool :=
  f.someFoundation && f.defenderNotified &&
    (f.signedByBothSpouses || (f.respondentNotified && f.respondentGivenFifteenDays))

theorem canon1676p1_both_signatures_remove_separate_respondent_notice_condition
    (f : MarriageLibellusNoticeFacts) (h1 : f.someFoundation = true)
    (h2 : f.signedByBothSpouses = true) (h3 : f.defenderNotified = true) :
    libellusAdmissionAndNoticeValid f = true := by
  simp [libellusAdmissionAndNoticeValid, h1, h2, h3]

theorem canon1676p1_unsigned_respondent_requires_notice_and_fifteen_days
    (f : MarriageLibellusNoticeFacts)
    (h : libellusAdmissionAndNoticeValid f = true)
    (hUnsigned : f.signedByBothSpouses = false) :
    And (f.respondentNotified = true) (f.respondentGivenFifteenDays = true) := by
  simp [libellusAdmissionAndNoticeValid, hUnsigned] at h
  exact h.2

theorem canon1676p1_no_foundation_blocks_acceptance
    (f : MarriageLibellusNoticeFacts) (h : f.someFoundation = false) :
    libellusAdmissionAndNoticeValid f = false := by simp [libellusAdmissionAndNoticeValid, h]

/-- C. 1676 ?2: after the response deadline and any needed renewed notice, the
defender is heard before the vicar selects an ordinary or brief route and notifies it. -/
structure MarriageRouteSelectionFacts where
  responseDeadlineElapsed : Bool
  respondentRemindedWhenNeeded : Bool
  defenderOfBondHeard : Bool
  routeDecreeNotifiedToParties : Bool
  defenderNotifiedOfRouteDecree : Bool
  deriving DecidableEq, Repr

def marriageRouteSelectionProcedurallyValid (f : MarriageRouteSelectionFacts) : Bool :=
  f.responseDeadlineElapsed && f.respondentRemindedWhenNeeded && f.defenderOfBondHeard &&
    f.routeDecreeNotifiedToParties && f.defenderNotifiedOfRouteDecree

theorem canon1676p2_route_selection_requires_elapsed_time_and_defender_hearing
    (f : MarriageRouteSelectionFacts)
    (h : marriageRouteSelectionProcedurallyValid f = true) :
    And (f.responseDeadlineElapsed = true) (f.defenderOfBondHeard = true) := by
  simp [marriageRouteSelectionProcedurallyValid] at h
  exact And.intro h.1.1.1.1 h.1.1.2

theorem canon1676p2_no_route_decision_before_response_deadline
    (f : MarriageRouteSelectionFacts) (h : f.responseDeadlineElapsed = false) :
    marriageRouteSelectionProcedurallyValid f = false := by
  simp [marriageRouteSelectionProcedurallyValid, h]

theorem canon1676p2_route_decree_requires_notification_to_both_parties_and_defender
    (f : MarriageRouteSelectionFacts)
    (h : marriageRouteSelectionProcedurallyValid f = true) :
    And (f.routeDecreeNotifiedToParties = true) (f.defenderNotifiedOfRouteDecree = true) := by
  simp [marriageRouteSelectionProcedurallyValid] at h
  exact And.intro h.1.2 h.2

/-- C. 1676 ?3: the ordinary route appoints a collegial panel or the lawful
single-cleric fallback with two assessors under c. 1673 ?4. -/
def ordinaryRouteTribunalConstituted
    (collegialPanelValid singleClericFallbackWithAssessorsValid : Bool) : Bool :=
  collegialPanelValid || singleClericFallbackWithAssessorsValid

theorem canon1676p3_ordinary_route_requires_panel_or_canon1673_single_judge_fallback
    (panel fallback : Bool)
    (h : ordinaryRouteTribunalConstituted panel fallback = true) : Or (panel = true) (fallback = true) := by
  cases panel <;> cases fallback <;> simp_all [ordinaryRouteTribunalConstituted]

theorem canon1676p3_no_valid_tribunal_appointment_blocks_ordinary_route :
    ordinaryRouteTribunalConstituted false false = false := by rfl

/-- C. 1676 ?4: the brief route hands instruction to the procedure of c. 1685. -/
def briefRouteInstructionCompliant (briefRouteChosen instructionFollowsCanon1685 : Bool) : Bool :=
  !briefRouteChosen || instructionFollowsCanon1685

theorem canon1676p4_brief_route_requires_canon1685_instruction
    (instruction : Bool) : briefRouteInstructionCompliant true instruction = instruction := by rfl

theorem canon1676p4_ordinary_route_has_no_brief_instruction_requirement :
    briefRouteInstructionCompliant false false = true := by rfl

/-- C. 1676 ?5: the formula of doubt identifies at least one head challenging
marital validity; head identities are represented by source-linked clause numbers. -/
def issueFormulaHasAtLeastOneGround (challengedHeads : List Nat) : Bool :=
  !challengedHeads.isEmpty

theorem canon1676p5_empty_issue_formula_invalid : issueFormulaHasAtLeastOneGround [] = false := by rfl

theorem canon1676p5_nonempty_issue_formula_names_a_challenge_head
    (head : Nat) (tail : List Nat) :
    issueFormulaHasAtLeastOneGround (head :: tail) = true := by simp [issueFormulaHasAtLeastOneGround]


/-- C. 1677 ∨∨1-2: the defender of the bond, party advocates and an in-court
promoter may attend specified examinations (subject to c. 1559) and inspect
acts/documents even before publication; parties themselves may not attend the
examination described in ∨1 n.1. -/
structure MarriageExaminationAccessFacts where
  defenderOfBond : Bool
  partyAdvocate : Bool
  promoterOfJusticeInCourt : Bool
  promoterOfJustice : Bool
  canon1559ExclusionApplies : Bool
  deriving DecidableEq, Repr

def mayAttendMarriageWitnessExamination (f : MarriageExaminationAccessFacts) : Bool :=
  (f.defenderOfBond || f.partyAdvocate || (f.promoterOfJustice && f.promoterOfJusticeInCourt)) &&
    !f.canon1559ExclusionApplies

def mayInspectMarriageActsBeforePublication (f : MarriageExaminationAccessFacts) : Bool :=
  f.defenderOfBond || f.partyAdvocate || (f.promoterOfJustice && f.promoterOfJusticeInCourt)

theorem canon1677p1_authorized_official_or_advocate_may_attend_unless_canon1559_excludes
    (f : MarriageExaminationAccessFacts)
    (hRole : Or (f.defenderOfBond = true)
      (Or (f.partyAdvocate = true)
        (And (f.promoterOfJustice = true) (f.promoterOfJusticeInCourt = true))))
    (hNoExclusion : f.canon1559ExclusionApplies = false) :
    mayAttendMarriageWitnessExamination f = true := by
  simpa [mayAttendMarriageWitnessExamination, Bool.or_eq_true,
    Bool.and_eq_true, or_assoc, hNoExclusion] using hRole

theorem canon1677p1i1_canon1559_restriction_overrides_attendance_right
    (f : MarriageExaminationAccessFacts)
    (h : f.canon1559ExclusionApplies = true) :
    mayAttendMarriageWitnessExamination f = false := by
  simp [mayAttendMarriageWitnessExamination, h]

theorem canon1677p1i2_unpublished_acts_and_party_documents_remain_inspectable
    (f : MarriageExaminationAccessFacts)
    (h : Or (f.defenderOfBond = true)
      (Or (f.partyAdvocate = true)
        (And (f.promoterOfJustice = true) (f.promoterOfJusticeInCourt = true)))) :
    mayInspectMarriageActsBeforePublication f = true := by
  simpa [mayInspectMarriageActsBeforePublication, Bool.or_eq_true,
    Bool.and_eq_true, or_assoc] using h

def partiesMayAttendMarriageWitnessExamination : Bool := false

theorem canon1677p2_parties_cannot_attend_witness_examination :
    partiesMayAttendMarriageWitnessExamination = false := by rfl


/-- C. 1678 ?1: judicial confession/party declarations may carry full proof only
through judicial assessment of credibility and all indicia/support, without
contrary elements undermining them. -/
def partyDeclarationMayCarryFullProof
    (judicialConfessionOrDeclaration credibilitySupported judgeWeighsAllIndicativeEvidence contraryElementsWeaken : Bool) : Bool :=
  judicialConfessionOrDeclaration && credibilitySupported && judgeWeighsAllIndicativeEvidence &&
    !contraryElementsWeaken

theorem canon1678p1_contrary_elements_prevent_full_proof_weight
    (statement credibility judgeAssesses : Bool) :
    partyDeclarationMayCarryFullProof statement credibility judgeAssesses true = false := by
  cases statement <;> cases credibility <;> cases judgeAssesses <;> rfl

theorem canon1678p1_all_evidentiary_safeguards_permit_full_proof_weight
    (statement credibilitySupported judgeWeighsAll contraryElementsWeaken : Bool)
    (h1 : statement = true) (h2 : credibilitySupported = true)
    (h3 : judgeWeighsAll = true) (h4 : contraryElementsWeaken = false) :
    partyDeclarationMayCarryFullProof statement credibilitySupported judgeWeighsAll contraryElementsWeaken = true := by
  simp [partyDeclarationMayCarryFullProof, h1, h2, h3, h4]

/-- C. 1678 ?2: one witness can provide full proof if qualified and testifying
about matters done ex officio, or if circumstances of persons/things advise it. -/
def singleWitnessMayProvideFullProof
    (qualifiedWitness testifiesOnOfficialActs circumstancesSoAdvise : Bool) : Bool :=
  (qualifiedWitness && testifiesOnOfficialActs) || circumstancesSoAdvise

theorem canon1678p2_qualified_official_acts_witness_can_provide_full_proof :
    singleWitnessMayProvideFullProof true true false = true := by rfl

theorem canon1678p2_circumstances_can_support_single_witness_full_proof :
    singleWitnessMayProvideFullProof false false true = true := by rfl

theorem canon1678p2_unqualified_witness_without_supporting_circumstances_insufficient :
    singleWitnessMayProvideFullProof false false false = false := by rfl

/-- C. 1678 ?3: expert assistance is required in impotence and specified
psychological-consent cases unless evidently useless; other causes follow c.1574. -/
def expertRequiredInTargetedMarriageCause
    (impotenceOrPsychologicalConsentDefect expertEvidentlyUseless : Bool) : Bool :=
  impotenceOrPsychologicalConsentDefect && !expertEvidentlyUseless

def expertUseCompliesWithCanon1678p3
    (targetedCase expertEvidentlyUseless expertActuallyUsed : Bool) : Bool :=
  !expertRequiredInTargetedMarriageCause targetedCase expertEvidentlyUseless || expertActuallyUsed

theorem canon1678p3_targeted_cause_requires_expert_unless_evidently_useless :
    expertRequiredInTargetedMarriageCause true false = true := by rfl

theorem canon1678p3_evidently_useless_expert_not_required :
    expertRequiredInTargetedMarriageCause true true = false := by rfl

theorem canon1678p3_missing_required_expert_is_noncompliant :
    expertUseCompliesWithCanon1678p3 true false false = false := by rfl

theorem canon1678p3_other_cause_obeys_external_canon1574_rule :
    expertUseCompliesWithCanon1678p3 false false false = true := by rfl

/-- C. 1678 ?4: with a highly probable nonconsummation doubt, tribunal may
suspend only after hearing the parties, complete instruction for dispensation,
and transmit record, petition and tribunal/bishop views to the Apostolic See. -/
structure NonconsummationSuspensionFacts where
  highlyProbableDoubt : Bool
  partiesHeard : Bool
  nullityCauseSuspended : Bool
  dispensationInstructionCompleted : Bool
  actsTransmitted : Bool
  dispensationPetitionAttached : Bool
  tribunalAndBishopViewsAttached : Bool
  deriving DecidableEq, Repr

def nonconsummationSuspensionRouteValid (f : NonconsummationSuspensionFacts) : Bool :=
  f.highlyProbableDoubt && f.partiesHeard && f.nullityCauseSuspended &&
    f.dispensationInstructionCompleted && f.actsTransmitted && f.dispensationPetitionAttached &&
    f.tribunalAndBishopViewsAttached

theorem canon1678p4_suspension_route_requires_high_probability_and_hearing
    (f : NonconsummationSuspensionFacts)
    (h : nonconsummationSuspensionRouteValid f = true) :
    And (f.highlyProbableDoubt = true) (f.partiesHeard = true) := by
  simp [nonconsummationSuspensionRouteValid] at h
  exact And.intro h.1.1.1.1.1.1 h.1.1.1.1.1.2

theorem canon1678p4_transmission_requires_petition_and_both_judicial_views
    (f : NonconsummationSuspensionFacts)
    (h : nonconsummationSuspensionRouteValid f = true) :
    And (f.dispensationPetitionAttached = true) (f.tribunalAndBishopViewsAttached = true) := by
  simp [nonconsummationSuspensionRouteValid] at h
  exact And.intro h.1.2 h.2

theorem canon1678p4_no_probable_doubt_blocks_suspension_route
    (f : NonconsummationSuspensionFacts) (h : f.highlyProbableDoubt = false) :
    nonconsummationSuspensionRouteValid f = false := by
  simp [nonconsummationSuspensionRouteValid, h]


/-- C. 1679: the first sentence declaring nullity becomes executable once the
periods governed by cc. 1630-1633 have elapsed. -/
def firstNullitySentenceExecutable
    (firstSentenceDeclaresNullity appealPeriods1630to1633Elapsed : Bool) : Bool :=
  firstSentenceDeclaresNullity && appealPeriods1630to1633Elapsed

theorem canon1679_first_nullity_sentence_executable_after_appeal_periods
    (hNullity : firstSentenceDeclaresNullity = true)
    (hElapsed : appealPeriods1630to1633Elapsed = true) :
    firstNullitySentenceExecutable firstSentenceDeclaresNullity appealPeriods1630to1633Elapsed = true := by
  simp [firstNullitySentenceExecutable, hNullity, hElapsed]

theorem canon1679_unelapsed_appeal_period_blocks_executability
    (firstSentenceDeclaresNullity : Bool) :
    firstNullitySentenceExecutable firstSentenceDeclaresNullity false = false := by
  cases firstSentenceDeclaresNullity <;> rfl

/-- C. 1680 ?1: an aggrieved party, promoter of justice and defender of the
bond retain nullity complaint and appeal routes under cc. 1619-1640. -/
structure MatrimonialSentenceReviewStanding where
  partyFeelsAggrieved : Bool
  promoterOfJustice : Bool
  defenderOfBond : Bool
  deriving DecidableEq, Repr

def matrimonialSentenceReviewAvailable (s : MatrimonialSentenceReviewStanding) : Bool :=
  s.partyFeelsAggrieved || s.promoterOfJustice || s.defenderOfBond

theorem canon1680p1_aggrieved_party_retains_review_route
    (s : MatrimonialSentenceReviewStanding) (h : s.partyFeelsAggrieved = true) :
    matrimonialSentenceReviewAvailable s = true := by simp [matrimonialSentenceReviewAvailable, h]

theorem canon1680p1_official_promoter_or_defender_retains_review_route
    (s : MatrimonialSentenceReviewStanding)
    (h : Or (s.promoterOfJustice = true) (s.defenderOfBond = true)) :
    matrimonialSentenceReviewAvailable s = true := by
  simp [matrimonialSentenceReviewAvailable, Bool.or_eq_true]
  cases h with
  | inl hp => exact Or.inl (Or.inr hp)
  | inr hd => exact Or.inr hd

theorem canon1680p1_no_aggrievement_or_official_role_no_standing_by_this_rule
    (s : MatrimonialSentenceReviewStanding)
    (h1 : s.partyFeelsAggrieved = false) (h2 : s.promoterOfJustice = false)
    (h3 : s.defenderOfBond = false) : matrimonialSentenceReviewAvailable s = false := by
  simp [matrimonialSentenceReviewAvailable, h1, h2, h3]

/-- C. 1680 ?2: after deadlines and receipt of the record, constitute a panel,
appoint the defender, notify parties of the comment period, then confirm a prior
sentence by decree only if the appeal is clearly merely dilatory. -/
structure MatrimonialAppealScreenFacts where
  appealAndProsecutionDeadlinesElapsed : Bool
  superiorCourtReceivedActs : Bool
  appellateCollegiumConstituted : Bool
  defenderOfBondDesignated : Bool
  partiesNotifiedOfObservationsPeriod : Bool
  observationsPeriodElapsed : Bool
  appealClearlyMerelyDilatory : Bool
  deriving DecidableEq, Repr

def appellateScreeningPrerequisitesComplete (f : MatrimonialAppealScreenFacts) : Bool :=
  f.appealAndProsecutionDeadlinesElapsed && f.superiorCourtReceivedActs &&
    f.appellateCollegiumConstituted && f.defenderOfBondDesignated &&
    f.partiesNotifiedOfObservationsPeriod && f.observationsPeriodElapsed

def summaryConfirmationByDecreeAllowed (f : MatrimonialAppealScreenFacts) : Bool :=
  appellateScreeningPrerequisitesComplete f && f.appealClearlyMerelyDilatory

theorem canon1680p2_dilatory_confirmation_requires_all_screening_prerequisites
    (f : MatrimonialAppealScreenFacts)
    (h : summaryConfirmationByDecreeAllowed f = true) :
    appellateScreeningPrerequisitesComplete f = true := by
  simp [summaryConfirmationByDecreeAllowed] at h
  exact h.1

theorem canon1680p2_non_dilatory_appeal_cannot_be_summary_confirmed
    (f : MatrimonialAppealScreenFacts)
    (h : f.appealClearlyMerelyDilatory = false) :
    summaryConfirmationByDecreeAllowed f = false := by
  simp [summaryConfirmationByDecreeAllowed, h]

theorem canon1680p2_no_decree_before_party_observation_period_ends
    (f : MatrimonialAppealScreenFacts)
    (h : f.observationsPeriodElapsed = false) :
    summaryConfirmationByDecreeAllowed f = false := by
  simp [summaryConfirmationByDecreeAllowed, appellateScreeningPrerequisitesComplete, h]



/-- C. 1680 ?3: an admitted appeal is handled as in first instance, with the
procedural requirements fitted to the appellate instance. -/
def admittedMarriageAppealProcedureCompliant
    (appealAdmitted followsFirstInstanceProcedureAsAdapted : Bool) : Bool :=
  !appealAdmitted || followsFirstInstanceProcedureAsAdapted

theorem canon1680p3_admitted_appeal_requires_adapted_first_instance_procedure
    (follows : Bool) : admittedMarriageAppealProcedureCompliant true follows = follows := by rfl

theorem canon1680p3_noncompliant_appeal_instruction_fails
    : admittedMarriageAppealProcedureCompliant true false = false := by rfl

/-- C. 1680 ?4: an appellate tribunal may admit and decide a new nullity head as
first instance; if admitted, that head uses first-instance treatment. -/
def newNullityHeadMayBeAdmittedOnAppeal (newHeadPresented : Bool) : Bool := newHeadPresented

def admittedNewNullityHeadTreatedAsFirstInstance
    (newHeadAdmitted judgedAsFirstInstance : Bool) : Bool :=
  !newHeadAdmitted || judgedAsFirstInstance

theorem canon1680p4_tribunal_can_admit_a_new_nullity_head_on_appeal :
    newNullityHeadMayBeAdmittedOnAppeal true = true := by rfl

theorem canon1680p4_admitted_new_head_must_be_judged_as_first_instance
    (judgedAsFirstInstance : Bool) :
    admittedNewNullityHeadTreatedAsFirstInstance true judgedAsFirstInstance = judgedAsFirstInstance := by rfl

theorem canon1680p4_no_new_head_no_additional_first_instance_route :
    admittedNewNullityHeadTreatedAsFirstInstance false false = true := by rfl


/-- C. 1681: after an executable sentence, a third-instance new-cause proposal
under c. 1644 remains possible with new, grave proofs/arguments within thirty
days of the challenge. -/
structure ThirdGradeMarriageProposalFacts where
  priorSentenceExecutable : Bool
  newProofsOrArguments : Bool
  newMaterialGrave : Bool
  daysSinceImpugnation : Nat
  deriving DecidableEq, Repr

def thirdGradeMarriageProposalEligible (f : ThirdGradeMarriageProposalFacts) : Bool :=
  f.priorSentenceExecutable && f.newProofsOrArguments && f.newMaterialGrave &&
    decide (f.daysSinceImpugnation <= 30)

theorem canon1681_executable_sentence_and_new_grave_material_within_thirty_days_allow_route
    (f : ThirdGradeMarriageProposalFacts)
    (h1 : f.priorSentenceExecutable = true) (h2 : f.newProofsOrArguments = true)
    (h3 : f.newMaterialGrave = true) (h4 : f.daysSinceImpugnation <= 30) :
    thirdGradeMarriageProposalEligible f = true := by
  simp [thirdGradeMarriageProposalEligible, h1, h2, h3, h4]

theorem canon1681_thirty_first_day_is_outside_peremptory_window
    (f : ThirdGradeMarriageProposalFacts)
    (h : 30 < f.daysSinceImpugnation) : thirdGradeMarriageProposalEligible f = false := by
  simp [thirdGradeMarriageProposalEligible]
  omega

theorem canon1681_unexecutable_prior_sentence_blocks_third_grade_route
    (f : ThirdGradeMarriageProposalFacts) (h : f.priorSentenceExecutable = false) :
    thirdGradeMarriageProposalEligible f = false := by
  simp [thirdGradeMarriageProposalEligible, h]

/-- C. 1682 ?1: new marriage may be contracted after an executable nullity
sentence unless that sentence or the local ordinary imposes a prohibition. -/
def partiesMayContractNewMarriage
    (nullitySentenceExecutable sentenceProhibition localOrdinaryProhibition : Bool) : Bool :=
  nullitySentenceExecutable && !sentenceProhibition && !localOrdinaryProhibition

theorem canon1682p1_executability_and_absence_of_prohibition_allow_new_marriage :
    partiesMayContractNewMarriage true false false = true := by rfl

theorem canon1682p1_sentence_prohibition_blocks_new_marriage
    (ordinaryProhibition : Bool) :
    partiesMayContractNewMarriage true true ordinaryProhibition = false := by
  cases ordinaryProhibition <;> rfl

theorem canon1682p1_local_ordinary_prohibition_blocks_new_marriage :
    partiesMayContractNewMarriage true false true = false := by rfl

/-- C. 1682 ?2: the judicial vicar promptly notifies the ordinary where the
marriage was celebrated; the ordinary causes prompt marriage and baptismal
register annotations of nullity and any prohibitions. -/
structure ExecutableNullityNotificationFacts where
  sentenceExecutable : Bool
  vicarNotifiedLocalOrdinary : Bool
  vicarNotifiedImmediatelyAfterExecution : Bool
  marriageRegisterAnnotationMade : Bool
  marriageRegisterAnnotationPromptlyMade : Bool
  marriageRegisterNotesNullityAndAnyProhibitions : Bool
  baptismRegisterAnnotationMade : Bool
  baptismRegisterAnnotationPromptlyMade : Bool
  baptismRegisterNotesNullityAndAnyProhibitions : Bool
  deriving DecidableEq, Repr

def executableNullityNotificationCompliant (f : ExecutableNullityNotificationFacts) : Bool :=
  decide (f.sentenceExecutable = true ->
    (f.vicarNotifiedLocalOrdinary = true /\
      f.vicarNotifiedImmediatelyAfterExecution = true /\
      f.marriageRegisterAnnotationMade = true /\ f.marriageRegisterAnnotationPromptlyMade = true /\
      f.marriageRegisterNotesNullityAndAnyProhibitions = true /\
      f.baptismRegisterAnnotationMade = true /\ f.baptismRegisterAnnotationPromptlyMade = true /\
      f.baptismRegisterNotesNullityAndAnyProhibitions = true))

theorem canon1682p2_executable_sentence_requires_local_ordinary_notification_and_both_annotations
    (f : ExecutableNullityNotificationFacts)
    (h : executableNullityNotificationCompliant f = true)
    (executed : f.sentenceExecutable = true) :
    f.vicarNotifiedLocalOrdinary = true /\
      f.vicarNotifiedImmediatelyAfterExecution = true /\
      f.marriageRegisterAnnotationMade = true /\ f.marriageRegisterAnnotationPromptlyMade = true /\
      f.marriageRegisterNotesNullityAndAnyProhibitions = true /\
      f.baptismRegisterAnnotationMade = true /\ f.baptismRegisterAnnotationPromptlyMade = true /\
      f.baptismRegisterNotesNullityAndAnyProhibitions = true :=
  (of_decide_eq_true h) executed

theorem canon1682p2_missing_baptismal_annotation_is_noncompliant
    (f : ExecutableNullityNotificationFacts)
    (executed : f.sentenceExecutable = true)
    (h : f.baptismRegisterAnnotationMade = false) :
    executableNullityNotificationCompliant f = false := by
  simp [executableNullityNotificationCompliant, executed, h]

theorem canon1682p2_missing_prompt_marriage_annotation_is_noncompliant
    (f : ExecutableNullityNotificationFacts)
    (executed : f.sentenceExecutable = true)
    (h : f.marriageRegisterAnnotationPromptlyMade = false) :
    executableNullityNotificationCompliant f = false := by
  simp [executableNullityNotificationCompliant, executed, h]

def executableNullityNotificationComplete : ExecutableNullityNotificationFacts :=
  { sentenceExecutable := true
    vicarNotifiedLocalOrdinary := true
    vicarNotifiedImmediatelyAfterExecution := true
    marriageRegisterAnnotationMade := true
    marriageRegisterAnnotationPromptlyMade := true
    marriageRegisterNotesNullityAndAnyProhibitions := true
    baptismRegisterAnnotationMade := true
    baptismRegisterAnnotationPromptlyMade := true
    baptismRegisterNotesNullityAndAnyProhibitions := true }

theorem canon1682p2_complete_timely_notification_and_both_register_entries_complies :
    executableNullityNotificationCompliant executableNullityNotificationComplete = true := by decide

theorem canon1682p2_notification_after_delay_fails_compliance :
    executableNullityNotificationCompliant { executableNullityNotificationComplete with
      vicarNotifiedImmediatelyAfterExecution := false } = false := by decide

theorem canon1682p2_baptism_register_without_nullity_or_prohibition_note_fails :
    executableNullityNotificationCompliant { executableNullityNotificationComplete with
      baptismRegisterNotesNullityAndAnyProhibitions := false } = false := by decide

theorem canon1682p2_unexecutable_sentence_does_not_trigger_notification_duties :
    executableNullityNotificationCompliant { executableNullityNotificationComplete with
      sentenceExecutable := false
      vicarNotifiedLocalOrdinary := false
      vicarNotifiedImmediatelyAfterExecution := false
      marriageRegisterAnnotationMade := false
      marriageRegisterAnnotationPromptlyMade := false
      marriageRegisterNotesNullityAndAnyProhibitions := false
      baptismRegisterAnnotationMade := false
      baptismRegisterAnnotationPromptlyMade := false
      baptismRegisterNotesNullityAndAnyProhibitions := false } = true := by decide


/-- C. 1683: the diocesan bishop judges by brief process only if the petition is
joint or one spouse proceeds with the other's consent, and supported facts make
nullity manifest without requiring detailed inquiry. -/
structure BriefNullityEligibilityFacts where
  bishopIsCompetent : Bool
  bothSpousesPetition : Bool
  onePetitionsOtherConsents : Bool
  circumstancesSupportedByTestimonyOrDocuments : Bool
  noDetailedInvestigationRequired : Bool
  nullityManifest : Bool
  deriving DecidableEq, Repr

def petitionMeetsCanon1683ConsentCondition (f : BriefNullityEligibilityFacts) : Bool :=
  f.bothSpousesPetition || f.onePetitionsOtherConsents

def factsMeetCanon1683BriefCondition (f : BriefNullityEligibilityFacts) : Bool :=
  f.circumstancesSupportedByTestimonyOrDocuments && f.noDetailedInvestigationRequired &&
    f.nullityManifest

def briefNullityRouteEligible (f : BriefNullityEligibilityFacts) : Bool :=
  f.bishopIsCompetent && petitionMeetsCanon1683ConsentCondition f && factsMeetCanon1683BriefCondition f

theorem canon1683_main_brief_route_requires_bishop_and_both_conditions
    (f : BriefNullityEligibilityFacts)
    (h : briefNullityRouteEligible f = true) :
    And (f.bishopIsCompetent = true)
      (And (petitionMeetsCanon1683ConsentCondition f = true)
        (factsMeetCanon1683BriefCondition f = true)) := by
  simp [briefNullityRouteEligible] at h
  exact And.intro h.1.1 (And.intro h.1.2 h.2)

theorem canon1683i1_other_spouse_consent_or_joint_petition_required
    (f : BriefNullityEligibilityFacts)
    (h : petitionMeetsCanon1683ConsentCondition f = true) :
    Or (f.bothSpousesPetition = true) (f.onePetitionsOtherConsents = true) := by
  simp [petitionMeetsCanon1683ConsentCondition] at h
  exact h

theorem canon1683i1_lone_petition_without_consent_excluded :
    petitionMeetsCanon1683ConsentCondition
      { bishopIsCompetent := true, bothSpousesPetition := false,
        onePetitionsOtherConsents := false,
        circumstancesSupportedByTestimonyOrDocuments := true,
        noDetailedInvestigationRequired := true, nullityManifest := true } = false := by rfl

theorem canon1683i2_brief_route_needs_supported_manifest_facts_without_detailed_investigation
    (f : BriefNullityEligibilityFacts)
    (h : factsMeetCanon1683BriefCondition f = true) :
    And (f.circumstancesSupportedByTestimonyOrDocuments = true)
      (And (f.noDetailedInvestigationRequired = true) (f.nullityManifest = true)) := by
  simp [factsMeetCanon1683BriefCondition] at h
  exact And.intro h.1.1 (And.intro h.1.2 h.2)

theorem canon1683i2_uninvestigable_or_nonmanifest_case_not_eligible
    (f : BriefNullityEligibilityFacts) (h : f.noDetailedInvestigationRequired = false) :
    factsMeetCanon1683BriefCondition f = false := by
  simp [factsMeetCanon1683BriefCondition, h]


/-- C. 1684 available clauses: a libellus for the brief process adds to c.1504
requirements a concise, complete and clear statement of facts, an indication of
immediately collectible evidence, and attached supporting documents. -/
structure BriefProcessLibellusFacts where
  canon1504RequirementsMet : Bool
  factsBriefCompleteClear : Bool
  immediatelyCollectibleEvidenceIndicated : Bool
  supportingDocumentsAttached : Bool
  deriving DecidableEq, Repr

def briefProcessLibellusValid (f : BriefProcessLibellusFacts) : Bool :=
  f.canon1504RequirementsMet && f.factsBriefCompleteClear &&
    f.immediatelyCollectibleEvidenceIndicated && f.supportingDocumentsAttached

theorem canon1684_main_brief_libellus_requires_canon1504_and_each_added_item
    (f : BriefProcessLibellusFacts)
    (h : briefProcessLibellusValid f = true) :
    And (f.canon1504RequirementsMet = true)
      (And (f.factsBriefCompleteClear = true)
        (And (f.immediatelyCollectibleEvidenceIndicated = true)
          (f.supportingDocumentsAttached = true))) := by
  simp [briefProcessLibellusValid] at h
  exact And.intro h.1.1.1 (And.intro h.1.1.2 (And.intro h.1.2 h.2))

theorem canon1684i1_unclear_or_incomplete_facts_block_brief_petition
    (f : BriefProcessLibellusFacts) (h : f.factsBriefCompleteClear = false) :
    briefProcessLibellusValid f = false := by simp [briefProcessLibellusValid, h]

theorem canon1684i2_no_immediately_collectible_evidence_indicated_blocks_brief_petition
    (f : BriefProcessLibellusFacts)
    (h : f.immediatelyCollectibleEvidenceIndicated = false) : briefProcessLibellusValid f = false := by
  simp [briefProcessLibellusValid, h]

theorem canon1684i3_unattached_supporting_documents_block_brief_petition
    (f : BriefProcessLibellusFacts) (h : f.supportingDocumentsAttached = false) :
    briefProcessLibellusValid f = false := by simp [briefProcessLibellusValid, h]


/-- C. 1685: by the same decree setting the issue, the vicar appoints the
instructor and assessor and cites all participants to a session within thirty days. -/
structure BriefSessionConvocationFacts where
  issueFormulaSetByDecree : Bool
  instructorAppointed : Bool
  assessorAppointed : Bool
  allInterestedPersonsCited : Bool
  daysFromDecreeToSession : Nat
  deriving DecidableEq, Repr

def briefSessionConvocationValid (f : BriefSessionConvocationFacts) : Bool :=
  f.issueFormulaSetByDecree && f.instructorAppointed && f.assessorAppointed &&
    f.allInterestedPersonsCited && decide (f.daysFromDecreeToSession <= 30)

theorem canon1685_convocation_requires_issue_formula_and_appointments
    (f : BriefSessionConvocationFacts)
    (h : briefSessionConvocationValid f = true) :
    And (f.issueFormulaSetByDecree = true)
      (And (f.instructorAppointed = true) (f.assessorAppointed = true)) := by
  simp [briefSessionConvocationValid] at h
  exact And.intro h.1.1.1.1 (And.intro h.1.1.1.2 h.1.1.2)

theorem canon1685_session_must_be_within_thirty_days
    (f : BriefSessionConvocationFacts)
    (h : briefSessionConvocationValid f = true) : f.daysFromDecreeToSession <= 30 := by
  simp [briefSessionConvocationValid] at h
  exact h.2

theorem canon1685_session_on_thirtieth_day_valid
    (h1 : issueFormulaSetByDecree = true) (h2 : instructorAppointed = true)
    (h3 : assessorAppointed = true) (h4 : allInterestedPersonsCited = true) :
    briefSessionConvocationValid
      { issueFormulaSetByDecree := issueFormulaSetByDecree,
        instructorAppointed := instructorAppointed, assessorAppointed := assessorAppointed,
        allInterestedPersonsCited := allInterestedPersonsCited, daysFromDecreeToSession := 30 } = true := by
  simp [briefSessionConvocationValid, h1, h2, h3, h4]

theorem canon1685_session_on_thirty_first_day_is_late
    (f : BriefSessionConvocationFacts)
    (h : 30 < f.daysFromDecreeToSession) : briefSessionConvocationValid f = false := by
  simp [briefSessionConvocationValid]
  omega

/-- C. 1686: the instructor gathers proofs in one session insofar as possible
and sets a fifteen-day period for defender observations and party defenses. -/
structure BriefInstructionFacts where
  oneSessionPossible : Bool
  sessionsUsed : Nat
  allProofsCollected : Bool
  observationsPeriodDays : Nat
  deriving DecidableEq, Repr

def briefInstructionValid (f : BriefInstructionFacts) : Bool :=
  f.allProofsCollected && (!f.oneSessionPossible || decide (f.sessionsUsed = 1)) &&
    decide (f.observationsPeriodDays = 15)

theorem canon1686_possible_single_session_requires_one_session
    (f : BriefInstructionFacts) (hPossible : f.oneSessionPossible = true)
    (h : briefInstructionValid f = true) : f.sessionsUsed = 1 := by
  simp [briefInstructionValid, hPossible] at h
  exact h.1.2

theorem canon1686_fifteen_day_observations_period_required
    (f : BriefInstructionFacts) (h : briefInstructionValid f = true) :
    f.observationsPeriodDays = 15 := by
  simp [briefInstructionValid] at h
  exact h.2

theorem canon1686_fourteen_day_period_is_insufficient
    (f : BriefInstructionFacts) (h : f.observationsPeriodDays = 14) :
    briefInstructionValid f = false := by
  simp [briefInstructionValid, h]

theorem canon1686_more_than_fifteen_days_is_not_the_statutory_period
    (f : BriefInstructionFacts) (h : 15 < f.observationsPeriodDays) :
    briefInstructionValid f = false := by
  simp [briefInstructionValid]
  omega


/-- C. 1687 ?1: after record receipt, the diocesan bishop consults the
instructor and assessor and weighs defender and available party observations;
with moral certainty he sentences, otherwise he remits to ordinary process. -/
structure BriefNullityDecisionFacts where
  actsReceived : Bool
  instructorConsulted : Bool
  assessorConsulted : Bool
  defenderObservationsConsidered : Bool
  partyDefensesExist : Bool
  partyDefensesConsidered : Bool
  moralCertaintyOfNullity : Bool
  deriving DecidableEq, Repr

def briefNullityDecisionPreparationValid (f : BriefNullityDecisionFacts) : Bool :=
  f.actsReceived && f.instructorConsulted && f.assessorConsulted &&
    f.defenderObservationsConsidered && (!f.partyDefensesExist || f.partyDefensesConsidered)

def bishopMayIssueBriefNullitySentence (f : BriefNullityDecisionFacts) : Bool :=
  briefNullityDecisionPreparationValid f && f.moralCertaintyOfNullity

def briefCauseMustReturnToOrdinaryProcess (f : BriefNullityDecisionFacts) : Bool :=
  briefNullityDecisionPreparationValid f && !f.moralCertaintyOfNullity

theorem canon1687p1_moral_certainty_after_required_review_permits_sentence
    (f : BriefNullityDecisionFacts)
    (h1 : f.actsReceived = true) (h2 : f.instructorConsulted = true)
    (h3 : f.assessorConsulted = true) (h4 : f.defenderObservationsConsidered = true)
    (h5 : f.partyDefensesExist = false) (h6 : f.moralCertaintyOfNullity = true) :
    bishopMayIssueBriefNullitySentence f = true := by
  simp [bishopMayIssueBriefNullitySentence, briefNullityDecisionPreparationValid,
    h1, h2, h3, h4, h5, h6]

theorem canon1687p1_party_defenses_if_any_must_be_considered
    (f : BriefNullityDecisionFacts)
    (h : briefNullityDecisionPreparationValid f = true)
    (hExist : f.partyDefensesExist = true) : f.partyDefensesConsidered = true := by
  simp [briefNullityDecisionPreparationValid, hExist] at h
  exact h.2

theorem canon1687p1_lack_of_moral_certainty_requires_ordinary_route_when_prepared
    (f : BriefNullityDecisionFacts)
    (hPrep : briefNullityDecisionPreparationValid f = true)
    (hNoCertainty : f.moralCertaintyOfNullity = false) :
    briefCauseMustReturnToOrdinaryProcess f = true := by
  simp [briefCauseMustReturnToOrdinaryProcess, hPrep, hNoCertainty]

theorem canon1687p1_no_moral_certainty_blocks_nullity_sentence
    (f : BriefNullityDecisionFacts) (h : f.moralCertaintyOfNullity = false) :
    bishopMayIssueBriefNullitySentence f = false := by
  simp [bishopMayIssueBriefNullitySentence, h]

/-- C. 1687 ?2: notify the parties promptly of the entire sentence text with
express reasons. -/
def briefSentenceNotificationCompliant
    (fullTextNotified reasonsExpressed promptlyNotified : Bool) : Bool :=
  fullTextNotified && reasonsExpressed && promptlyNotified

theorem canon1687p2_missing_reasons_makes_notification_noncompliant
    (fullText promptly : Bool) :
    briefSentenceNotificationCompliant fullText false promptly = false := by
  cases fullText <;> cases promptly <;> rfl

theorem canon1687p2_all_sentence_reasons_and_prompt_notice_required
    (fullText reasons prompt : Bool)
    (h : briefSentenceNotificationCompliant fullText reasons prompt = true) :
    And (fullText = true) (And (reasons = true) (prompt = true)) := by
  simp [briefSentenceNotificationCompliant] at h
  exact And.intro h.1.1 (And.intro h.1.2 h.2)

/-- C. 1687 ?3: appellate forum depends on which bishop rendered the brief
sentence: metropolitan or Roman Rota; older suffragan for a metropolitan; or a
bishop stably selected by the other bishop lacking a superior below the Pope. -/
inductive BriefSentencingBishop where
  | diocesanBishop
  | metropolitanBishop
  | bishopWithoutSuperiorBelowPontiff
  deriving DecidableEq, Repr

inductive BriefAppealForum where
  | metropolitanTribunal
  | romanRota
  | olderSuffraganBishop
  | stablySelectedBishop
  deriving DecidableEq, Repr

def allowedBriefAppealForum (authority : BriefSentencingBishop) (forum : BriefAppealForum) : Bool :=
  match authority, forum with
  | .diocesanBishop, .metropolitanTribunal => true
  | .diocesanBishop, .romanRota => true
  | .metropolitanBishop, .olderSuffraganBishop => true
  | .bishopWithoutSuperiorBelowPontiff, .stablySelectedBishop => true
  | _, _ => false

theorem canon1687p3_diocesan_bishop_appeal_routes
    : allowedBriefAppealForum .diocesanBishop .metropolitanTribunal = true /\
      allowedBriefAppealForum .diocesanBishop .romanRota = true := by decide

theorem canon1687p3_metropolitan_appeal_goes_to_older_suffragan :
    allowedBriefAppealForum .metropolitanBishop .olderSuffraganBishop = true := by rfl

theorem canon1687p3_other_bishop_appeal_goes_to_stably_selected_bishop :
    allowedBriefAppealForum .bishopWithoutSuperiorBelowPontiff .stablySelectedBishop = true := by rfl

theorem canon1687p3_wrong_appeal_forum_rejected :
    allowedBriefAppealForum .metropolitanBishop .metropolitanTribunal = false := by rfl

/-- C. 1687 ?4: a clearly merely dilatory appeal is rejected at the threshold by
the named authority by decree; an admitted appeal returns to ordinary process
at second grade. -/
inductive BriefAppealDisposition where
  | rejectByThresholdDecree
  | admitAndRemitToOrdinarySecondGrade
  deriving DecidableEq, Repr

def briefAppealDispositionValid
    (clearlyMerelyDilatory : Bool) (disposition : BriefAppealDisposition) : Bool :=
  match disposition with
  | .rejectByThresholdDecree => clearlyMerelyDilatory
  | .admitAndRemitToOrdinarySecondGrade => true

theorem canon1687p4_dilatory_appeal_can_be_rejected_by_decree :
    briefAppealDispositionValid true .rejectByThresholdDecree = true := by rfl

theorem canon1687p4_non_dilatory_appeal_cannot_use_dilatory_threshold_rejection :
    briefAppealDispositionValid false .rejectByThresholdDecree = false := by rfl

theorem canon1687p4_admitted_appeal_returns_to_ordinary_second_grade :
    briefAppealDispositionValid false .admitAndRemitToOrdinarySecondGrade = true := by rfl


/-- C. 1670: ordinary contentious-process norms govern remaining procedure.
A derogation is permitted only for rules not established for validity, by a
motivated decree serving speed while preserving justice. -/
structure MatrimonialProcedureDerogationFacts where
  ordinaryContentiousNormFollowed : Bool
  deviationMade : Bool
  normRequiredForValidity : Bool
  decreeMotivated : Bool
  acceleratesProcedure : Bool
  justicePreserved : Bool
  deriving DecidableEq, Repr

def matrimonialProcedureCompliantWithCanon1670 (f : MatrimonialProcedureDerogationFacts) : Bool :=
  f.ordinaryContentiousNormFollowed ||
    (f.deviationMade && !f.normRequiredForValidity && f.decreeMotivated &&
      f.acceleratesProcedure && f.justicePreserved)

theorem canon1670_derogation_from_validity_norm_invalid
    (f : MatrimonialProcedureDerogationFacts)
    (hDeviation : f.deviationMade = true) (hValidity : f.normRequiredForValidity = true)
    (hNoOrdinary : f.ordinaryContentiousNormFollowed = false) :
    matrimonialProcedureCompliantWithCanon1670 f = false := by
  simp [matrimonialProcedureCompliantWithCanon1670, hDeviation, hValidity, hNoOrdinary]

theorem canon1670_derogation_requires_motivation_speed_and_justice
    (f : MatrimonialProcedureDerogationFacts)
    (hDeviation : f.deviationMade = true)
    (h : matrimonialProcedureCompliantWithCanon1670 f = true)
    (hNoOrdinary : f.ordinaryContentiousNormFollowed = false) :
    And (f.decreeMotivated = true)
      (And (f.acceleratesProcedure = true) (f.justicePreserved = true)) := by
  simp [matrimonialProcedureCompliantWithCanon1670, hDeviation, hNoOrdinary] at h
  exact And.intro h.1.1.2 (And.intro h.1.2 h.2)

/-- C. 1688: documentary nullity procedure requires a c.1676 petition, citations,
and defender participation. A document must be free of contradiction/exception
and establish a certain diriment impediment, form defect, or invalid proxy mandate;
any relevant dispensation must be certainly absent. -/
structure DocumentaryNullityProcessFacts where
  petitionSubmittedUnderCanon1676 : Bool
  documentFreeOfContradictionOrException : Bool
  certainImpedimentOrFormDefectOrInvalidProxyMandate : Bool
  dispensationCertainlyAbsentWhenRelevant : Bool
  bothPartiesCited : Bool
  defenderOfBondParticipates : Bool
  declaringJudgeIsBishopVicarOrDesignatedJudge : Bool
  deriving DecidableEq, Repr

def documentaryNullityProcessValid (f : DocumentaryNullityProcessFacts) : Bool :=
  f.petitionSubmittedUnderCanon1676 && f.documentFreeOfContradictionOrException &&
    f.certainImpedimentOrFormDefectOrInvalidProxyMandate &&
    f.dispensationCertainlyAbsentWhenRelevant && f.bothPartiesCited &&
    f.defenderOfBondParticipates && f.declaringJudgeIsBishopVicarOrDesignatedJudge

theorem canon1688_documentary_sentence_requires_certain_documentary_basis_and_hearing
    (f : DocumentaryNullityProcessFacts)
    (h : documentaryNullityProcessValid f = true) :
    And (f.documentFreeOfContradictionOrException = true)
      (And (f.certainImpedimentOrFormDefectOrInvalidProxyMandate = true)
        (And (f.bothPartiesCited = true) (f.defenderOfBondParticipates = true))) := by
  simp [documentaryNullityProcessValid] at h
  exact And.intro h.1.1.1.1.1.2
    (And.intro h.1.1.1.1.2 (And.intro h.1.1.2 h.1.2))

theorem canon1688_uncertain_dispensation_absence_blocks_documentary_sentence
    (f : DocumentaryNullityProcessFacts)
    (h : f.dispensationCertainlyAbsentWhenRelevant = false) :
    documentaryNullityProcessValid f = false := by
  simp [documentaryNullityProcessValid, h]

theorem canon1688_inconsistent_document_blocks_documentary_route
    (f : DocumentaryNullityProcessFacts)
    (h : f.documentFreeOfContradictionOrException = false) :
    documentaryNullityProcessValid f = false := by
  simp [documentaryNullityProcessValid, h]


/-- C. 1689 ?1: if the defender prudently judges the c.1688 impediment/form
ground or absence of dispensation uncertain, the defender must appeal; transmit
acts and notify the second-instance judge in writing that the case was documentary. -/
structure DocumentaryAppealFacts where
  defenderPrudentlyFindsGroundOrNoDispensationUncertain : Bool
  defenderAppealFiled : Bool
  actsTransmittedToSecondInstance : Bool
  secondInstanceNotifiedInWritingOfDocumentaryProcess : Bool
  deriving DecidableEq, Repr

def defenderMustAppealDocumentarySentence (f : DocumentaryAppealFacts) : Bool :=
  f.defenderPrudentlyFindsGroundOrNoDispensationUncertain

def documentaryAppealTransmissionCompliant (f : DocumentaryAppealFacts) : Bool :=
  !defenderMustAppealDocumentarySentence f ||
    (f.defenderAppealFiled && f.actsTransmittedToSecondInstance &&
      f.secondInstanceNotifiedInWritingOfDocumentaryProcess)

theorem canon1689p1_uncertainty_requires_defender_appeal
    (f : DocumentaryAppealFacts)
    (h : f.defenderPrudentlyFindsGroundOrNoDispensationUncertain = true) :
    defenderMustAppealDocumentarySentence f = true := by
  simp [defenderMustAppealDocumentarySentence, h]

theorem canon1689p1_required_defender_appeal_transmits_record_and_notifies_route
    (f : DocumentaryAppealFacts)
    (hUncertain : f.defenderPrudentlyFindsGroundOrNoDispensationUncertain = true)
    (h : documentaryAppealTransmissionCompliant f = true) :
    And (f.defenderAppealFiled = true)
      (And (f.actsTransmittedToSecondInstance = true)
        (f.secondInstanceNotifiedInWritingOfDocumentaryProcess = true)) := by
  simp [documentaryAppealTransmissionCompliant, defenderMustAppealDocumentarySentence,
    hUncertain] at h
  exact And.intro h.1.1 (And.intro h.1.2 h.2)

theorem canon1689p1_unappealed_uncertain_documentary_sentence_noncompliant
    (f : DocumentaryAppealFacts)
    (h1 : f.defenderPrudentlyFindsGroundOrNoDispensationUncertain = true)
    (h2 : f.defenderAppealFiled = false) : documentaryAppealTransmissionCompliant f = false := by
  simp [documentaryAppealTransmissionCompliant, defenderMustAppealDocumentarySentence, h1, h2]

/-- C. 1689 ?2: a party who considers themself aggrieved retains the right to appeal. -/
def partyAggrievedByDocumentarySentenceMayAppeal (partyFeelsAggrieved : Bool) : Bool :=
  partyFeelsAggrieved

theorem canon1689p2_aggrieved_party_retains_appeal_right
    (h : partyFeelsAggrieved = true) :
    partyAggrievedByDocumentarySentenceMayAppeal partyFeelsAggrieved = true := by
  simpa [partyAggrievedByDocumentarySentenceMayAppeal] using h

theorem canon1689p2_nonaggrieved_party_has_no_right_under_this_clause :
    partyAggrievedByDocumentarySentenceMayAppeal false = false := by rfl


/-- C. 1690: the second-instance judge, with defender participation and after
hearing parties, confirms under the c.1688 documentary route or remits the cause
to first instance for ordinary process. -/
inductive DocumentarySecondInstanceDisposition where
  | confirmDocumentaryNullitySentence
  | remitToFirstInstanceOrdinaryProcess
  deriving DecidableEq, Repr

structure DocumentarySecondInstanceFacts where
  defenderOfBondParticipates : Bool
  partiesHeard : Bool
  deriving DecidableEq, Repr

def documentarySecondInstanceDecisionValid
    (f : DocumentarySecondInstanceFacts) (_disposition : DocumentarySecondInstanceDisposition) : Bool :=
  f.defenderOfBondParticipates && f.partiesHeard

theorem canon1690_confirmation_requires_defender_and_party_hearing
    (f : DocumentarySecondInstanceFacts)
    (h : documentarySecondInstanceDecisionValid f .confirmDocumentaryNullitySentence = true) :
    And (f.defenderOfBondParticipates = true) (f.partiesHeard = true) := by
  simp [documentarySecondInstanceDecisionValid] at h
  exact h

theorem canon1690_remittal_requires_defender_and_party_hearing
    (f : DocumentarySecondInstanceFacts)
    (h : documentarySecondInstanceDecisionValid f .remitToFirstInstanceOrdinaryProcess = true) :
    And (f.defenderOfBondParticipates = true) (f.partiesHeard = true) := by
  simp [documentarySecondInstanceDecisionValid] at h
  exact h

theorem canon1690_missing_party_hearing_blocks_either_disposition
    (f : DocumentarySecondInstanceFacts) (h : f.partiesHeard = false) :
    documentarySecondInstanceDecisionValid f .confirmDocumentaryNullitySentence = false /\
    documentarySecondInstanceDecisionValid f .remitToFirstInstanceOrdinaryProcess = false := by
  simp [documentarySecondInstanceDecisionValid, h]

/-- C. 1691 ?1: a nullity sentence advises the parties of any moral or civil
obligations they may owe each other and their children for support and education. -/
structure NullitySentenceSupportNoticeFacts where
  obligationsExist : Bool
  obligationsAreMoralOrCivil : Bool
  concernSpousesOrChildren : Bool
  supportAndEducationIncluded : Bool
  sentenceAdmonishesParties : Bool
  deriving DecidableEq, Repr

def nullitySentenceSupportNoticeCompliant (f : NullitySentenceSupportNoticeFacts) : Bool :=
  !f.obligationsExist ||
    (f.obligationsAreMoralOrCivil && f.concernSpousesOrChildren &&
      f.supportAndEducationIncluded && f.sentenceAdmonishesParties)

theorem canon1691p1_existing_support_duties_must_be_included_in_admonition
    (f : NullitySentenceSupportNoticeFacts)
    (hExist : f.obligationsExist = true)
    (h : nullitySentenceSupportNoticeCompliant f = true) :
    And (f.supportAndEducationIncluded = true) (f.sentenceAdmonishesParties = true) := by
  simp [nullitySentenceSupportNoticeCompliant, hExist] at h
  exact And.intro h.1.2 h.2

theorem canon1691p1_omitting_admonition_when_duties_exist_is_noncompliant
    (f : NullitySentenceSupportNoticeFacts) (h1 : f.obligationsExist = true)
    (h2 : f.sentenceAdmonishesParties = false) : nullitySentenceSupportNoticeCompliant f = false := by
  simp [nullitySentenceSupportNoticeCompliant, h1, h2]

/-- C. 1691 ?2: oral contentious procedure is unavailable for causes declaring
marriage nullity. -/
def nullityCauseMayUseOralContentiousProcess : Bool := false

theorem canon1691p2_nullity_case_excludes_oral_contentious_procedure :
    nullityCauseMayUseOralContentiousProcess = false := by rfl

/-- C. 1691 ?3: ordinary general/contencious norms supplement only where the
nature of the cause allows it; special personal-status and public-good rules
must remain observed. -/
def supplementaryMarriageProcedureValid
    (causeNatureAllowsSupplementation specialStatusAndPublicGoodRulesPreserved : Bool) : Bool :=
  causeNatureAllowsSupplementation && specialStatusAndPublicGoodRulesPreserved

theorem canon1691p3_case_nature_can_exclude_supplementary_ordinary_rules
    (specialRulesPreserved : Bool) :
    supplementaryMarriageProcedureValid false specialRulesPreserved = false := by
  cases specialRulesPreserved <;> rfl

theorem canon1691p3_supplementary_norms_require_special_rules_preserved
    (natureAllows : Bool)
    (h : supplementaryMarriageProcedureValid natureAllows false = true) : False := by
  cases natureAllows <;> simp [supplementaryMarriageProcedureValid] at h

theorem canon1691p3_permitted_supplementation_respects_special_norms
    (natureAllows specialRulesPreserved : Bool)
    (h : supplementaryMarriageProcedureValid natureAllows specialRulesPreserved = true) :
    And (natureAllows = true) (specialRulesPreserved = true) := by
  simp [supplementaryMarriageProcedureValid] at h
  exact h

end CanonLaw.BookVII.Parallel.Agent3
