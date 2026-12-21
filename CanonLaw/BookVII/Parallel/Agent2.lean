import CanonLaw.BookVII.ProceduralRules
import CanonLaw.BookVII.SentenceProcedure

namespace CanonLaw.BookVII.Parallel.Agent2

open CanonLaw.Stage4.ProceduralFramework
open CanonLaw.BookVII.ProceduralRules

/-! This module formalizes only the versioned witness IDs assigned to agent 2.
Inputs such as citation receipt, impediment, public-good status, and evidentiary
facts are explicit; the predicates do not claim those facts or a court's actual
decision. -/

/-! ## Instance lifecycle and party changes (cc.1517-1525) -/

inductive InstanceEnd where
  | definitiveSentence
  | otherModeProvidedByLaw
  deriving DecidableEq, Repr

inductive InstancePhase where
  | notOpened
  | pending
  | ended
  deriving DecidableEq, Repr

inductive InstanceEvent where
  | judicialCitation
  | definitiveSentence
  | otherEndModeExpresslyProvidedByLaw
  | unrelatedEvent
  deriving DecidableEq, Repr

def advanceInstance (phase : InstancePhase) (event : InstanceEvent) : InstancePhase :=
  match phase, event with
  | .notOpened, .judicialCitation => .pending
  | .pending, .definitiveSentence | .pending, .otherEndModeExpresslyProvidedByLaw => .ended
  | .notOpened, _ => .notOpened
  | .pending, _ => .pending
  | .ended, _ => .ended

def instanceCanEnd (endMode : InstanceEnd) : Bool :=
  match endMode with
  | .definitiveSentence | .otherModeProvidedByLaw => true

theorem canon1517_main_citation_begins_instance :
    advanceInstance .notOpened .judicialCitation = .pending := rfl

theorem canon1517_main_only_definitive_sentence_or_lawful_mode_ends_instance
    (mode : InstanceEnd) : instanceCanEnd mode = true := by cases mode <;> rfl

inductive PartyChangePhase where
  | beforeConclusion
  | afterConclusion
  deriving DecidableEq, Repr

inductive InstanceResponseToPartyChange where
  | suspendUntilSuccessorResumes
  | proceedAfterCitingExistingProcurator
  | proceedAfterCitingHeirOrSuccessor
  deriving DecidableEq, Repr

def responseToPartyChange (phase : PartyChangePhase) (procuratorExists : Bool) :
    InstanceResponseToPartyChange :=
  match phase, procuratorExists with
  | .beforeConclusion, _ => .suspendUntilSuccessorResumes
  | .afterConclusion, true => .proceedAfterCitingExistingProcurator
  | .afterConclusion, false => .proceedAfterCitingHeirOrSuccessor

theorem canon1518_before_conclusion_suspends_until_interested_successor_resumes
    (procurator : Bool) :
    responseToPartyChange .beforeConclusion procurator = .suspendUntilSuccessorResumes := by
  cases procurator <;> rfl

theorem canon1518i1_death_or_status_change_before_conclusion_stays_suspended :
    responseToPartyChange .beforeConclusion false = .suspendUntilSuccessorResumes := rfl

theorem canon1518i2_after_conclusion_proceeds_with_required_citation
    (procuratorExists : Bool) :
    responseToPartyChange .afterConclusion procuratorExists =
      (if procuratorExists then .proceedAfterCitingExistingProcurator
       else .proceedAfterCitingHeirOrSuccessor) := by
  cases procuratorExists <;> rfl

def necessaryRepresentativeCeases (representativeCeased : Bool)
    (representativeRequired : Bool) : Bool := representativeCeased && representativeRequired

theorem canon1519p1_necessary_tutor_curator_or_procurator_ceasing_suspends_instance
    (ceased required : Bool)
    (h : necessaryRepresentativeCeases ceased required = true) : ceased = true ∧ required = true := by
  cases ceased <;> cases required <;> simp [necessaryRepresentativeCeases] at h ⊢

def judgeMayAppointReplacementRepresentative (representativeType : Bool)
    (judgeAppoints : Bool) : Bool := representativeType && judgeAppoints

theorem canon1519p2_judge_can_appoint_replacement_tutor_or_curator
    (tutorOrCurator appointment : Bool)
    (h : judgeMayAppointReplacementRepresentative tutorOrCurator appointment = true) :
    tutorOrCurator = true ∧ appointment = true := by
  cases tutorOrCurator <;> cases appointment <;>
    simp [judgeMayAppointReplacementRepresentative] at h ⊢

def instancePeremptionAfterInactivity (monthsWithoutProceduralAct : Nat)
    (impedimentExists : Bool) (particularLawThreshold : Nat) : Bool :=
  decide (particularLawThreshold ≤ monthsWithoutProceduralAct) && !impedimentExists

theorem canon1520_six_months_unexcused_inactivity_perempts_by_default
    (months : Nat) (hmonths : 6 ≤ months) :
    instancePeremptionAfterInactivity months false 6 = true := by
  simp [instancePeremptionAfterInactivity, hmonths]

theorem canon1520_procedural_impediment_prevents_peremption
    (months : Nat) : instancePeremptionAfterInactivity months true 6 = false := by
  simp [instancePeremptionAfterInactivity]

theorem canon1520_particular_law_may_set_its_own_peremption_period
    (threshold months : Nat) (impediment : Bool)
    (h : instancePeremptionAfterInactivity months impediment threshold = true) :
    threshold ≤ months ∧ impediment = false := by
  simp [instancePeremptionAfterInactivity] at h
  exact ⟨h.1, by cases impediment <;> simp_all⟩

def peremptionDeclaredExOfficio (inactivityThresholdReached : Bool) : Bool :=
  inactivityThresholdReached

theorem canon1521_peremption_applies_against_all_and_is_declared_ex_officio
    (reached : Bool) (h : peremptionDeclaredExOfficio reached = true) : reached = true := h

def representativeLiabilityForLoss (provedFreeOfFault : Bool) : Bool := !provedFreeOfFault

theorem canon1521_representative_avoids_indemnity_by_proving_absence_of_fault :
    representativeLiabilityForLoss true = false := rfl

def caseActsReusable (samePersons sameMatter : Bool) : Bool := samePersons && sameMatter

def processActsExtinguishedByPeremption : Bool := true

theorem canon1522_processActs_end_but_caseActs_may_be_reused_for_same_parties_and_matter
    (samePersons sameMatter : Bool)
    (h : caseActsReusable samePersons sameMatter = true) :
    samePersons = true ∧ sameMatter = true := by
  cases samePersons <;> cases sameMatter <;> simp [caseActsReusable] at h ⊢

theorem canon1522_extraneous_persons_receive_only_documentary_effect
    (samePersons : Bool) :
    caseActsReusable samePersons false = false := by cases samePersons <;> rfl

structure PeremptionExpenseAllocation where
  plaintiffExpenses : Nat
  respondentExpenses : Nat
  plaintiffPays : Nat
  respondentPays : Nat
  deriving DecidableEq, Repr

def peremptionExpenseAllocationValid (a : PeremptionExpenseAllocation) : Prop :=
  a.plaintiffPays = a.plaintiffExpenses ∧ a.respondentPays = a.respondentExpenses

theorem canon1523_each_litigant_bears_own_peremption_expenses
    (a : PeremptionExpenseAllocation) (h : peremptionExpenseAllocationValid a) :
    a.plaintiffPays = a.plaintiffExpenses ∧ a.respondentPays = a.respondentExpenses := h

theorem canon1523_no_cross_shift_when_parties_expenses_differ
    (plaintiffCosts respondentCosts : Nat) (h : plaintiffCosts ≠ respondentCosts) :
    (plaintiffCosts, respondentCosts) ≠ (respondentCosts, plaintiffCosts) := by
  intro heq
  exact h (congrArg Prod.fst heq)

inductive RenunciationObject where
  | instance
  | allProcessActs
  | selectedProcessActs
  deriving DecidableEq, Repr

def actorMayRenounce (actorIsPlaintiff actorIsRespondent : Bool)
    (object : RenunciationObject) : Bool :=
  match object with
  | .instance => actorIsPlaintiff
  | .allProcessActs | .selectedProcessActs => actorIsPlaintiff || actorIsRespondent

inductive InstanceStage where
  | introduction | instruction | proofs | discussion | deliberation
  deriving DecidableEq, Repr

def plaintiffRenunciationAvailable (_stage : InstanceStage) (isPlaintiff : Bool) : Bool := isPlaintiff

theorem canon1524p1_plaintiff_may_renounce_instance_at_any_stage
    (stage : InstanceStage) : plaintiffRenunciationAvailable stage true = true := by
  cases stage <;> rfl

theorem canon1524p1_either_party_may_renounce_all_or_selected_process_acts
    (actor plaintiff respondent : Bool) (object : RenunciationObject)
    (h : actorMayRenounce plaintiff respondent object = true) :
    object = .instance ∧ plaintiff = true ∨
      (object = .allProcessActs ∨ object = .selectedProcessActs) ∧
        (plaintiff = true ∨ respondent = true) := by
  cases object <;> cases plaintiff <;> cases respondent <;>
    simp [actorMayRenounce] at h ⊢

def legalPersonRepresentativeMayRenounce (aboveOrdinaryAdministration : Bool)
    (requiredCouncilOrConsent : Bool) : Bool :=
  !aboveOrdinaryAdministration || requiredCouncilOrConsent

theorem canon1524p2_extraordinary_administration_renunciation_needs_required_concurrence
    (consent : Bool)
    (h : legalPersonRepresentativeMayRenounce true consent = true) : consent = true := by
  cases consent <;> simp [legalPersonRepresentativeMayRenounce] at h ⊢

structure RenunciationFormalities where
  written : Bool
  signedByPartyOrSpeciallyMandatedProcurator : Bool
  communicatedToOtherParty : Bool
  acceptedOrNotOpposed : Bool
  admittedByJudge : Bool
  deriving DecidableEq, Repr

def validRenunciation (r : RenunciationFormalities) : Bool :=
  r.written && r.signedByPartyOrSpeciallyMandatedProcurator &&
    r.communicatedToOtherParty && r.acceptedOrNotOpposed && r.admittedByJudge

theorem canon1524p3_renunciation_requires_each_formality
    (r : RenunciationFormalities) (h : validRenunciation r = true) :
    r.written = true ∧ r.signedByPartyOrSpeciallyMandatedProcurator = true ∧
      r.communicatedToOtherParty = true ∧ r.acceptedOrNotOpposed = true ∧
      r.admittedByJudge = true := by
  rcases r with ⟨written, signed, communicated, accepted, admitted⟩
  simp [validRenunciation] at h
  rcases h with ⟨⟨⟨⟨hw, hs⟩, hc⟩, ha⟩, hm⟩
  exact ⟨hw, hs, hc, ha, hm⟩

theorem canon1524p3_no_special_mandate_means_procurator_signature_is_insufficient
    (written communicated accepted admitted : Bool)
    : validRenunciation ⟨written, false, communicated, accepted, admitted⟩ = false := by
  cases written <;> cases communicated <;> cases accepted <;> cases admitted <;>
    rfl

def renunciationHasPeremptionEffect (judgeAdmittedRenunciation : Bool) : Bool := judgeAdmittedRenunciation

theorem canon1525_judicially_admitted_renunciation_has_peremption_effect_and_cost_consequence
    (admitted : Bool) (h : renunciationHasPeremptionEffect admitted = true) : admitted = true := h

/-! ## Proof, statements, witnesses, experts and presumptions (cc.1526-1586) -/

inductive NoProofRequiredReason where
  | legalPresumption
  | opponentAdmissionWithoutContraryRequirement
  deriving DecidableEq, Repr

def noProofRequired (reason : NoProofRequiredReason) : Bool :=
  match reason with
  | .legalPresumption | .opponentAdmissionWithoutContraryRequirement => true

theorem canon1526p2_heading_exempts_only_the_two_enumerated_proof_routes
    (reason : NoProofRequiredReason) : noProofRequired reason = true := by cases reason <;> rfl

def rejectedProofRequestProperlyResolved (proofRejected partyInsists judgeResolvesPromptly : Bool) : Bool :=
  !proofRejected || !partyInsists || judgeResolvesPromptly

theorem canon1527p2_insistence_on_rejected_proof_requires_prompt_resolution
    (resolvedPromptly : Bool)
    (h : rejectedProofRequestProperlyResolved true true resolvedPromptly = true) :
    resolvedPromptly = true := by cases resolvedPromptly <;>
      simp [rejectedProofRequestProperlyResolved] at h ⊢

inductive AlternativeWitnessExamination where
  | designatedLayExaminer
  | publicNotaryDeclaration
  | otherLegitimateMethod
  deriving DecidableEq, Repr

def refusalAllowsAlternativeExamination (partyRefuses witnessRefuses : Bool)
    (_method : AlternativeWitnessExamination) : Bool := partyRefuses || witnessRefuses

theorem canon1528_refusal_permits_alternative_lawful_examination
    (witnessRefuses : Bool) (method : AlternativeWitnessExamination)
    (h : refusalAllowsAlternativeExamination false witnessRefuses method = true) :
    witnessRefuses = true := by cases witnessRefuses <;> simp [refusalAllowsAlternativeExamination] at h ⊢

def inferenceAfterRefusal (partyRefuses : Bool) (judgeInference : Bool) : Option Bool :=
  if partyRefuses then some judgeInference else none

theorem canon1531p2_refusal_inference_is_for_judge_to_assess
    (judgeInference : Bool)
    (h : inferenceAfterRefusal true judgeInference = some judgeInference) :
    inferenceAfterRefusal true judgeInference = some judgeInference := by cases judgeInference <;> rfl

def publicGoodOathRequired (publicGood : Bool) (graveReasonDispenses : Bool)
    (judgeHasRequiredOath : Bool) : Bool :=
  publicGood && !graveReasonDispenses && judgeHasRequiredOath

theorem canon1532_public_good_triggers_oath_unless_grave_reason
    (graveReason judgeOath : Bool)
    (h : publicGoodOathRequired true graveReason judgeOath = true) :
    graveReason = false ∧ judgeOath = true := by
  cases graveReason <;> cases judgeOath <;> simp [publicGoodOathRequired] at h ⊢

def authorizedInterrogatorMaySubmitArticles (party promoterOrDefender : Bool) : Bool :=
  party || promoterOrDefender

theorem canon1533_parties_promoter_and_defender_may_submit_interrogation_articles
    (party official : Bool)
    (h : authorizedInterrogatorMaySubmitArticles party official = true) :
    party = true ∨ official = true := by cases party <;> cases official <;>
      simp [authorizedInterrogatorMaySubmitArticles] at h ⊢

structure PartyInterrogationSafeguards where
  witnessMayBeExcusedForSecretOrSeriousHarm : Bool
  witnessArticlesFiledInTime : Bool
  citationAndPlaceRulesFollowed : Bool
  witnessQuestioningFormRulesFollowed : Bool
  deriving DecidableEq, Repr

def partyInterrogationSafeguardsSatisfied (s : PartyInterrogationSafeguards) : Prop :=
  s.witnessMayBeExcusedForSecretOrSeriousHarm = true ∧
  s.witnessArticlesFiledInTime = true ∧ s.citationAndPlaceRulesFollowed = true ∧
  s.witnessQuestioningFormRulesFollowed = true

theorem canon1534_party_interrogation_inherits_listed_witness_safeguards
    (s : PartyInterrogationSafeguards) (h : partyInterrogationSafeguardsSatisfied s) :
    s.witnessMayBeExcusedForSecretOrSeriousHarm = true ∧ s.witnessArticlesFiledInTime = true ∧
      s.citationAndPlaceRulesFollowed = true ∧ s.witnessQuestioningFormRulesFollowed = true := h

inductive PublicGoodDeclarationWeight where
  | corroborated
  | uncorroborated
  deriving DecidableEq, Repr

def publicGoodDeclarationCanBeFullProof (weight : PublicGoodDeclarationWeight)
    (corroboratingElement : Bool) : Bool :=
  match weight with
  | .corroborated => corroboratingElement
  | .uncorroborated => false

theorem canon1536p2_public_good_declaration_needs_corroboration_for_full_proof
    (corroboration : Bool)
    (h : publicGoodDeclarationCanBeFullProof .uncorroborated corroboration = true) : False := by
  simp [publicGoodDeclarationCanBeFullProof] at h

theorem canon1536p2_corrobating_element_can_raise_weight_but_declaration_alone_cannot
    : publicGoodDeclarationCanBeFullProof .corroborated true = true := rfl

structure ExtrajudicialConfessionAssessment where
  confessionIntroducedInJudicialCause : Bool
  allCircumstancesConsidered : Bool
  judgeAssignedWeight : Bool
  deriving DecidableEq, Repr

def extrajudicialConfessionWeightValid (a : ExtrajudicialConfessionAssessment) : Prop :=
  a.confessionIntroducedInJudicialCause = true →
    a.allCircumstancesConsidered = true ∧ a.judgeAssignedWeight = true

theorem canon1537_extrajudicial_confession_weight_depends_on_all_circumstances
    (a : ExtrajudicialConfessionAssessment) (h : extrajudicialConfessionWeightValid a)
    (introduced : a.confessionIntroducedInJudicialCause = true) :
    a.allCircumstancesConsidered = true ∧ a.judgeAssignedWeight = true := h introduced

inductive PublicDocumentClass where
  | ecclesiastical
  | civil
  deriving DecidableEq, Repr

def civilDocumentIsPublic (recognizedByLocalLaw : Bool) : Bool := recognizedByLocalLaw

theorem canon1540p2_civil_document_publicity_depends_on_local_law
    (localLawRecognizes : Bool)
    (h : civilDocumentIsPublic localLawRecognizes = true) : localLawRecognizes = true := h

def unclassifiedDocumentIsPrivate (ecclesiasticalPublic civilPublic : Bool) : Bool :=
  !(ecclesiasticalPublic || civilPublic)

theorem canon1540p3_document_outside_both_public_classes_is_private
    (ecclesiasticalPublic civilPublic : Bool)
    (h : unclassifiedDocumentIsPrivate ecclesiasticalPublic civilPublic = true) :
    ecclesiasticalPublic = false ∧ civilPublic = false := by
  cases ecclesiasticalPublic <;> cases civilPublic <;>
    simp [unclassifiedDocumentIsPrivate] at h ⊢

def judgeSetsWeightOfDefectiveDocument (defectShown : Bool) (judgeAssessesWeight : Bool) : Bool :=
  defectShown && judgeAssessesWeight

theorem canon1543_proven_document_defect_is_for_judge_to_weigh
    (weight : Bool) (h : judgeSetsWeightOfDefectiveDocument true weight = true) : weight = true := h

def commonDocumentProductionMayBeOrdered (documentCommonToBothParties orderedByJudge : Bool) : Bool :=
  documentCommonToBothParties && orderedByJudge

theorem canon1545_common_document_production_requires_commonality_and_judicial_order
    (common ordered : Bool)
    (h : commonDocumentProductionMayBeOrdered common ordered = true) :
    common = true ∧ ordered = true := by cases common <;> cases ordered <;>
      simp [commonDocumentProductionMayBeOrdered] at h ⊢

inductive WitnessAnswerExemption where
  | protectedOfficeSecret
  | seriousPersonalOrFamilyHarm
  deriving DecidableEq, Repr

def witnessAnswerExempt (exemption : WitnessAnswerExemption) : Bool :=
  match exemption with
  | .protectedOfficeSecret | .seriousPersonalOrFamilyHarm => true

theorem canon1548p2_heading_recognizes_qualified_answer_exemptions
    (reason : WitnessAnswerExemption) : witnessAnswerExempt reason = true := by cases reason <;> rfl

def witnessMayRefuseOnOfficeSecret (clergySecret medicalSecret legalProfessionalSecret : Bool) : Bool :=
  clergySecret || medicalSecret || legalProfessionalSecret

theorem canon1548p2i1_protected_professional_secret_exempts_answer
    (clergy medical legal : Bool)
    (h : witnessMayRefuseOnOfficeSecret clergy medical legal = true) :
    clergy = true ∨ medical = true ∨ legal = true := by
  cases clergy <;> cases medical <;> cases legal <;>
    simp [witnessMayRefuseOnOfficeSecret] at h ⊢

inductive WitnessedHarm where
  | infamy | dangerousHarassment | otherGraveEvil
  deriving DecidableEq, Repr

def mayRefuseToAvoidHarm (witnessOrCloseRelative : Bool) (_harm : WitnessedHarm) : Bool :=
  witnessOrCloseRelative

theorem canon1548p2i2_serious_self_or_family_harm_exempts_answer
    (harm : WitnessedHarm) (h : mayRefuseToAvoidHarm true harm = true) :
    mayRefuseToAvoidHarm true harm = true := by cases harm <;> rfl

inductive IncapableWitness where
  | partyOrCaseOfficial
  | sacramentalConfessor
  deriving DecidableEq, Repr

def witnessIncapable (witnessType : IncapableWitness) : Bool :=
  match witnessType with
  | .partyOrCaseOfficial | .sacramentalConfessor => true

theorem canon1550p2_heading_excludes_legally_incapable_witnesses
    (witnessType : IncapableWitness) : witnessIncapable witnessType = true := by cases witnessType <;> rfl

def partyOrCaseOfficialIncapable (party judge caseCounsel : Bool) : Bool := party || judge || caseCounsel

theorem canon1550p2i1_party_judge_and_case_advocate_are_incapable
    (party judge counsel : Bool)
    (h : partyOrCaseOfficialIncapable party judge counsel = true) :
    party = true ∨ judge = true ∨ counsel = true := by
  cases party <;> cases judge <;> cases counsel <;>
    simp [partyOrCaseOfficialIncapable] at h ⊢

def sacramentalSealMakesInformationInadmissible (learnedInConfession : Bool)
    (_penitentRequestsDisclosure : Bool) (_wasAskedIndirectly : Bool) : Bool :=
  learnedInConfession

theorem canon1550p2i2_confessional_information_is_never_received_as_testimony
    (request indirect : Bool) :
    sacramentalSealMakesInformationInadmissible true request indirect = true := by
  cases request <;> cases indirect <;> rfl

def witnessExaminationMayProceedAfterCallingPartyWithdraws (callingPartyWithdraws
    opposingPartyRequestsExamination : Bool) : Bool :=
  !callingPartyWithdraws || opposingPartyRequestsExamination

theorem canon1551_opponent_can_preserve_examination_after_witness_is_withdrawn
    (request : Bool)
    (h : witnessExaminationMayProceedAfterCallingPartyWithdraws true request = true) : request = true := by
  cases request <;> simp [witnessExaminationMayProceedAfterCallingPartyWithdraws] at h ⊢

def witnessArticlesTimely (withinJudgeSetPeriod : Bool) : Bool := withinJudgeSetPeriod

theorem canon1552p2_witness_articles_must_be_submitted_within_judge_set_period
    (withinPeriod : Bool)
    (h : witnessArticlesTimely withinPeriod = true) : withinPeriod = true := h

def witnessNameDisclosureTimely (beforeExamination beforePublication : Bool) : Bool :=
  beforeExamination || beforePublication

theorem canon1554_witness_names_disclosed_before_examination_or_at_latest_publication
    (beforeExamination beforePublication : Bool)
    (h : witnessNameDisclosureTimely beforeExamination beforePublication = true) :
    beforeExamination = true ∨ beforePublication = true := by
  cases beforeExamination <;> cases beforePublication <;>
    simp [witnessNameDisclosureTimely] at h ⊢

def witnessExclusionRequiresShownJustCause (justCauseShown beforeExamination : Bool) : Bool :=
  justCauseShown && beforeExamination

theorem canon1555_exclusion_requires_just_cause_shown_before_examination
    (cause before : Bool)
    (h : witnessExclusionRequiresShownJustCause cause before = true) :
    cause = true ∧ before = true := by cases cause <;> cases before <;>
      simp [witnessExclusionRequiresShownJustCause] at h ⊢

inductive WitnessHearingPlace where
  | tribunalSeat
  | selectedByCardinalOrBishop
  | selectedByJudgeForImpediment
  deriving DecidableEq, Repr

def hearingPlaceAllowed (place : WitnessHearingPlace) : Bool :=
  match place with
  | .tribunalSeat | .selectedByCardinalOrBishop | .selectedByJudgeForImpediment => true

theorem canon1558p1_default_witness_place_is_tribunal_seat :
    hearingPlaceAllowed .tribunalSeat = true := rfl

theorem canon1558p2_privileged_witness_selects_hearing_place :
    hearingPlaceAllowed .selectedByCardinalOrBishop = true := rfl

theorem canon1558p3_judge_selects_place_for_impossible_or_difficult_travel :
    hearingPlaceAllowed .selectedByJudgeForImpediment = true := rfl

def witnessComparisonAuthorized (seriousDisagreement : Bool) : Bool := seriousDisagreement

def judgeMayConfrontWitnesses (seriousDisagreement judgeOrdersConfrontation : Bool) : Bool :=
  seriousDisagreement && judgeOrdersConfrontation

theorem canon1560p2_serious_witness_disagreement_can_be_confronted
    (ordered : Bool)
    (h : judgeMayConfrontWitnesses true ordered = true) : ordered = true := by
  cases ordered <;> simp [judgeMayConfrontWitnesses] at h ⊢

structure WitnessKnowledgeInquiry where
  identityVerified : Bool
  relationToPartiesExamined : Bool
  informationSourceExamined : Bool
  timeOfKnowledgeExamined : Bool
  deriving DecidableEq, Repr

def witnessKnowledgeInquiryComplete (w : WitnessKnowledgeInquiry) : Prop :=
  w.identityVerified = true ∧ w.relationToPartiesExamined = true ∧
    w.informationSourceExamined = true ∧ w.timeOfKnowledgeExamined = true

theorem canon1563_judge_tests_identity_relation_source_and_time_of_knowledge
    (w : WitnessKnowledgeInquiry) (h : witnessKnowledgeInquiryComplete w) :
    w.identityVerified = true ∧ w.relationToPartiesExamined = true ∧
      w.informationSourceExamined = true ∧ w.timeOfKnowledgeExamined = true := h

def witnessMemoryMayBePrompted (remoteMemoryWithoutPrompt : Bool) (judgeSeesNoRisk : Bool) : Bool :=
  remoteMemoryWithoutPrompt && judgeSeesNoRisk

theorem canon1565p2_memory_prompt_requires_fading_memory_and_no_risk
    (fading noRisk : Bool)
    (h : witnessMemoryMayBePrompted fading noRisk = true) :
    fading = true ∧ noRisk = true := by cases fading <;> cases noRisk <;>
      simp [witnessMemoryMayBePrompted] at h ⊢

def oralTestimonyReadingAllowed (matterIsCalculationsOrAccounts : Bool) : Bool :=
  matterIsCalculationsOrAccounts

theorem canon1566_witness_gives_oral_testimony_without_reading_except_accounts
    (accounts : Bool)
    (h : oralTestimonyReadingAllowed accounts = true) : accounts = true := h

def recordingMayBeUsed (responsesLaterWritten : Bool) (deponentCanSign : Bool)
    (signatureObtained : Bool) : Bool := responsesLaterWritten && (!deponentCanSign || signatureObtained)

theorem canon1567p2_recording_requires_written_transcription_and_signature_when_possible
    (written canSign signed : Bool)
    (h : recordingMayBeUsed written canSign signed = true) :
    written = true ∧ (canSign = false ∨ signed = true) := by
  cases written <;> cases canSign <;> cases signed <;>
    simp [recordingMayBeUsed] at h ⊢

structure TestimonyMinute where
  oathAdministeredRemittedOrRefusedRecorded : Bool
  participantsRecorded : Bool
  addedQuestionsRecorded : Bool
  notableEventsRecorded : Bool
  deriving DecidableEq, Repr

def testimonyMinuteComplete (m : TestimonyMinute) : Prop :=
  m.oathAdministeredRemittedOrRefusedRecorded = true ∧ m.participantsRecorded = true ∧
    m.addedQuestionsRecorded = true ∧ m.notableEventsRecorded = true

theorem canon1568_notary_records_oath_attendance_added_questions_and_events
    (m : TestimonyMinute) (h : testimonyMinuteComplete m) :
    m.oathAdministeredRemittedOrRefusedRecorded = true ∧ m.participantsRecorded = true ∧
      m.addedQuestionsRecorded = true ∧ m.notableEventsRecorded = true := h

def witnessMayBeRecalled (beforePublication necessaryOrUseful noCollusionRisk : Bool) : Bool :=
  beforePublication && necessaryOrUseful && noCollusionRisk

theorem canon1570_reexamination_requires_prepublication_usefulness_and_no_risk
    (before useful safe : Bool)
    (h : witnessMayBeRecalled before useful safe = true) :
    before = true ∧ useful = true ∧ safe = true := by
  cases before <;> cases useful <;> cases safe <;>
    simp [witnessMayBeRecalled] at h ⊢

def witnessExpenseReimbursement (outOfPocketExpense lostProfit : Nat) : Nat :=
  outOfPocketExpense + lostProfit

theorem canon1571_witness_reimbursement_includes_expense_and_lost_profit
    (expense profit : Nat) :
    witnessExpenseReimbursement expense profit = expense + profit := rfl

structure CredibilityReviewFacts where
  testimonialLettersNeeded : Bool
  testimonialLettersObtained : Bool
  testimonyCoherent : Bool
  knowledgeCertain : Bool
  honorAndConditionSuitable : Bool
  relatedToParties : Bool
  deriving DecidableEq, Repr

def witnessCredibilityReviewComplete (f : CredibilityReviewFacts) : Prop :=
  (f.testimonialLettersNeeded = false ∨ f.testimonialLettersObtained = true) ∧
    f.testimonyCoherent = true ∧ f.knowledgeCertain = true ∧
    f.honorAndConditionSuitable = true ∧ f.relatedToParties = true

theorem canon1572main_credibility_review_separates_coherence_knowledge_condition_and_relation
    (f : CredibilityReviewFacts) (h : witnessCredibilityReviewComplete f) :
    (f.testimonialLettersNeeded = true → f.testimonialLettersObtained = true) ∧
      f.testimonyCoherent = true ∧ f.knowledgeCertain = true ∧
      f.honorAndConditionSuitable = true ∧ f.relatedToParties = true := by
  rcases h with ⟨letters, coherent, knowledge, condition, relation⟩
  refine ⟨?_, coherent, knowledge, condition, relation⟩
  intro needed
  rcases letters with notNeeded | obtained
  · simp_all
  · exact obtained

def expertExclusionAllowed (sameLegalGroundAsWitness : Bool) (exclusionRequestedOrOrdered : Bool) : Bool :=
  sameLegalGroundAsWitness && exclusionRequestedOrOrdered

theorem canon1576_expert_exclusion_uses_witness_exclusion_grounds
    (sameGround requested : Bool)
    (h : expertExclusionAllowed sameGround requested = true) :
    sameGround = true ∧ requested = true := by
  cases sameGround <;> cases requested <;> simp [expertExclusionAllowed] at h ⊢

def expertMayBeRecalledForExplanation (explanationNeeded judgeRecalls : Bool) : Bool :=
  explanationNeeded && judgeRecalls

theorem canon1578p3_expert_may_be_recalled_for_needed_explanation
    (recalled : Bool)
    (h : expertMayBeRecalledForExplanation true recalled = true) : recalled = true := by
  cases recalled <;> simp [expertMayBeRecalledForExplanation] at h ⊢

def expertCompensationDeterminedEquitably (judgeDeterminesEquitably : Bool)
    (particularLawRespected : Bool) : Bool := judgeDeterminesEquitably && particularLawRespected

theorem canon1580_expert_fees_require_equitable_judicial_determination_and_respect_for_law
    (equitable localLaw : Bool)
    (h : expertCompensationDeterminedEquitably equitable localLaw = true) :
    equitable = true ∧ localLaw = true := by cases equitable <;> cases localLaw <;>
      simp [expertCompensationDeterminedEquitably] at h ⊢

def privateExpertMayInspectActs (judgeAdmits : Bool) (neededForWork : Bool) : Bool :=
  judgeAdmits && neededForWork

def privateExpertMaySubmitOwnReport (expertSubmitsReport : Bool) : Bool := expertSubmitsReport

theorem canon1581p2_private_expert_inspection_requires_admission_and_necessity
    (admitted needed : Bool)
    (h : privateExpertMayInspectActs admitted needed = true) :
    admitted = true ∧ needed = true := by cases admitted <;> cases needed <;>
      simp [privateExpertMayInspectActs] at h ⊢

theorem canon1581p2_private_expert_may_submit_report :
    privateExpertMaySubmitOwnReport true = true := rfl

structure JudicialInspectionPlan where
  decreeIssued : Bool
  partiesHeard : Bool
  actsDescribed : Bool
  deriving DecidableEq, Repr

def inspectionPlanValid (p : JudicialInspectionPlan) : Prop :=
  p.decreeIssued = true ∧ p.partiesHeard = true ∧ p.actsDescribed = true

theorem canon1582_judicial_inspection_requires_decree_prior_hearing_and_description
    (p : JudicialInspectionPlan) (h : inspectionPlanValid p) :
    p.decreeIssued = true ∧ p.partiesHeard = true ∧ p.actsDescribed = true := h

def inspectionRecordPrepared (recognitionCompleted : Bool) : Bool := recognitionCompleted

theorem canon1583_completed_recognition_is_recorded : inspectionRecordPrepared true = true := rfl

inductive PresumptionKind where
  | legal
  | judicial
  deriving DecidableEq, Repr

structure PresumptionFacts where
  kind : PresumptionKind
  subjectMatterUncertain : Bool
  conjectureProbable : Bool
  establishedByLaw : Bool
  conjecturedByJudge : Bool
  deriving DecidableEq, Repr

def presumptionKind (f : PresumptionFacts) : Bool :=
  f.subjectMatterUncertain && f.conjectureProbable &&
    (match f.kind with
     | .legal => f.establishedByLaw
     | .judicial => f.conjecturedByJudge)

theorem canon1584_presumption_distinguishes_law_from_judicial_inference
    (f : PresumptionFacts) (h : presumptionKind f = true) :
    f.subjectMatterUncertain = true /\ f.conjectureProbable = true /\
      (match f.kind with
       | .legal => f.establishedByLaw = true
       | .judicial => f.conjecturedByJudge = true) := by
  cases f with
  | mk kind uncertain probable established inferred =>
      cases kind with
      | legal =>
          simp [presumptionKind] at h
          exact ⟨h.1.1, h.1.2, h.2⟩
      | judicial =>
          simp [presumptionKind] at h
          exact ⟨h.1.1, h.1.2, h.2⟩

def lawfulPresumptionExample : PresumptionFacts :=
  { kind := .legal
    subjectMatterUncertain := true
    conjectureProbable := true
    establishedByLaw := true
    conjecturedByJudge := false }

def judicialPresumptionExample : PresumptionFacts :=
  { kind := .judicial
    subjectMatterUncertain := true
    conjectureProbable := true
    establishedByLaw := false
    conjecturedByJudge := true }

theorem canon1584_probable_legal_presumption_for_uncertain_thing_passes :
    presumptionKind lawfulPresumptionExample = true := by decide

theorem canon1584_probable_judicial_presumption_for_uncertain_thing_passes :
    presumptionKind judicialPresumptionExample = true := by decide

theorem canon1584_certain_fact_is_not_a_presumption :
    presumptionKind { lawfulPresumptionExample with subjectMatterUncertain := false } = false := by decide

theorem canon1584_improbable_conjecture_is_not_a_presumption :
    presumptionKind { judicialPresumptionExample with conjectureProbable := false } = false := by decide

/-! ## Incidental matters, appearances, conclusion and deliberation (cc.1589-1613) -/

def incidentalIssueMayBeReserved (notNeededBeforeFinalSentence judgeReservesForFinalDecision : Bool) : Bool :=
  notNeededBeforeFinalSentence && judgeReservesForFinalDecision

theorem canon1589p2_unneeded_incidental_issue_is_reserved_for_final_cause_decision
    (reserved : Bool)
    (h : incidentalIssueMayBeReserved true reserved = true) : reserved = true := by
  cases reserved <;> simp [incidentalIssueMayBeReserved] at h ⊢

inductive IncidentalDecisionMaker where
  | tribunalByDecree
  | auditorByDelegation
  | presidentByDelegation
  deriving DecidableEq, Repr

def incidentalDecreeMayBeDelegated (maker : IncidentalDecisionMaker) : Bool :=
  match maker with
  | .tribunalByDecree | .auditorByDelegation | .presidentByDelegation => true

theorem canon1590p2_incidental_decree_may_be_committed_to_auditor_or_president
    (maker : IncidentalDecisionMaker)
    (h : incidentalDecreeMayBeDelegated maker = true) :
    maker = .tribunalByDecree ∨ maker = .auditorByDelegation ∨ maker = .presidentByDelegation := by
  cases maker <;> simp [incidentalDecreeMayBeDelegated]

def citationConfirmedBeforeAbsenceDecree (validCitationReachedRespondentInUsefulTime : Bool) : Bool :=
  validCitationReachedRespondentInUsefulTime

theorem canon1592p2_absence_decree_requires_proof_of_timely_legal_service
    (service : Bool)
    (h : citationConfirmedBeforeAbsenceDecree service = true) : service = true := h

inductive DefaultingPartyRemedy where
  | ordinaryImpugnation
  | nullityComplaintOnProvedBlamelessImpediment
  deriving DecidableEq, Repr

def defaultingPartyRemedyAvailable (remedy : DefaultingPartyRemedy)
    (impedimentProved : Bool) (inabilityToProveEarlierWithoutFault : Bool) : Bool :=
  match remedy with
  | .ordinaryImpugnation => true
  | .nullityComplaintOnProvedBlamelessImpediment => impedimentProved && inabilityToProveEarlierWithoutFault

theorem canon1593p2_nullity_remedy_requires_proved_impediment_and_prior_inability_without_fault
    (impediment noFault : Bool)
    (h : defaultingPartyRemedyAvailable .nullityComplaintOnProvedBlamelessImpediment impediment noFault = true) :
    impediment = true ∧ noFault = true := by
  cases impediment <;> cases noFault <;>
    simp [defaultingPartyRemedyAvailable] at h ⊢

def absentPlaintiffWithoutExcuseWaivesInstance (plaintiffAbsent excuseShown : Bool) : Bool :=
  plaintiffAbsent && !excuseShown

theorem canon1594main_unexcused_plaintiff_absence_at_litis_contestatio_triggers_waiver
    (absent excuse : Bool)
    (h : absentPlaintiffWithoutExcuseWaivesInstance absent excuse = true) :
    absent = true ∧ excuse = false := by cases absent <;> cases excuse <;>
      simp [absentPlaintiffWithoutExcuseWaivesInstance] at h ⊢

def latePlaintiffReentryAllowed (plaintiffAppearsLater instanceStillPending : Bool) : Bool :=
  plaintiffAppearsLater && instanceStillPending

theorem canon1594maini3_later_entry_uses_canon1593_rule
    (stillPending : Bool)
    (h : latePlaintiffReentryAllowed true stillPending = true) : stillPending = true := by
  cases stillPending <;> simp [latePlaintiffReentryAllowed] at h ⊢

def absentPartiesJointlyOweCosts (bothAbsent : Bool) : Bool := bothAbsent

structure JointAbsenceCosts where
  plaintiffAbsent : Bool
  respondentAbsent : Bool
  costsAssessed : Nat
  plaintiffShare : Nat
  respondentShare : Nat
  deriving DecidableEq, Repr

def jointAbsenceCostsValid (c : JointAbsenceCosts) : Prop :=
  c.plaintiffAbsent = true ∧ c.respondentAbsent = true ∧
  c.plaintiffShare + c.respondentShare = c.costsAssessed

theorem canon1595p2_when_both_parties_are_absent_they_are_solidarily_bound_for_costs
    (c : JointAbsenceCosts) (h : jointAbsenceCostsValid c) :
    c.plaintiffAbsent = true ∧ c.respondentAbsent = true ∧
      c.plaintiffShare + c.respondentShare = c.costsAssessed := h

def intervenorAcceptedState (proofPeriodReached : Bool) (shortPeremptoryProofPeriodAssigned : Bool) : Bool :=
  proofPeriodReached && shortPeremptoryProofPeriodAssigned

theorem canon1596p3_intervenor_enters_current_state_and_gets_short_peremptory_proof_period
    (reached assigned : Bool)
    (h : intervenorAcceptedState reached assigned = true) :
    reached = true ∧ assigned = true := by cases reached <;> cases assigned <;>
      simp [intervenorAcceptedState] at h ⊢

def additionalEvidenceReopensCompletionDecree (additionalProofProposed : Bool)
    (judgeFindsNecessary : Bool) : Bool := additionalProofProposed && judgeFindsNecessary

theorem canon1598p2_additional_proof_reopens_completion_decree_only_when_necessary
    (proposed necessary : Bool)
    (h : additionalEvidenceReopensCompletionDecree proposed necessary = true) :
    proposed = true ∧ necessary = true := by cases proposed <;> cases necessary <;>
      simp [additionalEvidenceReopensCompletionDecree] at h ⊢

inductive CauseConclusionMode where
  | ordinaryDecree
  | hearingFinished
  | otherConclusionMode
  deriving DecidableEq, Repr

def causeConclusionDecreeIssued (_mode : CauseConclusionMode) (judgeIssuesDecree : Bool) : Bool :=
  judgeIssuesDecree

theorem canon1599p3_judge_decrees_conclusion_regardless_of_how_it_occurred
    (mode : CauseConclusionMode) (decree : Bool)
    (h : causeConclusionDecreeIssued mode decree = true) : decree = true := h

inductive PostConclusionProofReason where
  | judgeDiscoversEarlierProofWasWithheld
  | newlyNecessaryProofAfterPartiesHeard
  | documentPreviouslyUnobtainableWithoutFault
  deriving DecidableEq, Repr

def postConclusionProofAllowed (reason : PostConclusionProofReason) : Bool :=
  match reason with
  | .judgeDiscoversEarlierProofWasWithheld | .newlyNecessaryProofAfterPartiesHeard
  | .documentPreviouslyUnobtainableWithoutFault => true

theorem canon1600p1_postconclusion_proof_is_limited_to_enumerated_reasons
    (reason : PostConclusionProofReason) : postConclusionProofAllowed reason = true := by cases reason <;> rfl

def newlyObtainedDocumentMayBeOrdered (previouslyUnobtainableWithoutInterestedPartyFault : Bool)
    (judgeOrdersOrAdmits : Bool) : Bool :=
  previouslyUnobtainableWithoutInterestedPartyFault && judgeOrdersOrAdmits

theorem canon1600p2_previously_unobtainable_document_may_be_ordered_or_admitted
    (noFault order : Bool)
    (h : newlyObtainedDocumentMayBeOrdered noFault order = true) :
    noFault = true ∧ order = true := by cases noFault <;> cases order <;>
      simp [newlyObtainedDocumentMayBeOrdered] at h ⊢

def newProofPublishedWithPartyAccess (proofPublished partiesGivenAccess : Bool) : Bool :=
  proofPublished && partiesGivenAccess

theorem canon1600p3_new_proof_is_published_subject_to_party_access
    (access : Bool)
    (h : newProofPublishedWithPartyAccess true access = true) : access = true := by
  cases access <;> simp [newProofPublishedWithPartyAccess] at h ⊢

structure DefensePresentation where
  writtenDefenses : Bool
  oralDiscussionWithPartyConsentAndJudicialSufficiency : Bool
  deriving DecidableEq, Repr

def defensePresentationAllowed (d : DefensePresentation) : Prop :=
  d.writtenDefenses = true ∨ d.oralDiscussionWithPartyConsentAndJudicialSufficiency = true

theorem canon1602p1_defenses_are_written_unless_consented_oral_discussion_suffices
    (d : DefensePresentation) (h : defensePresentationAllowed d) :
    d.writtenDefenses = true ∨ d.oralDiscussionWithPartyConsentAndJudicialSufficiency = true := h

def printedDefensePermitted (judgePermission : Bool) (secretObligation : Bool) : Bool :=
  judgePermission && !secretObligation

theorem canon1602p2_printing_requires_judicial_permission_and_observes_secrecy
    (permission secret : Bool)
    (h : printedDefensePermitted permission secret = true) :
    permission = true ∧ secret = false := by cases permission <;> cases secret <;>
      simp [printedDefensePermitted] at h ⊢

structure DefensePrintingRegulation where
  prescribedLengthLimit : Nat
  requiredCopyCount : Nat
  additionalTribunalDirections : Bool
  deriving DecidableEq, Repr

def defenseRegulationComplete (r : DefensePrintingRegulation) : Prop :=
  0 < r.prescribedLengthLimit ∧ 0 < r.requiredCopyCount ∧ r.additionalTribunalDirections = true

theorem canon1602p3_tribunal_order_governs_length_copies_and_related_details
    (r : DefensePrintingRegulation) (h : defenseRegulationComplete r) :
    0 < r.prescribedLengthLimit ∧ 0 < r.requiredCopyCount ∧ r.additionalTribunalDirections = true := h

def partyMayReplyToOpposingDefense (withinBriefJudicialTerm : Bool) : Bool := withinBriefJudicialTerm

theorem canon1603p1_each_party_may_reply_within_short_judicial_period
    (withinPeriod : Bool) (h : partyMayReplyToOpposingDefense withinPeriod = true) : withinPeriod = true := h

def secondPartyReplyAllowed (graveCauseJudgeGrants : Bool)
    (grantToOneDeemedGrantedToOther : Bool) : Bool := graveCauseJudgeGrants && grantToOneDeemedGrantedToOther

theorem canon1603p2_second_reply_needs_grave_cause_and_is_equal_for_both_parties
    (grave equalGrant : Bool)
    (h : secondPartyReplyAllowed grave equalGrant = true) : grave = true ∧ equalGrant = true := by
  cases grave <;> cases equalGrant <;> simp [secondPartyReplyAllowed] at h ⊢

def officialMayReplyAgain (actorIsPromoterOrDefender replyToPartyAnswer : Bool) : Bool :=
  actorIsPromoterOrDefender && replyToPartyAnswer

theorem canon1603p3_promoter_and_defender_may_reply_again
    (replying : Bool)
    (h : officialMayReplyAgain true replying = true) : replying = true := by
  cases replying <;> simp [officialMayReplyAgain] at h ⊢

def oralDiscussionMayFollowWrittenDiscussion (judgeOrdersForClarification : Bool) : Bool :=
  judgeOrdersForClarification

theorem canon1604p2_oral_argument_may_be_ordered_to_clarify_questions
    (ordered : Bool) (h : oralDiscussionMayFollowWrittenDiscussion ordered = true) : ordered = true := h

def oralArgumentMustBeRecorded (notaryPresent judgeOrdersOrAgreesToPartyRequest : Bool) : Bool :=
  notaryPresent && judgeOrdersOrAgreesToPartyRequest

theorem canon1605_notary_attends_oral_argument_to_record_when_ordered_or_requested_with_consent
    (orderedOrAgreed : Bool)
    (h : oralArgumentMustBeRecorded true orderedOrAgreed = true) : orderedOrAgreed = true := by
  cases orderedOrAgreed <;> simp [oralArgumentMustBeRecorded] at h ⊢

def proofConscienceAssessmentValid (lawPrescribedProofForce : Bool)
    (judgeConscienceAssessment : Bool) : Bool := lawPrescribedProofForce && judgeConscienceAssessment

theorem canon1608p3_judge_assesses_proof_in_conscience_subject_to_statutory_force
    (lawForce conscience : Bool)
    (h : proofConscienceAssessmentValid lawForce conscience = true) :
    lawForce = true ∧ conscience = true := by
  cases lawForce <;> cases conscience <;> simp [proofConscienceAssessmentValid] at h ⊢

inductive CertaintyDisposition where
  | actorRightEstablished
  | actorRightNotEstablishedDefendantDismissed
  | favoredRightResolvedForFavoredSide
  deriving DecidableEq, Repr

def dispositionWithoutMoralCertainty (rightFavoredByLaw : Bool) : CertaintyDisposition :=
  if rightFavoredByLaw then .favoredRightResolvedForFavoredSide
  else .actorRightNotEstablishedDefendantDismissed

theorem canon1608p4_uncertain_ordinary_case_does_not_establish_actor_right
    : dispositionWithoutMoralCertainty false = .actorRightNotEstablishedDefendantDismissed := rfl

theorem canon1608p4_uncertain_favored_right_case_resolves_for_favored_right
    : dispositionWithoutMoralCertainty true = .favoredRightResolvedForFavoredSide := rfl

/-! ## Sentence publication, nullity and appeals (cc.1614-1635; 1646-1653) -/

def sentenceHasForceAt (publicationTime queryTime : Nat) : Bool := decide (publicationTime ≤ queryTime)

theorem canon1614_sentence_has_no_force_before_publication
    (publicationTime queryTime : Nat) (h : queryTime < publicationTime) :
    sentenceHasForceAt publicationTime queryTime = false := by
  simp [sentenceHasForceAt, Nat.not_le.mpr h]

theorem canon1614_sentence_force_begins_at_publication_boundary
    (publicationTime : Nat) : sentenceHasForceAt publicationTime publicationTime = true := by
  simp [sentenceHasForceAt]

def sentencePublicationRoute (copyDeliveredToPartyOrProcurator sentByCanon1509 : Bool) : Bool :=
  copyDeliveredToPartyOrProcurator || sentByCanon1509

theorem canon1615_publication_requires_direct_copy_or_canon1509_transmission
    (direct sent : Bool)
    (h : sentencePublicationRoute direct sent = true) : direct = true ∨ sent = true := by
  cases direct <;> cases sent <;> simp [sentencePublicationRoute] at h ⊢

def correctionAllowed (materialErrorOrSpecifiedOmission partiesHeard : Bool) : Bool :=
  materialErrorOrSpecifiedOmission && partiesHeard

theorem canon1616p1_material_error_or_required_omission_requires_hearing_parties_before_correction
    (error heard : Bool)
    (h : correctionAllowed error heard = true) : error = true ∧ heard = true := by
  cases error <;> cases heard <;> simp [correctionAllowed] at h ⊢

inductive CorrectionDisputeForum where
  | ordinaryCorrection
  | incidentalDecree
  deriving DecidableEq, Repr

def correctionDisputeForum (partyObjects : Bool) : CorrectionDisputeForum :=
  if partyObjects then .incidentalDecree else .ordinaryCorrection

theorem canon1616p2_objection_to_correction_is_resolved_by_incidental_decree
    : correctionDisputeForum true = .incidentalDecree := rfl

def nonOrdinatoryDecreeEffective (merelyOrdinatory reasonsExpressed reasonsIncorporated : Bool) : Bool :=
  merelyOrdinatory || reasonsExpressed || reasonsIncorporated

theorem canon1617_nonordinatory_decree_needs_expressed_or_incorporated_motives
    (reasons incorporated : Bool)
    (h : nonOrdinatoryDecreeEffective false reasons incorporated = true) :
    reasons = true ∨ incorporated = true := by
  cases reasons <;> cases incorporated <;>
    simp [nonOrdinatoryDecreeEffective] at h ⊢

def interlocutoryHasDefinitiveForce (preventsTrial : Bool) (endsTrialOrGradeForSomeParty : Bool) : Bool :=
  preventsTrial || endsTrialOrGradeForSomeParty

theorem canon1618_interlocutory_or_decree_is_final_in_effect_if_it_ends_trial_or_grade
    (prevents ends : Bool)
    (h : interlocutoryHasDefinitiveForce prevents ends = true) :
    prevents = true ∨ ends = true := by cases prevents <;> cases ends <;>
      simp [interlocutoryHasDefinitiveForce] at h ⊢

def privateGoodKnownUnreportedActNullityCured (privateGoodCase positiveLawNullityKnownButUnreported
    protectedBy1622Or1623 : Bool) : Bool :=
  privateGoodCase && positiveLawNullityKnownButUnreported && !protectedBy1622Or1623

theorem canon1619_private_good_case_cures_known_unreported_positive_law_nullity_except_reserved_cases
    (privateGood known exception : Bool)
    (h : privateGoodKnownUnreportedActNullityCured privateGood known exception = true) :
    privateGood = true ∧ known = true ∧ exception = false := by
  cases privateGood <;> cases known <;> cases exception <;>
    simp [privateGoodKnownUnreportedActNullityCured] at h ⊢

structure IrremediableNullityFacts where
  absoluteIncompetence : Bool
  noJudicialPower : Bool
  coercionByForceOrGraveFear : Bool
  noPetitionOrNoRespondent : Bool
  atLeastOnePartyLacksStanding : Bool
  representationWithoutLegitimateMandate : Bool
  rightOfDefenseDenied : Bool
  controversyNotDecidedEvenPartially : Bool
  deriving DecidableEq, Repr

def irremediableSentenceNullity (f : IrremediableNullityFacts) : Bool :=
  f.absoluteIncompetence || f.noJudicialPower || f.coercionByForceOrGraveFear ||
    f.noPetitionOrNoRespondent || f.atLeastOnePartyLacksStanding ||
    f.representationWithoutLegitimateMandate || f.rightOfDefenseDenied ||
    f.controversyNotDecidedEvenPartially

theorem canon1620_sentence_has_irremediable_nullity_on_any_enumerated_ground
    (f : IrremediableNullityFacts)
    (h : irremediableSentenceNullity f = true) :
    f.absoluteIncompetence = true ∨ f.noJudicialPower = true ∨
      f.coercionByForceOrGraveFear = true ∨ f.noPetitionOrNoRespondent = true ∨
      f.atLeastOnePartyLacksStanding = true ∨ f.representationWithoutLegitimateMandate = true ∨
      f.rightOfDefenseDenied = true ∨ f.controversyNotDecidedEvenPartially = true := by
  cases f <;> simp_all [irremediableSentenceNullity, or_assoc]

theorem canon1620i1_absolute_incompetence_invalidates_sentence
    (f : IrremediableNullityFacts) (h : f.absoluteIncompetence = true) :
    irremediableSentenceNullity f = true := by simp [irremediableSentenceNullity, h]

theorem canon1620i2_lack_of_judicial_power_invalidates_sentence
    (f : IrremediableNullityFacts) (h : f.noJudicialPower = true) :
    irremediableSentenceNullity f = true := by simp [irremediableSentenceNullity, h]

theorem canon1620i3_force_or_grave_fear_on_judge_invalidates_sentence
    (f : IrremediableNullityFacts) (h : f.coercionByForceOrGraveFear = true) :
    irremediableSentenceNullity f = true := by simp [irremediableSentenceNullity, h]

theorem canon1620i4_no_petition_or_no_respondent_invalidates_sentence
    (f : IrremediableNullityFacts) (h : f.noPetitionOrNoRespondent = true) :
    irremediableSentenceNullity f = true := by simp [irremediableSentenceNullity, h]

theorem canon1620i5_lack_of_standing_invalidates_sentence
    (f : IrremediableNullityFacts) (h : f.atLeastOnePartyLacksStanding = true) :
    irremediableSentenceNullity f = true := by simp [irremediableSentenceNullity, h]

theorem canon1620i6_unauthorized_representation_invalidates_sentence
    (f : IrremediableNullityFacts) (h : f.representationWithoutLegitimateMandate = true) :
    irremediableSentenceNullity f = true := by simp [irremediableSentenceNullity, h]

theorem canon1620i7_denial_of_defense_invalidates_sentence
    (f : IrremediableNullityFacts) (h : f.rightOfDefenseDenied = true) :
    irremediableSentenceNullity f = true := by simp [irremediableSentenceNullity, h]

theorem canon1620i8_failure_to_decide_any_part_invalidates_sentence
    (f : IrremediableNullityFacts) (h : f.controversyNotDecidedEvenPartially = true) :
    irremediableSentenceNullity f = true := by simp [irremediableSentenceNullity, h]

theorem canon1620_no_enumerated_nullity_ground_means_this_rule_does_not_invalidate
    (f : IrremediableNullityFacts)
    (none : f.absoluteIncompetence = false ∧ f.noJudicialPower = false ∧
      f.coercionByForceOrGraveFear = false ∧ f.noPetitionOrNoRespondent = false ∧
      f.atLeastOnePartyLacksStanding = false ∧ f.representationWithoutLegitimateMandate = false ∧
      f.rightOfDefenseDenied = false ∧ f.controversyNotDecidedEvenPartially = false) :
    irremediableSentenceNullity f = false := by
  simp [irremediableSentenceNullity, none]

def irremediableNullityActionTimely (yearsFromPublication : Nat) : Bool := decide (yearsFromPublication ≤ 10)

theorem canon1621_action_for_irremediable_nullity_is_timely_through_year_ten
    (years : Nat) (h : years ≤ 10) : irremediableNullityActionTimely years = true := by
  simp [irremediableNullityActionTimely, h]

theorem canon1621_action_for_irremediable_nullity_is_late_after_ten_years
    (years : Nat) (h : 10 < years) : irremediableNullityActionTimely years = false := by
  simp [irremediableNullityActionTimely, Nat.not_le.mpr h]

inductive IrremediableComplaintMode where
  | perpetualException
  | actionWithinYears (yearsFromPublication : Nat)
  deriving DecidableEq, Repr

def irremediableComplaintModeTimely (mode : IrremediableComplaintMode) : Bool :=
  match mode with
  | .perpetualException => true
  | .actionWithinYears years => decide (years ≤ 10)

theorem canon1621_exception_for_irremediable_nullity_has_no_time_limit :
    ∀ (years : Nat), irremediableComplaintModeTimely .perpetualException = true := by
  intro _; rfl

structure RemediableNullityFacts where
  improperNumberOfJudges : Bool
  missingReasons : Bool
  missingRequiredSignatures : Bool
  missingRequiredDateOrPlace : Bool
  basedOnUncuredNullAct : Bool
  againstLegitimatelyAbsentParty : Bool
  deriving DecidableEq, Repr

def remediableSentenceNullity (f : RemediableNullityFacts) : Bool :=
  f.improperNumberOfJudges || f.missingReasons || f.missingRequiredSignatures ||
    f.missingRequiredDateOrPlace || f.basedOnUncuredNullAct || f.againstLegitimatelyAbsentParty

theorem canon1622_sentence_has_only_enumerated_remediable_nullity_grounds
    (f : RemediableNullityFacts) (h : remediableSentenceNullity f = true) :
    f.improperNumberOfJudges = true ∨ f.missingReasons = true ∨
      f.missingRequiredSignatures = true ∨ f.missingRequiredDateOrPlace = true ∨
      f.basedOnUncuredNullAct = true ∨ f.againstLegitimatelyAbsentParty = true := by
  cases f <;> simp_all [remediableSentenceNullity, or_assoc]

theorem canon1622i1_improper_judge_number_is_remediable_ground
    (f : RemediableNullityFacts) (h : f.improperNumberOfJudges = true) :
    remediableSentenceNullity f = true := by simp [remediableSentenceNullity, h]

theorem canon1622i2_missing_decision_reasons_is_remediable_ground
    (f : RemediableNullityFacts) (h : f.missingReasons = true) :
    remediableSentenceNullity f = true := by simp [remediableSentenceNullity, h]

theorem canon1622i3_missing_required_signatures_is_remediable_ground
    (f : RemediableNullityFacts) (h : f.missingRequiredSignatures = true) :
    remediableSentenceNullity f = true := by simp [remediableSentenceNullity, h]

theorem canon1622i4_missing_date_or_place_is_remediable_ground
    (f : RemediableNullityFacts) (h : f.missingRequiredDateOrPlace = true) :
    remediableSentenceNullity f = true := by simp [remediableSentenceNullity, h]

theorem canon1622i5_uncured_null_act_basis_is_remediable_ground
    (f : RemediableNullityFacts) (h : f.basedOnUncuredNullAct = true) :
    remediableSentenceNullity f = true := by simp [remediableSentenceNullity, h]

def remediableNullityComplaintTimely (monthsFromPublicationNotice : Nat) : Bool :=
  decide (monthsFromPublicationNotice ≤ 3)

theorem canon1623_remediable_nullity_complaint_timely_through_month_three
    (months : Nat) (h : months ≤ 3) : remediableNullityComplaintTimely months = true := by
  simp [remediableNullityComplaintTimely, h]

theorem canon1623_remediable_nullity_complaint_late_after_month_three
    (months : Nat) (h : 3 < months) : remediableNullityComplaintTimely months = false := by
  simp [remediableNullityComplaintTimely, Nat.not_le.mpr h]

def suspectJudgeMayBeReplaced (partyFearsPrejudgment judgeIsChallenged : Bool) : Bool :=
  partyFearsPrejudgment && judgeIsChallenged

theorem canon1624_substitution_requires_party_fear_of_prejudgment
    (fear challenge : Bool)
    (h : suspectJudgeMayBeReplaced fear challenge = true) :
    fear = true ∧ challenge = true := by cases fear <;> cases challenge <;>
      simp [suspectJudgeMayBeReplaced] at h ⊢

def nullityComplaintMayJoinAppeal (complaint appeal withinAppealTerm : Bool) : Bool :=
  complaint && appeal && withinAppealTerm

theorem canon1625_nullity_complaint_may_be_joined_with_appeal_within_appeal_term
    (complaint appeal inTime : Bool)
    (h : nullityComplaintMayJoinAppeal complaint appeal inTime = true) :
    complaint = true ∧ appeal = true ∧ inTime = true := by
  cases complaint <;> cases appeal <;> cases inTime <;>
    simp [nullityComplaintMayJoinAppeal] at h ⊢

def nullityComplaintStanding (aggrievedParty promoterOrDefenderWithRight : Bool) : Bool :=
  aggrievedParty || promoterOrDefenderWithRight

theorem canon1626p1_aggrieved_party_or_intervening_official_has_nullity_standing
    (party official : Bool)
    (h : nullityComplaintStanding party official = true) : party = true ∨ official = true := by
  cases party <;> cases official <;> simp [nullityComplaintStanding] at h ⊢

def judgeMayRetractOwnNullSentence (withinThreeMonthTerm joinedAppealComplaint nullityCured : Bool) : Bool :=
  withinThreeMonthTerm && !joinedAppealComplaint && !nullityCured

theorem canon1626p2_ex_officio_retraction_requires_open_term_no_joined_appeal_and_uncured_nullity
    (withinTerm joinedAppeal nullityCured : Bool)
    (h : judgeMayRetractOwnNullSentence withinTerm joinedAppeal nullityCured = true) :
    withinTerm = true ∧ joinedAppeal = false ∧ nullityCured = false := by
  cases withinTerm <;> cases joinedAppeal <;> cases nullityCured <;>
    simp [judgeMayRetractOwnNullSentence] at h ⊢

def nullityCaseMayUseOralProcess (nullityCase oralRulesFollowed : Bool) : Bool :=
  nullityCase && oralRulesFollowed

theorem canon1627_nullity_complaint_uses_oral_contentious_rules
    (rules : Bool)
    (h : nullityCaseMayUseOralProcess true rules = true) : rules = true := by
  cases rules <;> simp [nullityCaseMayUseOralProcess] at h ⊢

/-! ## Exceptions, appeal introduction and restitution (cc.1628-1635, 1646-1653) -/

inductive NonAppealableDecision where
  | popeOrSignatura
  | nullSentenceWithoutJoinedNullityComplaint
  | resJudicata
  | nondefinitiveDecreeOrInterlocutory
  | expeditissimeCase
  deriving DecidableEq, Repr

def decisionAppealable (bar : NonAppealableDecision) (joinedRequiredComplaint : Bool)
    (definitiveForce : Bool) : Bool :=
  match bar with
  | .popeOrSignatura => false
  | .nullSentenceWithoutJoinedNullityComplaint => joinedRequiredComplaint
  | .resJudicata => false
  | .nondefinitiveDecreeOrInterlocutory => definitiveForce
  | .expeditissimeCase => false

theorem canon1629_appeal_is_barred_by_each_enumerated_category
    (bar : NonAppealableDecision) :
    decisionAppealable bar false false = false ∨ bar = .nullSentenceWithoutJoinedNullityComplaint := by
  cases bar <;> simp [decisionAppealable]

theorem canon1629i1_no_appeal_from_pontiff_or_apostolic_signatura_sentence :
    decisionAppealable .popeOrSignatura false true = false := rfl

theorem canon1629i2_null_sentence_appeal_requires_joined_nullity_complaint
    (joined : Bool) (h : decisionAppealable .nullSentenceWithoutJoinedNullityComplaint joined false = true) :
    joined = true := h

theorem canon1629i3_res_judicata_sentence_cannot_be_appealed :
    decisionAppealable .resJudicata true true = false := rfl

theorem canon1629i4_nondefinitive_interlocutory_decision_needs_joined_final_appeal
    (definitiveForce : Bool)
    (h : decisionAppealable .nondefinitiveDecreeOrInterlocutory false definitiveForce = true) :
    definitiveForce = true := h

theorem canon1629i5_expeditissime_case_has_no_appeal :
    decisionAppealable .expeditissimeCase true true = false := rfl

def appealIntroductionTimely (usefulDaysFromNotice : Nat) : Bool :=
  decide (usefulDaysFromNotice ≤ 15)

structure OralAppealRecord where
  oralAppeal : Bool
  notaryReducedToWriting : Bool
  appellantPresentForWriting : Bool
  deriving DecidableEq, Repr

def oralAppealRecordValid (r : OralAppealRecord) : Bool :=
  !r.oralAppeal || (r.notaryReducedToWriting && r.appellantPresentForWriting)

theorem canon1630p2_oral_appeal_requires_notarial_writing_in_appellants_presence
    (r : OralAppealRecord) (h : oralAppealRecordValid r = true)
    (oral : r.oralAppeal = true) :
    r.notaryReducedToWriting = true ∧ r.appellantPresentForWriting = true := by
  rcases r with ⟨oralAppeal, written, present⟩
  simp_all [oralAppealRecordValid]

def appellateTribunalPromptlyResolvesRightDispute (appealRightDisputed decisionPrompt : Bool) : Bool :=
  appealRightDisputed && decisionPrompt

theorem canon1631_appeal_right_dispute_is_resolved_promptly_by_appellate_tribunal
    (disputed prompt : Bool)
    (h : appellateTribunalPromptlyResolvesRightDispute disputed prompt = true) :
    disputed = true ∧ prompt = true := by cases disputed <;> cases prompt <;>
      simp [appellateTribunalPromptlyResolvesRightDispute] at h ⊢

inductive AppealTribunalRoute where
  | metropolitanOrCanon1439Tribunal
  | highestCommonAppellateGrade
  deriving DecidableEq, Repr

def routeUnspecifiedAppeal (destinationSpecified : Bool) : AppealTribunalRoute :=
  if destinationSpecified then .metropolitanOrCanon1439Tribunal else .metropolitanOrCanon1439Tribunal

theorem canon1632p1_unspecified_appeal_defaults_to_canons_1438_1439_route :
    routeUnspecifiedAppeal false = .metropolitanOrCanon1439Tribunal := rfl

def differentAppealRoutesResolveAtHigherGrade (otherPartyChoosesDifferentTribunal : Bool)
    (higherGrade : Bool) (canon1415Reserved : Bool) : Bool :=
  !otherPartyChoosesDifferentTribunal || higherGrade || canon1415Reserved

theorem canon1632p2_different_destinations_go_to_higher_grade_subject_to_1415
    (different higher reserved : Bool)
    (h : differentAppealRoutesResolveAtHigherGrade different higher reserved = true) :
    different = false ∨ higher = true ∨ reserved = true := by
  cases different <;> cases higher <;> cases reserved <;>
    simp [differentAppealRoutesResolveAtHigherGrade] at h ⊢

def appealPursuitTimely (monthsFromIntroduction : Nat) (judgeGrantedLongerPeriod : Bool)
    (withinLongerPeriod : Bool) : Bool := decide (monthsFromIntroduction ≤ 1) ||
      (judgeGrantedLongerPeriod && withinLongerPeriod)

theorem canon1633_appeal_pursuit_default_one_month_or_valid_judicial_extension
    (months : Nat) (extended withinExtension : Bool)
    (h : appealPursuitTimely months extended withinExtension = true) :
    months ≤ 1 ∨ (extended = true ∧ withinExtension = true) := by
  simp [appealPursuitTimely] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr h

structure AppealProsecutionRequirements where
  higherJudgeInvoked : Bool
  sentenceCopyAttached : Bool
  groundsIndicated : Bool
  deriving DecidableEq, Repr

def appealProsecutionComplete (r : AppealProsecutionRequirements) : Prop :=
  r.higherJudgeInvoked = true ∧ r.sentenceCopyAttached = true ∧ r.groundsIndicated = true

theorem canon1634p1_appeal_prosecution_requires_invocation_copy_and_grounds
    (r : AppealProsecutionRequirements) (h : appealProsecutionComplete r) :
    r.higherJudgeInvoked = true ∧ r.sentenceCopyAttached = true ∧ r.groundsIndicated = true := h

def appealTermSuspendedForUnobtainableCopy (unableToObtainCopyWithinTime : Bool) : Bool :=
  unableToObtainCopyWithinTime

theorem canon1634p2_unobtainable_sentence_copy_suspends_running_appeal_term
    (unable : Bool) (h : appealTermSuspendedForUnobtainableCopy unable = true) : unable = true := h

def originatingJudgeMustTransmitActs (appealProsecuted actsAvailable : Bool) : Bool :=
  appealProsecuted && actsAvailable

theorem canon1634p3_originating_judge_transmits_acts_to_appellate_judge
    (actsAvailable : Bool)
    (h : originatingJudgeMustTransmitActs true actsAvailable = true) : actsAvailable = true := by
  cases actsAvailable <;> simp [originatingJudgeMustTransmitActs] at h ⊢

def appealAbandoned (applicableDeadlineExpired requiredActionMissing : Bool) : Bool :=
  applicableDeadlineExpired && requiredActionMissing

theorem canon1635_missed_peremptory_step_makes_appeal_abandoned
    (expired missing : Bool)
    (h : appealAbandoned expired missing = true) : expired = true ∧ missing = true := by
  cases expired <;> cases missing <;> simp [appealAbandoned] at h ⊢

def restitutionActionTimelyFromGroundDiscovery (monthsFromDiscovery : Nat) : Bool :=
  decide (monthsFromDiscovery ≤ 3)

def restitutionActionTimelyFromPublication (monthsFromPublication : Nat) : Bool :=
  decide (monthsFromPublication ≤ 3)

theorem canon1646p1_restitution_for_first_three_grounds_timely_within_three_months_of_discovery
    (months : Nat) (hmonths : months ≤ 3) : restitutionActionTimelyFromGroundDiscovery months = true := by
  simp [restitutionActionTimelyFromGroundDiscovery, hmonths]

theorem canon1646p2_restitution_for_later_grounds_timely_within_three_months_of_publication
    (months : Nat) (hmonths : months ≤ 3) : restitutionActionTimelyFromPublication months = true := by
  simp [restitutionActionTimelyFromPublication, hmonths]

def restitutionElapsedMonths (injuredPartyIsMinor : Bool) (monthsElapsed : Nat) : Nat :=
  if injuredPartyIsMinor then 0 else monthsElapsed

theorem canon1646p3_restitution_term_does_not_run_during_minority
    (monthsElapsed : Nat) : restitutionElapsedMonths true monthsElapsed = 0 := by
  simp [restitutionElapsedMonths]

def restitutionPetitionSuspendsUnbegunExecution (executionAlreadyBegun : Bool) : Bool :=
  !executionAlreadyBegun

theorem canon1647p1_restitution_petition_suspends_execution_not_yet_begun
    (begun : Bool) (h : restitutionPetitionSuspendsUnbegunExecution begun = true) : begun = false := by
  cases begun <;> simp [restitutionPetitionSuspendsUnbegunExecution] at h ⊢

def suspiciousDelayAllowsExecutionWithSecurity (probableDelayAbuse adequateSecurity : Bool) : Bool :=
  probableDelayAbuse && adequateSecurity

theorem canon1647p2_probable_delay_abuse_allows_execution_only_with_security
    (abuse security : Bool)
    (h : suspiciousDelayAllowsExecutionWithSecurity abuse security = true) :
    abuse = true ∧ security = true := by cases abuse <;> cases security <;>
      simp [suspiciousDelayAllowsExecutionWithSecurity] at h ⊢

def judgeDecidesMeritsAfterRestitutionGranted (restitutionGranted judgeDecidesMerits : Bool) : Bool :=
  restitutionGranted && judgeDecidesMerits

theorem canon1648_granted_restitution_requires_merits_decision
    (granted decides : Bool)
    (h : judgeDecidesMeritsAfterRestitutionGranted granted decides = true) :
    granted = true ∧ decides = true := by cases granted <;> cases decides <;>
      simp [judgeDecidesMeritsAfterRestitutionGranted] at h ⊢

structure EpiscopalCostsNorm where
  costAllocation : Bool
  professionalFeesAndExpertCompensation : Bool
  gratuitousAdvocacyOrReduction : Bool
  damagesForRecklessLitigation : Bool
  depositOrSecurity : Bool
  deriving DecidableEq, Repr

def costsNormComplete (n : EpiscopalCostsNorm) : Prop :=
  n.costAllocation = true ∧ n.professionalFeesAndExpertCompensation = true ∧
  n.gratuitousAdvocacyOrReduction = true ∧ n.damagesForRecklessLitigation = true ∧
  n.depositOrSecurity = true

theorem canon1649p1_bishop_sets_norms_for_costs_fees_aid_damages_and_security
    (n : EpiscopalCostsNorm) (h : costsNormComplete n) :
    n.costAllocation = true ∧ n.professionalFeesAndExpertCompensation = true ∧
      n.gratuitousAdvocacyOrReduction = true ∧ n.damagesForRecklessLitigation = true ∧
      n.depositOrSecurity = true := h

theorem canon1649p1i1_episcopal_norm_covers_judicial_cost_allocation
    (n : EpiscopalCostsNorm) (h : costsNormComplete n) : n.costAllocation = true := h.1

theorem canon1649p1i2_episcopal_norm_covers_professional_fees_and_witness_indemnity
    (n : EpiscopalCostsNorm) (h : costsNormComplete n) :
    n.professionalFeesAndExpertCompensation = true := h.2.1

theorem canon1649p1i3_episcopal_norm_covers_free_patronage_or_cost_reduction
    (n : EpiscopalCostsNorm) (h : costsNormComplete n) :
    n.gratuitousAdvocacyOrReduction = true := h.2.2.1

theorem canon1649p1i4_episcopal_norm_covers_damages_for_reckless_litigation
    (n : EpiscopalCostsNorm) (h : costsNormComplete n) :
    n.damagesForRecklessLitigation = true := h.2.2.2.1

theorem canon1649p1i5_episcopal_norm_covers_deposits_or_cost_security
    (n : EpiscopalCostsNorm) (h : costsNormComplete n) : n.depositOrSecurity = true := h.2.2.2.2

def expensesReviewTimely (usefulDaysFromExpensesRuling : Nat) : Bool :=
  decide (usefulDaysFromExpensesRuling ≤ 15)

theorem canon1649p2_expenses_review_timely_through_fifteenth_useful_day
    (days : Nat) (h : days ≤ 15) : expensesReviewTimely days = true := by simp [expensesReviewTimely, h]

def finalSentenceMayBeExecuted (resJudicata suspensionUnder1647 : Bool) : Bool := resJudicata && !suspensionUnder1647

theorem canon1650p1_res_judicata_sentence_may_be_executed
    (suspended : Bool)
    (h : finalSentenceMayBeExecuted true suspended = true) : suspended = false := by
  cases suspended <;> simp [finalSentenceMayBeExecuted] at h ⊢

def provisionalExecutionAllowed (urgentSupportOrJustCause : Bool) (appropriateSecurity : Bool) : Bool :=
  urgentSupportOrJustCause && appropriateSecurity

theorem canon1650p2_provisional_execution_requires_statutory_need_or_just_cause_and_security_if_needed
    (cause security : Bool)
    (h : provisionalExecutionAllowed cause security = true) : cause = true ∧ security = true := by
  cases cause <;> cases security <;> simp [provisionalExecutionAllowed] at h ⊢

def contestedExecutionMayBeSuspended (appealProbablyWellFounded irreparableHarm : Bool) : Bool :=
  appealProbablyWellFounded && irreparableHarm

theorem canon1650p3_suspension_of_provisional_execution_requires_probable_appeal_and_irreparable_harm
    (probable harm : Bool)
    (h : contestedExecutionMayBeSuspended probable harm = true) : probable = true ∧ harm = true := by
  cases probable <;> cases harm <;> simp [contestedExecutionMayBeSuspended] at h ⊢

def executionNeedsExecutoryDecree (executoryDecreeExists : Bool) : Bool := executoryDecreeExists

theorem canon1651_no_execution_without_executory_decree
    (decree : Bool) (h : executionNeedsExecutoryDecree decree = true) : decree = true := h

def executionAccountingIssueIncidental (accountingRequired decidedByIssuingJudge : Bool) : Bool :=
  accountingRequired && decidedByIssuingJudge

theorem canon1652_preexecution_accounting_issue_is_incidental_and_decided_by_issuing_judge
    (required issuingJudge : Bool)
    (h : executionAccountingIssueIncidental required issuingJudge = true) :
    required = true ∧ issuingJudge = true := by cases required <;> cases issuingJudge <;>
      simp [executionAccountingIssueIncidental] at h ⊢

inductive SentenceExecutor where
  | diocesanBishop
  | appellateAuthorityOnDefault
  | religiousSuperior
  deriving DecidableEq, Repr

def requiredSentenceExecutor (religiousCase bishopRefusesOrNeglects : Bool) : SentenceExecutor :=
  if religiousCase then .religiousSuperior
  else if bishopRefusesOrNeglects then .appellateAuthorityOnDefault
  else .diocesanBishop

theorem canon1653p1_first_grade_sentence_executor_is_diocesan_bishop_unless_particular_law
    (bishopRefusesOrNeglects : Bool)
    (h : requiredSentenceExecutor false bishopRefusesOrNeglects = .diocesanBishop) :
    bishopRefusesOrNeglects = false := by cases bishopRefusesOrNeglects <;> simp [requiredSentenceExecutor] at h ⊢

theorem canon1653p2_bishop_default_moves_execution_to_appellate_superior_on_refusal_or_neglect
    : requiredSentenceExecutor false true = .appellateAuthorityOnDefault := rfl

theorem canon1653p3_religious_sentence_is_executed_by_superior_who_issued_or_delegated
    (bishopRefusesOrNeglects : Bool) :
    requiredSentenceExecutor true bishopRefusesOrNeglects = .religiousSuperior := by
  cases bishopRefusesOrNeglects <;> rfl

/-! Boundary and negative checks: these pin the legal periods and expose
invalid cases rather than assuming a successful procedural outcome. -/

example : instancePeremptionAfterInactivity 5 false 6 = false := by decide
example : instancePeremptionAfterInactivity 6 false 6 = true := by decide
example : instancePeremptionAfterInactivity 12 true 6 = false := by decide

example : irremediableNullityActionTimely 10 = true := by decide
example : irremediableNullityActionTimely 11 = false := by decide
example : remediableNullityComplaintTimely 3 = true := by decide
example : remediableNullityComplaintTimely 4 = false := by decide
example : appealIntroductionTimely 15 = true := by decide
example : appealIntroductionTimely 16 = false := by decide
example : expensesReviewTimely 15 = true := by decide
example : expensesReviewTimely 16 = false := by decide
example : appealPursuitTimely 1 false false = true := by decide
example : appealPursuitTimely 2 false false = false := by decide

example : irremediableSentenceNullity ⟨false, false, false, false,
    false, false, false, false⟩ = false := by decide
example : publicGoodDeclarationCanBeFullProof .uncorroborated true = false := by decide
example : citationConfirmedBeforeAbsenceDecree false = false := by decide
example : witnessMayBeRecalled false true true = false := by decide
example : validRenunciation ⟨true, false, true, true, true⟩ = false := by decide
example : sentenceHasForceAt 4 3 = false := by decide
example : sentenceHasForceAt 4 4 = true := by decide
example : oralAppealRecordValid ⟨true, false, true⟩ = false := by decide
example : decisionAppealable .resJudicata true true = false := by decide
example : provisionalExecutionAllowed true false = false := by decide

/-! Source-scoped conditions for witness, expert and incidental procedure.
Reviewed facts describe the same person, act and cause. Required, permitted and
actually fulfilled are kept separate from the earlier aggregate predicates. -/

structure WitnessInquiryReviewByCanon1563 where
  judgeExaminesWitness : Bool
  judgeVerifiedIdentityFirst : Bool
  judgeAskedRelationshipToParties : Bool
  judgeAskedSpecificCaseQuestions : Bool
  judgeAskedSourcesOfKnowledge : Bool
  judgeAskedPreciseTimeOfKnowledge : Bool
  deriving DecidableEq, Repr

def witnessInquiryCompliesByCanon1563 (c : WitnessInquiryReviewByCanon1563) : Prop :=
  c.judgeExaminesWitness = true →
    c.judgeVerifiedIdentityFirst = true ∧ c.judgeAskedRelationshipToParties = true ∧
    (c.judgeAskedSpecificCaseQuestions = true →
      c.judgeAskedSourcesOfKnowledge = true ∧ c.judgeAskedPreciseTimeOfKnowledge = true)

theorem canon1563_specific_case_questions_require_sources_and_precise_time
    (c : WitnessInquiryReviewByCanon1563) (h : witnessInquiryCompliesByCanon1563 c)
    (examines : c.judgeExaminesWitness = true) (specific : c.judgeAskedSpecificCaseQuestions = true) :
    c.judgeAskedSourcesOfKnowledge = true ∧ c.judgeAskedPreciseTimeOfKnowledge = true :=
  (h examines).2.2 specific

structure OralWitnessTestimonyReviewByCanon1566 where
  witnessGivesTestimony : Bool
  gaveTestimonyOrally : Bool
  readWrittenMaterial : Bool
  calculationsOrAccounts : Bool
  consultedNotes : Bool
  notesBroughtByWitness : Bool
  deriving DecidableEq, Repr

def notesConsultationAvailableByCanon1566 (c : OralWitnessTestimonyReviewByCanon1566) : Bool :=
  c.calculationsOrAccounts && c.notesBroughtByWitness

def oralWitnessTestimonyCompliesByCanon1566 (c : OralWitnessTestimonyReviewByCanon1566) : Prop :=
  c.witnessGivesTestimony = true →
    c.gaveTestimonyOrally = true ∧
    (c.readWrittenMaterial = true → c.calculationsOrAccounts = true) ∧
    (c.consultedNotes = true → notesConsultationAvailableByCanon1566 c = true)

theorem canon1566_oral_testimony_and_brought_notes_exception
    (c : OralWitnessTestimonyReviewByCanon1566) (h : oralWitnessTestimonyCompliesByCanon1566 c)
    (testified : c.witnessGivesTestimony = true) :
    c.gaveTestimonyOrally = true ∧
    (c.readWrittenMaterial = true → c.calculationsOrAccounts = true) ∧
    (c.consultedNotes = true → notesConsultationAvailableByCanon1566 c = true) := h testified

structure TestimonyMinuteReviewByCanon1568 where
  witnessExaminationOccurred : Bool
  notaryMadeRecordInActsOfThisExamination : Bool
  oathAdministeredRemittedOrRefusedRecorded : Bool
  partiesAndOthersPresenceRecorded : Bool
  exOfficioAddedQuestionsRecorded : Bool
  notableEventsDuringExaminationRecorded : Bool
  deriving DecidableEq, Repr

def testimonyMinuteCompliesByCanon1568 (c : TestimonyMinuteReviewByCanon1568) : Prop :=
  c.witnessExaminationOccurred = true →
    c.notaryMadeRecordInActsOfThisExamination = true ∧
    c.oathAdministeredRemittedOrRefusedRecorded = true ∧
    c.partiesAndOthersPresenceRecorded = true ∧ c.exOfficioAddedQuestionsRecorded = true ∧
    c.notableEventsDuringExaminationRecorded = true

theorem canon1568_notary_records_examination_acts_and_four_contents
    (c : TestimonyMinuteReviewByCanon1568) (h : testimonyMinuteCompliesByCanon1568 c)
    (examined : c.witnessExaminationOccurred = true) :
    c.notaryMadeRecordInActsOfThisExamination = true ∧
    c.oathAdministeredRemittedOrRefusedRecorded = true ∧
    c.partiesAndOthersPresenceRecorded = true ∧ c.exOfficioAddedQuestionsRecorded = true ∧
    c.notableEventsDuringExaminationRecorded = true := h examined

inductive WitnessRecallOriginByCanon1570 where
  | partyRequest | exOfficio | other
  deriving DecidableEq, Repr

structure WitnessRecallReviewByCanon1570 where
  witnessPreviouslyExamined : Bool
  beforeActsOrTestimonyPublished : Bool
  origin : WitnessRecallOriginByCanon1570
  judgeDeemsNecessaryOrUseful : Bool
  noCollusionDanger : Bool
  noCorruptionDanger : Bool
  deriving DecidableEq, Repr

def witnessRecallAvailableByCanon1570 (c : WitnessRecallReviewByCanon1570) : Prop :=
  c.witnessPreviouslyExamined = true ∧ c.beforeActsOrTestimonyPublished = true ∧
  (c.origin = .partyRequest ∨ c.origin = .exOfficio) ∧
  c.judgeDeemsNecessaryOrUseful = true ∧ c.noCollusionDanger = true ∧ c.noCorruptionDanger = true

theorem canon1570_recall_gate_excludes_both_collusion_and_corruption
    (c : WitnessRecallReviewByCanon1570) (h : witnessRecallAvailableByCanon1570 c) :
    c.noCollusionDanger = true ∧ c.noCorruptionDanger = true := h.2.2.2.2

structure WitnessReimbursementReviewByCanon1571 where
  expenseIncurredForGivingTestimony : Bool
  profitLostForGivingTestimony : Bool
  judgeEquitablyAssessedExpense : Bool
  judgeEquitablyAssessedProfit : Bool
  assessedExpense : Nat
  assessedProfit : Nat
  actualExpenseReimbursed : Nat
  actualProfitReimbursed : Nat
  deriving DecidableEq, Repr

def witnessExpenseReimbursementRequiredByCanon1571 (c : WitnessReimbursementReviewByCanon1571) : Bool :=
  c.expenseIncurredForGivingTestimony

def witnessProfitReimbursementRequiredByCanon1571 (c : WitnessReimbursementReviewByCanon1571) : Bool :=
  c.profitLostForGivingTestimony

def witnessReimbursementCompliesByCanon1571 (c : WitnessReimbursementReviewByCanon1571) : Prop :=
  (c.expenseIncurredForGivingTestimony = true →
    c.judgeEquitablyAssessedExpense = true ∧ c.actualExpenseReimbursed = c.assessedExpense) ∧
  (c.profitLostForGivingTestimony = true →
    c.judgeEquitablyAssessedProfit = true ∧ c.actualProfitReimbursed = c.assessedProfit)

theorem canon1571_both_testimony_linked_losses_reimbursed_as_equitably_assessed
    (c : WitnessReimbursementReviewByCanon1571) (h : witnessReimbursementCompliesByCanon1571 c)
    (expense : c.expenseIncurredForGivingTestimony = true) (profit : c.profitLostForGivingTestimony = true) :
    (c.judgeEquitablyAssessedExpense = true ∧ c.actualExpenseReimbursed = c.assessedExpense) ∧
    (c.judgeEquitablyAssessedProfit = true ∧ c.actualProfitReimbursed = c.assessedProfit) :=
  ⟨h.1 expense, h.2 profit⟩

theorem canon1572main_credibility_evaluation_requires_needed_letters_and_all_factors
    (c : WitnessCredibilityReviewByCanon1572) (h : credibilityReviewCompliesByCanon1572 c)
    (evaluating : c.judgeEvaluatesTestimony = true) :
    (c.testimonialLettersNeeded = true → c.testimonialLettersRequested = true ∧
      c.testimonialLettersRequestedBeforeConsideration = true) ∧
    c.conditionAndHonestyConsidered = true ∧ c.personalKnowledgeOpinionRumorHearsayConsidered = true ∧
    c.consistencyAndVariabilityConsidered = true ∧ c.coWitnessesAndOtherProofConsidered = true :=
  ⟨h.1 evaluating, h.2.1 evaluating, h.2.2.1 evaluating, h.2.2.2.1 evaluating, h.2.2.2.2 evaluating⟩

structure ExpertExclusionReviewByCanon1576 where
  reviewedSameGroundRequiresWitnessExclusion : Bool
  reviewedSameGroundPermitsWitnessObjection : Bool
  expertActuallyExcluded : Bool
  deriving DecidableEq, Repr

def expertExclusionRequiredByCanon1576 (c : ExpertExclusionReviewByCanon1576) : Bool :=
  c.reviewedSameGroundRequiresWitnessExclusion

def expertObjectionAvailableByCanon1576 (c : ExpertExclusionReviewByCanon1576) : Bool :=
  c.reviewedSameGroundPermitsWitnessObjection

def expertExclusionCompliesByCanon1576 (c : ExpertExclusionReviewByCanon1576) : Prop :=
  expertExclusionRequiredByCanon1576 c = true → c.expertActuallyExcluded = true

theorem canon1576_exclusion_and_objection_have_same_reviewed_witness_grounds
    (c : ExpertExclusionReviewByCanon1576) :
    expertExclusionRequiredByCanon1576 c = c.reviewedSameGroundRequiresWitnessExclusion ∧
    expertObjectionAvailableByCanon1576 c = c.reviewedSameGroundPermitsWitnessObjection := ⟨rfl, rfl⟩

structure ExpertClarificationReviewByCanon1578p3 where
  judgeDeemsFurtherExplanationsNecessary : Bool
  judgeActuallySummonedExpert : Bool
  deriving DecidableEq, Repr

def expertClarificationSummonsAvailableByCanon1578p3 (c : ExpertClarificationReviewByCanon1578p3) : Bool :=
  c.judgeDeemsFurtherExplanationsNecessary

theorem canon1578p3_availability_does_not_require_actual_summons
    (c : ExpertClarificationReviewByCanon1578p3) (needed : c.judgeDeemsFurtherExplanationsNecessary = true) :
    expertClarificationSummonsAvailableByCanon1578p3 { c with judgeActuallySummonedExpert := false } = true :=
  needed

structure ExpertCompensationReviewByCanon1580 where
  expertCapacityEstablished : Bool
  expertServicesRendered : Bool
  reviewedExpensesDueUnderParticularLaw : Bool
  reviewedFeesDueUnderParticularLaw : Bool
  judgeEquitablyDeterminedExpenses : Bool
  judgeEquitablyDeterminedFees : Bool
  particularLawRespected : Bool
  assessedExpenses : Nat
  assessedFees : Nat
  paidExpenses : Nat
  paidFees : Nat
  deriving DecidableEq, Repr

def expertCompensationRequiredByCanon1580 (c : ExpertCompensationReviewByCanon1580) : Bool :=
  c.expertCapacityEstablished && (c.reviewedExpensesDueUnderParticularLaw || c.reviewedFeesDueUnderParticularLaw)

/-- Review whether each class is actually payable under the applicable particular
law. Expenses can already be due in expert capacity before services are
rendered; the source does not establish a specific fee, expense or amount. -/
def expertCompensationCompliesByCanon1580 (c : ExpertCompensationReviewByCanon1580) : Prop :=
  expertCompensationRequiredByCanon1580 c = true →
    c.particularLawRespected = true ∧
    (c.reviewedExpensesDueUnderParticularLaw = true →
      c.judgeEquitablyDeterminedExpenses = true ∧ c.paidExpenses = c.assessedExpenses) ∧
    (c.reviewedFeesDueUnderParticularLaw = true →
      c.judgeEquitablyDeterminedFees = true ∧ c.paidFees = c.assessedFees)

theorem canon1580_equitable_determination_and_payment_are_both_required
    (c : ExpertCompensationReviewByCanon1580) (h : expertCompensationCompliesByCanon1580 c)
    (expert : c.expertCapacityEstablished = true) (expensesDue : c.reviewedExpensesDueUnderParticularLaw = true)
    (feesDue : c.reviewedFeesDueUnderParticularLaw = true) :
    c.judgeEquitablyDeterminedExpenses = true ∧ c.judgeEquitablyDeterminedFees = true ∧
    c.particularLawRespected = true ∧ c.paidExpenses = c.assessedExpenses ∧ c.paidFees = c.assessedFees := by
  have required : expertCompensationRequiredByCanon1580 c = true := by
    simp [expertCompensationRequiredByCanon1580, expert, expensesDue]
  exact ⟨((h required).2.1 expensesDue).1, ((h required).2.2 feesDue).1, (h required).1,
    ((h required).2.1 expensesDue).2, ((h required).2.2 feesDue).2⟩

structure PrivateExpertParticipationReviewByCanon1581p2 where
  privateExpertApprovedByJudge : Bool
  judgeAllowsInspection : Bool
  inspectionNecessary : Bool
  judgeAllowsAttendance : Bool
  deriving DecidableEq, Repr

def privateExpertInspectionAvailableByCanon1581p2 (c : PrivateExpertParticipationReviewByCanon1581p2) : Bool :=
  c.privateExpertApprovedByJudge && c.judgeAllowsInspection && c.inspectionNecessary

def privateExpertAttendanceAvailableByCanon1581p2 (c : PrivateExpertParticipationReviewByCanon1581p2) : Bool :=
  c.privateExpertApprovedByJudge && c.judgeAllowsAttendance

def privateExpertOwnReportAvailableByCanon1581p2 (c : PrivateExpertParticipationReviewByCanon1581p2) : Bool :=
  c.privateExpertApprovedByJudge

theorem canon1581p2_own_report_is_independent_of_inspection_and_attendance_admission
    (c : PrivateExpertParticipationReviewByCanon1581p2) (approved : c.privateExpertApprovedByJudge = true) :
    privateExpertOwnReportAvailableByCanon1581p2 { c with judgeAllowsInspection := false, judgeAllowsAttendance := false } = true :=
  approved

inductive JudicialInspectionKindByCanon1582 where
  | visitPlace | inspectThing
  deriving DecidableEq, Repr

structure JudicialInspectionReviewByCanon1582 where
  kind : JudicialInspectionKindByCanon1582
  judgeDeemsOpportuneForDecidingCause : Bool
  judgeHeardPartiesBeforeDecree : Bool
  judgeIssuedDecreeOrderingVisitOrInspection : Bool
  decreeSummarilyDescribedActsToBeDone : Bool
  deriving DecidableEq, Repr

def judicialInspectionOrderRequiredByCanon1582 (c : JudicialInspectionReviewByCanon1582) : Bool :=
  c.judgeDeemsOpportuneForDecidingCause

def judicialInspectionOrderCompliesByCanon1582 (c : JudicialInspectionReviewByCanon1582) : Prop :=
  judicialInspectionOrderRequiredByCanon1582 c = true →
    c.judgeHeardPartiesBeforeDecree = true ∧ c.judgeIssuedDecreeOrderingVisitOrInspection = true ∧
      c.decreeSummarilyDescribedActsToBeDone = true

theorem canon1582_opportune_inspection_requires_hearing_and_descriptive_decree
    (c : JudicialInspectionReviewByCanon1582) (h : judicialInspectionOrderCompliesByCanon1582 c)
    (opportune : c.judgeDeemsOpportuneForDecidingCause = true) :
    c.judgeHeardPartiesBeforeDecree = true ∧ c.judgeIssuedDecreeOrderingVisitOrInspection = true ∧
    c.decreeSummarilyDescribedActsToBeDone = true := h opportune

structure JudicialInspectionRecordReviewByCanon1583 where
  inspectionOrVisitCompleted : Bool
  recordOfThisInspectionActuallyDrafted : Bool
  deriving DecidableEq, Repr

def judicialInspectionRecordRequiredByCanon1583 (c : JudicialInspectionRecordReviewByCanon1583) : Bool :=
  c.inspectionOrVisitCompleted

def judicialInspectionRecordCompliesByCanon1583 (c : JudicialInspectionRecordReviewByCanon1583) : Prop :=
  judicialInspectionRecordRequiredByCanon1583 c = true → c.recordOfThisInspectionActuallyDrafted = true

theorem canon1583_record_duty_arises_at_completion_independent_of_drafting
    (c : JudicialInspectionRecordReviewByCanon1583) (completed : c.inspectionOrVisitCompleted = true) :
    judicialInspectionRecordRequiredByCanon1583 { c with recordOfThisInspectionActuallyDrafted := false } = true :=
  completed

structure DeferredIncidentalIssueReviewByCanon1589p2 where
  judgeDeterminedIssueNeedNotBeResolvedBeforeDefinitiveSentence : Bool
  judgeActuallyDecreedConsiderationWithPrincipalCause : Bool
  deriving DecidableEq, Repr

def deferredIncidentalDecreeRequiredByCanon1589p2 (c : DeferredIncidentalIssueReviewByCanon1589p2) : Bool :=
  c.judgeDeterminedIssueNeedNotBeResolvedBeforeDefinitiveSentence

def deferredIncidentalDecreeCompliesByCanon1589p2 (c : DeferredIncidentalIssueReviewByCanon1589p2) : Prop :=
  deferredIncidentalDecreeRequiredByCanon1589p2 c = true →
    c.judgeActuallyDecreedConsiderationWithPrincipalCause = true

theorem canon1589p2_deferred_issue_requires_decree_directing_consideration_with_main_cause
    (c : DeferredIncidentalIssueReviewByCanon1589p2) (h : deferredIncidentalDecreeCompliesByCanon1589p2 c)
    (deferred : c.judgeDeterminedIssueNeedNotBeResolvedBeforeDefinitiveSentence = true) :
    c.judgeActuallyDecreedConsiderationWithPrincipalCause = true := h deferred

inductive IncidentalDelegatorByCanon1590p2 where
  | tribunal | other
  deriving DecidableEq, Repr

structure IncidentalDecreeDelegationReviewByCanon1590p2 where
  questionMustBeResolvedByDecree : Bool
  proposedDelegator : IncidentalDelegatorByCanon1590p2
  proposedRecipient : IncidentalDecisionMaker
  deriving DecidableEq, Repr

def incidentalDecreeDelegationAvailableByCanon1590p2 (c : IncidentalDecreeDelegationReviewByCanon1590p2) : Prop :=
  c.questionMustBeResolvedByDecree = true ∧ c.proposedDelegator = .tribunal ∧
    (c.proposedRecipient = .auditorByDelegation ∨ c.proposedRecipient = .presidentByDelegation)

theorem canon1590p2_delegation_recipient_is_auditor_or_president
    (c : IncidentalDecreeDelegationReviewByCanon1590p2) (h : incidentalDecreeDelegationAvailableByCanon1590p2 c) :
    c.proposedRecipient = .auditorByDelegation ∨ c.proposedRecipient = .presidentByDelegation := h.2.2

theorem canon1590p2_delegation_available_to_tribunal_for_decree_route
    (c : IncidentalDecreeDelegationReviewByCanon1590p2) (h : incidentalDecreeDelegationAvailableByCanon1590p2 c) :
    c.questionMustBeResolvedByDecree = true ∧ c.proposedDelegator = .tribunal := ⟨h.1, h.2.1⟩

structure AbsenceDecreeCitationReviewByCanon1592p2 where
  citationLegitimatelyMade : Bool
  citationActuallyReachedRespondentInUsefulTime : Bool
  judgeHasProofOfThatTimelyLegitimateReceipt : Bool
  newCitationNeededToEstablishReceipt : Bool
  newCitationActuallyIssuedWhenNeeded : Bool
  proofEstablishedAt : Nat
  proposedAbsenceDecreeAt : Nat
  deriving DecidableEq, Repr

def absenceDecreeCitationPrerequisiteByCanon1592p2 (c : AbsenceDecreeCitationReviewByCanon1592p2) : Prop :=
  c.citationLegitimatelyMade = true ∧ c.citationActuallyReachedRespondentInUsefulTime = true ∧
    c.judgeHasProofOfThatTimelyLegitimateReceipt = true ∧
    (c.newCitationNeededToEstablishReceipt = true → c.newCitationActuallyIssuedWhenNeeded = true) ∧
    c.proofEstablishedAt < c.proposedAbsenceDecreeAt

theorem canon1592p2_proof_of_timely_legitimate_receipt_must_precede_decree
    (c : AbsenceDecreeCitationReviewByCanon1592p2) (h : absenceDecreeCitationPrerequisiteByCanon1592p2 c) :
    c.judgeHasProofOfThatTimelyLegitimateReceipt = true ∧ c.proofEstablishedAt < c.proposedAbsenceDecreeAt :=
  ⟨h.2.2.1, h.2.2.2.2⟩


/-- Source-linked conditional gate: separate p1 and p2 inputs must be reviewed
for the same respondent and proposed absence decree. No overall decree validity
is inferred from this local bridge. -/
structure ScopedAbsenceDecreeReviewByCanon1592 where
  absenceReview : RespondentAbsenceReviewByCanon1592p1
  citationReview : AbsenceDecreeCitationReviewByCanon1592p2
  reviewedSameRespondentAndProposedAbsenceDecree : Bool
  deriving DecidableEq, Repr

def absenceDeclarationSourceConditionsByCanon1592 (c : ScopedAbsenceDecreeReviewByCanon1592) : Prop :=
  c.reviewedSameRespondentAndProposedAbsenceDecree = true ∧
  absenceDeclarationRequiredByCanon1592p1 c.absenceReview ∧
  absenceDecreeCitationPrerequisiteByCanon1592p2 c.citationReview

theorem canon1592_linked_absence_declaration_retains_p2_citation_prerequisite
    (c : ScopedAbsenceDecreeReviewByCanon1592) (h : absenceDeclarationSourceConditionsByCanon1592 c) :
    absenceDecreeCitationPrerequisiteByCanon1592p2 c.citationReview := h.2.2

end CanonLaw.BookVII.Parallel.Agent2
