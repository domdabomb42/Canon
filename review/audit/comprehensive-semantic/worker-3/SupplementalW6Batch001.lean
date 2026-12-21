import CanonLaw.BookVII.Parallel.Agent2
import CanonLaw.BookVII.ProceduralRules

/-! Supplemental zero-credit owner remediation tests for W6 Batch 001.
   Original W6 receipts/fixtures are untouched. All model inputs are local
   facts for the same reviewed procedure, not assertions of legal reality. -/
namespace ComprehensiveSemantic.Worker3.W6Batch001
open CanonLaw.BookVII.ProceduralRules CanonLaw.BookVII.Parallel.Agent2

-- CIC:1562:p1: duty and completion independent of oath.
example : truthReminderRequiredByCanon1562p1 ⟨true, false⟩ = true := rfl
example : truthReminderCompliesByCanon1562p1 ⟨true, true⟩ = true := rfl
example : truthReminderCompliesByCanon1562p1 ⟨true, false⟩ = false := rfl
example : truthReminderCompliesByCanon1562p1 ⟨false, false⟩ = true := rfl

-- CIC:1562:p2: refusal requires hearing without oath; c1532 governs the offer.
example : oathProcedureCompliesByCanon1562p2 ⟨true, true, false, false⟩ := by
  simp [oathProcedureCompliesByCanon1562p2]
example : oathProcedureCompliesByCanon1562p2 ⟨true, true, true, true⟩ := by
  simp [oathProcedureCompliesByCanon1562p2]
example : ¬ oathProcedureCompliesByCanon1562p2 ⟨true, true, true, false⟩ := by
  simp [oathProcedureCompliesByCanon1562p2]
example : ¬ oathProcedureCompliesByCanon1562p2 ⟨true, false, false, false⟩ := by
  simp [oathProcedureCompliesByCanon1562p2]
example : oathProcedureCompliesByCanon1562p2 ⟨false, false, false, false⟩ := by
  simp [oathProcedureCompliesByCanon1562p2]

-- CIC:1563: prior identity, relation, and optional knowledge inquiries only for specific questions.
def complete1563 : WitnessInquiryReviewByCanon1563 := ⟨true,true,true,true,true,true⟩
example : witnessInquiryCompliesByCanon1563 complete1563 := by
  simp [witnessInquiryCompliesByCanon1563, complete1563]
example : ¬ witnessInquiryCompliesByCanon1563 { complete1563 with judgeAskedSourcesOfKnowledge := false } := by
  simp [witnessInquiryCompliesByCanon1563, complete1563]
example : ¬ witnessInquiryCompliesByCanon1563 { complete1563 with judgeAskedPreciseTimeOfKnowledge := false } := by
  simp [witnessInquiryCompliesByCanon1563, complete1563]
example : witnessInquiryCompliesByCanon1563 { complete1563 with judgeAskedSpecificCaseQuestions := false, judgeAskedSourcesOfKnowledge := false, judgeAskedPreciseTimeOfKnowledge := false } := by
  simp [witnessInquiryCompliesByCanon1563, complete1563]
example : ¬ witnessInquiryCompliesByCanon1563 { complete1563 with judgeVerifiedIdentityFirst := false } := by
  simp [witnessInquiryCompliesByCanon1563, complete1563]

-- CIC:1564: distinguish each express form constraint.
def good1564 : WitnessQuestionFormByCanon1564 := ⟨true,true,true,true,true,true,true,true⟩
example : witnessQuestionCompliesByCanon1564 good1564 := by simp [witnessQuestionCompliesByCanon1564, good1564]
example : ¬ witnessQuestionCompliesByCanon1564 { good1564 with brief := false } := by simp [witnessQuestionCompliesByCanon1564, good1564]
example : ¬ witnessQuestionCompliesByCanon1564 { good1564 with adaptedToWitnessCapacity := false } := by simp [witnessQuestionCompliesByCanon1564, good1564]
example : ¬ witnessQuestionCompliesByCanon1564 { good1564 with coversNoMultipleMatters := false } := by simp [witnessQuestionCompliesByCanon1564, good1564]
example : ¬ witnessQuestionCompliesByCanon1564 { good1564 with notCaptious := false } := by simp [witnessQuestionCompliesByCanon1564, good1564]
example : ¬ witnessQuestionCompliesByCanon1564 { good1564 with notDeceptive := false } := by simp [witnessQuestionCompliesByCanon1564, good1564]
example : ¬ witnessQuestionCompliesByCanon1564 { good1564 with notSuggestingAnswer := false } := by simp [witnessQuestionCompliesByCanon1564, good1564]
example : ¬ witnessQuestionCompliesByCanon1564 { good1564 with notOffensive := false } := by simp [witnessQuestionCompliesByCanon1564, good1564]
example : ¬ witnessQuestionCompliesByCanon1564 { good1564 with relevantToPendingCause := false } := by simp [witnessQuestionCompliesByCanon1564, good1564]

-- CIC:1566: oral requirement, reading exception, and carried notes.
example : oralWitnessTestimonyCompliesByCanon1566 ⟨true,true,false,false,false,false⟩ := by
  simp [oralWitnessTestimonyCompliesByCanon1566, notesConsultationAvailableByCanon1566]
example : oralWitnessTestimonyCompliesByCanon1566 ⟨true,true,true,true,true,true⟩ := by
  simp [oralWitnessTestimonyCompliesByCanon1566, notesConsultationAvailableByCanon1566]
example : ¬ oralWitnessTestimonyCompliesByCanon1566 ⟨true,true,true,false,false,false⟩ := by
  simp [oralWitnessTestimonyCompliesByCanon1566, notesConsultationAvailableByCanon1566]
example : ¬ oralWitnessTestimonyCompliesByCanon1566 ⟨true,true,true,true,true,false⟩ := by
  simp [oralWitnessTestimonyCompliesByCanon1566, notesConsultationAvailableByCanon1566]
example : ¬ oralWitnessTestimonyCompliesByCanon1566 ⟨true,false,true,true,true,true⟩ := by
  simp [oralWitnessTestimonyCompliesByCanon1566, notesConsultationAvailableByCanon1566]

-- CIC:1567:p1 and p2 cross-reference: immediate writing or completed tape route.
def noTape1567 : TapeRecordingReviewByCanon1567p2 := ⟨false,false,false,false,false⟩
def validTape1567 : TapeRecordingReviewByCanon1567p2 := ⟨true,true,true,true,true⟩
def immediate1567 : WitnessResponseRecordByCanon1567p1 := ⟨true,true,true,true,true,noTape1567⟩
def delayed1567 : WitnessResponseRecordByCanon1567p1 := ⟨true,true,false,true,true,validTape1567⟩
example : notaryResponseRecordCompliesByCanon1567p1 immediate1567 := by
  simp [notaryResponseRecordCompliesByCanon1567p1, immediate1567]
example : ¬ notaryResponseRecordCompliesByCanon1567p1 { immediate1567 with immediatelyRecorded := false } := by
  simp [notaryResponseRecordCompliesByCanon1567p1, completedTapeRecordingRouteByCanon1567p2, immediate1567, noTape1567]
example : ¬ notaryResponseRecordCompliesByCanon1567p1 { immediate1567 with notaryReducedResponseToWriting := false } := by
  simp [notaryResponseRecordCompliesByCanon1567p1, immediate1567]
example : ¬ notaryResponseRecordCompliesByCanon1567p1 { immediate1567 with exactTestimonyWordsRecorded := false } := by
  simp [notaryResponseRecordCompliesByCanon1567p1, immediate1567]
example : notaryResponseRecordCompliesByCanon1567p1 { immediate1567 with directlyTouchesTrialMatter := false, exactTestimonyWordsRecorded := false } := by
  simp [notaryResponseRecordCompliesByCanon1567p1, immediate1567]
example : completedTapeRecordingRouteByCanon1567p2 validTape1567 := by
  simp [completedTapeRecordingRouteByCanon1567p2, validTape1567]
example : notaryResponseRecordCompliesByCanon1567p1 delayed1567 := by
  simp [notaryResponseRecordCompliesByCanon1567p1, completedTapeRecordingRouteByCanon1567p2, delayed1567, validTape1567]
example : ¬ notaryResponseRecordCompliesByCanon1567p1 { delayed1567 with tapeRecordingReview := { validTape1567 with tapeRecordingAdmitted := false } } := by
  simp [notaryResponseRecordCompliesByCanon1567p1, completedTapeRecordingRouteByCanon1567p2, delayed1567, validTape1567]
example : ¬ notaryResponseRecordCompliesByCanon1567p1 { delayed1567 with tapeRecordingReview := { validTape1567 with responsesLaterTranscribed := false } } := by
  simp [notaryResponseRecordCompliesByCanon1567p1, completedTapeRecordingRouteByCanon1567p2, delayed1567, validTape1567]
example : ¬ notaryResponseRecordCompliesByCanon1567p1 { delayed1567 with tapeRecordingReview := { validTape1567 with deponentSignedTranscription := false } } := by
  simp [notaryResponseRecordCompliesByCanon1567p1, completedTapeRecordingRouteByCanon1567p2, delayed1567, validTape1567]
example : notaryResponseRecordCompliesByCanon1567p1 { delayed1567 with tapeRecordingReview := { validTape1567 with deponentSignaturePossible := false, deponentSignedTranscription := false } } := by
  simp [notaryResponseRecordCompliesByCanon1567p1, completedTapeRecordingRouteByCanon1567p2, delayed1567, validTape1567]
example : ¬ notaryResponseRecordCompliesByCanon1567p1 { delayed1567 with exactTestimonyWordsRecorded := false } := by
  simp [notaryResponseRecordCompliesByCanon1567p1, completedTapeRecordingRouteByCanon1567p2, delayed1567, validTape1567]

-- CIC:1567:p2: conditional permission and actual-use compliance separate.
example : tapeRecordingMayBeAdmittedOnConditionsByCanon1567p2 true true true = true := rfl
example : tapeRecordingMayBeAdmittedOnConditionsByCanon1567p2 true false false = true := rfl
example : tapeRecordingMayBeAdmittedOnConditionsByCanon1567p2 false true true = false := rfl
example : tapeRecordingMayBeAdmittedOnConditionsByCanon1567p2 true true false = false := rfl
example : actualTapeRecordingUseCompliesByCanon1567p2 noTape1567 := by
  simp [actualTapeRecordingUseCompliesByCanon1567p2, noTape1567]
example : actualTapeRecordingUseCompliesByCanon1567p2 validTape1567 := by
  simp [actualTapeRecordingUseCompliesByCanon1567p2, completedTapeRecordingRouteByCanon1567p2, validTape1567]
example : ¬ actualTapeRecordingUseCompliesByCanon1567p2 { validTape1567 with tapeRecordingAdmitted := false } := by
  simp [actualTapeRecordingUseCompliesByCanon1567p2, completedTapeRecordingRouteByCanon1567p2, validTape1567]
example : ¬ actualTapeRecordingUseCompliesByCanon1567p2 { validTape1567 with responsesLaterTranscribed := false } := by
  simp [actualTapeRecordingUseCompliesByCanon1567p2, completedTapeRecordingRouteByCanon1567p2, validTape1567]
example : ¬ actualTapeRecordingUseCompliesByCanon1567p2 { validTape1567 with deponentSignedTranscription := false } := by
  simp [actualTapeRecordingUseCompliesByCanon1567p2, completedTapeRecordingRouteByCanon1567p2, validTape1567]
example : notaryResponseRecordCompliesByCanon1567p1 { immediate1567 with tapeRecordingReview := { validTape1567 with tapeRecordingAdmitted := false } } := by
  simp [notaryResponseRecordCompliesByCanon1567p1, immediate1567]
example : ¬ actualTapeRecordingUseCompliesByCanon1567p2
    { immediate1567 with tapeRecordingReview := { validTape1567 with tapeRecordingAdmitted := false } }.tapeRecordingReview := by
  simp [actualTapeRecordingUseCompliesByCanon1567p2, completedTapeRecordingRouteByCanon1567p2, immediate1567, validTape1567]

-- CIC:1568: notary record in acts and relevant witness-examination content.
def complete1568 : TestimonyMinuteReviewByCanon1568 := ⟨true,true,true,true,true,true⟩
example : testimonyMinuteCompliesByCanon1568 complete1568 := by simp [testimonyMinuteCompliesByCanon1568, complete1568]
example : ¬ testimonyMinuteCompliesByCanon1568 { complete1568 with notaryMadeRecordInActsOfThisExamination := false } := by
  simp [testimonyMinuteCompliesByCanon1568, complete1568]
example : ¬ testimonyMinuteCompliesByCanon1568 { complete1568 with exOfficioAddedQuestionsRecorded := false } := by
  simp [testimonyMinuteCompliesByCanon1568, complete1568]
example : testimonyMinuteCompliesByCanon1568 ⟨false,false,false,false,false,false⟩ := by
  simp [testimonyMinuteCompliesByCanon1568]

-- CIC:1569:p1: each review route, and all revision opportunities independently.
def complete1569p1 : DepositionReviewByCanon1569p1 := ⟨true,true,true,false,true,true,true,true⟩
example : depositionReviewCompliesByCanon1569p1 complete1569p1 := by simp [depositionReviewCompliesByCanon1569p1, complete1569p1]
example : depositionReviewCompliesByCanon1569p1 { complete1569p1 with writtenDepositionReadToWitness := false, recordedDepositionPlayedToWitness := true } := by
  simp [depositionReviewCompliesByCanon1569p1, complete1569p1]
example : ¬ depositionReviewCompliesByCanon1569p1 { complete1569p1 with writtenDepositionReadToWitness := false } := by simp [depositionReviewCompliesByCanon1569p1, complete1569p1]
example : ¬ depositionReviewCompliesByCanon1569p1 { complete1569p1 with reviewPerformedAtEndOfExamination := false } := by simp [depositionReviewCompliesByCanon1569p1, complete1569p1]
example : ¬ depositionReviewCompliesByCanon1569p1 { complete1569p1 with opportunityToDelete := false } := by simp [depositionReviewCompliesByCanon1569p1, complete1569p1]
example : ¬ depositionReviewCompliesByCanon1569p1 { complete1569p1 with opportunityToAdd := false } := by simp [depositionReviewCompliesByCanon1569p1, complete1569p1]
example : ¬ depositionReviewCompliesByCanon1569p1 { complete1569p1 with opportunityToVary := false } := by simp [depositionReviewCompliesByCanon1569p1, complete1569p1]
example : depositionReviewCompliesByCanon1569p1 ⟨false,false,false,false,false,false,false,false⟩ := by simp [depositionReviewCompliesByCanon1569p1]

-- CIC:1569:p2: ordinary signatures or c1473 substitute for witness only.
def signed1569 : DepositionSignaturesByCanon1569p2 := ⟨true,.signed,true,true,false,false,false,false⟩
def unable1569 : DepositionSignaturesByCanon1569p2 := ⟨true,.unable,true,true,true,true,true,true⟩
example : depositionSignaturesComplyByCanon1569p2 signed1569 := by simp [depositionSignaturesComplyByCanon1569p2, witnessSignatureCompliesByCanon1473, signed1569]
example : depositionSignaturesComplyByCanon1569p2 unable1569 := by simp [depositionSignaturesComplyByCanon1569p2, witnessSignatureCompliesByCanon1473, unable1569]
example : depositionSignaturesComplyByCanon1569p2 { unable1569 with witnessSignatureStatus := .unwilling } := by simp [depositionSignaturesComplyByCanon1569p2, witnessSignatureCompliesByCanon1473, unable1569]
example : ¬ depositionSignaturesComplyByCanon1569p2 { unable1569 with witnessSignatureStatus := .missingWithoutReason } := by simp [depositionSignaturesComplyByCanon1569p2, witnessSignatureCompliesByCanon1473, unable1569]
example : ¬ depositionSignaturesComplyByCanon1569p2 { unable1569 with inabilityOrUnwillingnessNotedInActs := false } := by simp [depositionSignaturesComplyByCanon1569p2, witnessSignatureCompliesByCanon1473, unable1569]
example : ¬ depositionSignaturesComplyByCanon1569p2 { unable1569 with actReadVerbatimToWitness := false } := by simp [depositionSignaturesComplyByCanon1569p2, witnessSignatureCompliesByCanon1473, unable1569]
example : ¬ depositionSignaturesComplyByCanon1569p2 { unable1569 with judgeAttestedVerbatimReadingAndMissingSignatureReason := false } := by simp [depositionSignaturesComplyByCanon1569p2, witnessSignatureCompliesByCanon1473, unable1569]
example : ¬ depositionSignaturesComplyByCanon1569p2 { unable1569 with witnessSignatureStatus := .unwilling, notaryAttestedVerbatimReadingAndMissingSignatureReason := false } := by simp [depositionSignaturesComplyByCanon1569p2, witnessSignatureCompliesByCanon1473, unable1569]
example : ¬ depositionSignaturesComplyByCanon1569p2 { unable1569 with judgeSigned := false } := by simp [depositionSignaturesComplyByCanon1569p2, witnessSignatureCompliesByCanon1473, unable1569]
example : ¬ depositionSignaturesComplyByCanon1569p2 { signed1569 with notarySigned := false } := by simp [depositionSignaturesComplyByCanon1569p2, witnessSignatureCompliesByCanon1473, signed1569]
example : depositionSignaturesComplyByCanon1569p2 ⟨false,.missingWithoutReason,false,false,false,false,false,false⟩ := by simp [depositionSignaturesComplyByCanon1569p2]

-- CIC:1570: recall after earlier examination, initiation alternatives, no two dangers.
def recall1570 : WitnessRecallReviewByCanon1570 := ⟨true,true,.partyRequest,true,true,true⟩
example : witnessRecallAvailableByCanon1570 recall1570 := by simp [witnessRecallAvailableByCanon1570, recall1570]
example : witnessRecallAvailableByCanon1570 { recall1570 with origin := .exOfficio } := by simp [witnessRecallAvailableByCanon1570, recall1570]
example : ¬ witnessRecallAvailableByCanon1570 { recall1570 with origin := .other } := by simp [witnessRecallAvailableByCanon1570, recall1570]
example : ¬ witnessRecallAvailableByCanon1570 { recall1570 with noCorruptionDanger := false } := by simp [witnessRecallAvailableByCanon1570, recall1570]
example : ¬ witnessRecallAvailableByCanon1570 { recall1570 with noCollusionDanger := false } := by simp [witnessRecallAvailableByCanon1570, recall1570]
example : ¬ witnessRecallAvailableByCanon1570 { recall1570 with beforeActsOrTestimonyPublished := false } := by simp [witnessRecallAvailableByCanon1570, recall1570]
example : ¬ witnessRecallAvailableByCanon1570 { recall1570 with witnessPreviouslyExamined := false } := by simp [witnessRecallAvailableByCanon1570, recall1570]

-- CIC:1571: assessed testimony-linked expenses and lost profit are separate obligations.
def assessed1571 : WitnessReimbursementReviewByCanon1571 := ⟨true,true,true,true,7,4,7,4⟩
example : witnessReimbursementCompliesByCanon1571 assessed1571 := by simp [witnessReimbursementCompliesByCanon1571, assessed1571]
example : ¬ witnessReimbursementCompliesByCanon1571 { assessed1571 with actualProfitReimbursed := 3 } := by simp [witnessReimbursementCompliesByCanon1571, assessed1571]
example : ¬ witnessReimbursementCompliesByCanon1571 { assessed1571 with judgeEquitablyAssessedExpense := false } := by simp [witnessReimbursementCompliesByCanon1571, assessed1571]
example : witnessReimbursementCompliesByCanon1571 { assessed1571 with profitLostForGivingTestimony := false, actualProfitReimbursed := 0 } := by simp [witnessReimbursementCompliesByCanon1571, assessed1571]

-- CIC:1572 main and items 1-4: conditional letter request, factor-specific review.
def review1572 : WitnessCredibilityReviewByCanon1572 := ⟨true,false,false,false,true,true,true,true⟩
example : credibilityReviewCompliesByCanon1572 review1572 := by
  simp [credibilityReviewCompliesByCanon1572, credibilityLettersComplyByCanon1572,
    credibilityConditionCompliesByCanon1572i1, credibilityKnowledgeCompliesByCanon1572i2,
    credibilityConsistencyCompliesByCanon1572i3, credibilityCorroborationCompliesByCanon1572i4, review1572]
example : ¬ credibilityLettersComplyByCanon1572 { review1572 with testimonialLettersNeeded := true } := by
  simp [credibilityLettersComplyByCanon1572, review1572]
example : ¬ credibilityLettersComplyByCanon1572 { review1572 with testimonialLettersNeeded := true, testimonialLettersRequested := true } := by
  simp [credibilityLettersComplyByCanon1572, review1572]
example : credibilityLettersComplyByCanon1572 { review1572 with testimonialLettersNeeded := true, testimonialLettersRequested := true, testimonialLettersRequestedBeforeConsideration := true } := by
  simp [credibilityLettersComplyByCanon1572, review1572]
example : credibilityLettersComplyByCanon1572 { review1572 with judgeEvaluatesTestimony := false, testimonialLettersNeeded := true } := by
  simp [credibilityLettersComplyByCanon1572, review1572]
example : credibilityConditionCompliesByCanon1572i1 review1572 := by simp [credibilityConditionCompliesByCanon1572i1, review1572]
example : ¬ credibilityConditionCompliesByCanon1572i1 { review1572 with conditionAndHonestyConsidered := false } := by simp [credibilityConditionCompliesByCanon1572i1, review1572]
example : credibilityConditionCompliesByCanon1572i1 { review1572 with personalKnowledgeOpinionRumorHearsayConsidered := false } := by simp [credibilityConditionCompliesByCanon1572i1, review1572]
example : credibilityKnowledgeCompliesByCanon1572i2 review1572 := by simp [credibilityKnowledgeCompliesByCanon1572i2, review1572]
example : ¬ credibilityKnowledgeCompliesByCanon1572i2 { review1572 with personalKnowledgeOpinionRumorHearsayConsidered := false } := by simp [credibilityKnowledgeCompliesByCanon1572i2, review1572]
example : credibilityKnowledgeCompliesByCanon1572i2 { review1572 with conditionAndHonestyConsidered := false } := by simp [credibilityKnowledgeCompliesByCanon1572i2, review1572]
example : credibilityConsistencyCompliesByCanon1572i3 review1572 := by simp [credibilityConsistencyCompliesByCanon1572i3, review1572]
example : ¬ credibilityConsistencyCompliesByCanon1572i3 { review1572 with consistencyAndVariabilityConsidered := false } := by simp [credibilityConsistencyCompliesByCanon1572i3, review1572]
example : credibilityConsistencyCompliesByCanon1572i3 { review1572 with coWitnessesAndOtherProofConsidered := false } := by simp [credibilityConsistencyCompliesByCanon1572i3, review1572]
example : credibilityCorroborationCompliesByCanon1572i4 { review1572 with consistencyAndVariabilityConsidered := false } := by simp [credibilityCorroborationCompliesByCanon1572i4, review1572]
example : ¬ credibilityCorroborationCompliesByCanon1572i4 { review1572 with coWitnessesAndOtherProofConsidered := false } := by simp [credibilityCorroborationCompliesByCanon1572i4, review1572]
example : credibilityCorroborationCompliesByCanon1572i4 { review1572 with judgeEvaluatesTestimony := false, coWitnessesAndOtherProofConsidered := false } := by simp [credibilityCorroborationCompliesByCanon1572i4]

-- CIC:1573: independent circumstances exception, no ordinary single-witness full-proof gate.
example : singleWitnessFullProofAvailableByCanon1573 true true false = true := rfl
example : singleWitnessFullProofAvailableByCanon1573 false false true = true := rfl
example : singleWitnessFullProofAvailableByCanon1573 true false false = false := rfl
example : singleWitnessFullProofAvailableByCanon1573 false true false = false := rfl


-- CIC:1575: judge specifies either appointment after consultation/proposal or existing report.
example : expertSelectionCompliesByCanon1575 ⟨.newAppointment,true,true,false,false,false⟩ := by
  simp [expertSelectionCompliesByCanon1575]
example : expertSelectionCompliesByCanon1575 ⟨.newAppointment,true,false,true,false,false⟩ := by
  simp [expertSelectionCompliesByCanon1575]
example : expertSelectionCompliesByCanon1575 ⟨.adoptionOfExistingReport,true,false,false,true,true⟩ := by
  simp [expertSelectionCompliesByCanon1575]
example : ¬ expertSelectionCompliesByCanon1575 ⟨.newAppointment,true,false,false,true,true⟩ := by
  simp [expertSelectionCompliesByCanon1575]
example : ¬ expertSelectionCompliesByCanon1575 ⟨.adoptionOfExistingReport,true,true,true,false,true⟩ := by
  simp [expertSelectionCompliesByCanon1575]
example : ¬ expertSelectionCompliesByCanon1575 ⟨.adoptionOfExistingReport,false,true,true,true,true⟩ := by
  simp [expertSelectionCompliesByCanon1575]

-- CIC:1576: grounds, required exclusion, permission to object before any request.
example : expertObjectionAvailableByCanon1576 ⟨false,true,false⟩ = true := rfl
example : expertObjectionAvailableByCanon1576 ⟨true,false,true⟩ = false := rfl
example : expertExclusionRequiredByCanon1576 ⟨true,false,false⟩ = true := rfl
example : ¬ expertExclusionCompliesByCanon1576 ⟨true,false,false⟩ := by simp [expertExclusionCompliesByCanon1576, expertExclusionRequiredByCanon1576]
example : expertExclusionCompliesByCanon1576 ⟨true,false,true⟩ := by simp [expertExclusionCompliesByCanon1576, expertExclusionRequiredByCanon1576]

-- CIC:1577:p1: submission consideration followed by individual task decree.
def mandate1577 : ExpertMandateReviewByCanon1577 := ⟨true,true,true,true,true,true,true,true,true⟩
example : expertTaskDecreeCompliesByCanon1577p1 { mandate1577 with actsOfCauseProvided := false, examinationDeadlineFixed := false } := by
  simp [expertTaskDecreeCompliesByCanon1577p1, mandate1577]
example : ¬ expertTaskDecreeCompliesByCanon1577p1 { mandate1577 with judgeConsideredSubmissionsWhenDefiningTasks := false } := by
  simp [expertTaskDecreeCompliesByCanon1577p1, mandate1577]
example : expertTaskDecreeCompliesByCanon1577p1 { mandate1577 with litigantsMadeSubmissions := false, judgeConsideredSubmissionsWhenDefiningTasks := false } := by
  simp [expertTaskDecreeCompliesByCanon1577p1, mandate1577]
example : ¬ expertTaskDecreeCompliesByCanon1577p1 { mandate1577 with judgeDefinedIndividualTasksByDecree := false } := by
  simp [expertTaskDecreeCompliesByCanon1577p1, mandate1577]

-- CIC:1577:p2: needed acts/documents, independent of appointment task decree and deadlines.
example : expertMaterialsComplyByCanon1577p2 { mandate1577 with judgeDefinedIndividualTasksByDecree := false, reportDeadlineFixed := false } := by
  simp [expertMaterialsComplyByCanon1577p2, mandate1577]
example : ¬ expertMaterialsComplyByCanon1577p2 { mandate1577 with allNeededDocumentsAndAidsProvided := false } := by
  simp [expertMaterialsComplyByCanon1577p2, mandate1577]
example : ¬ expertMaterialsComplyByCanon1577p2 { mandate1577 with actsOfCauseProvided := false } := by
  simp [expertMaterialsComplyByCanon1577p2, mandate1577]
example : expertMaterialsComplyByCanon1577p2 { mandate1577 with expertAppointed := false, actsOfCauseProvided := false } := by
  simp [expertMaterialsComplyByCanon1577p2, mandate1577]

-- CIC:1577:p3: both deadlines after expert heard; independent of other paragraphs.
example : expertDeadlineCompliesByCanon1577p3 { mandate1577 with judgeDefinedIndividualTasksByDecree := false, actsOfCauseProvided := false } := by
  simp [expertDeadlineCompliesByCanon1577p3, mandate1577]
example : ¬ expertDeadlineCompliesByCanon1577p3 { mandate1577 with judgeHeardExpertBeforeSettingTime := false } := by
  simp [expertDeadlineCompliesByCanon1577p3, mandate1577]
example : ¬ expertDeadlineCompliesByCanon1577p3 { mandate1577 with reportDeadlineFixed := false } := by
  simp [expertDeadlineCompliesByCanon1577p3, mandate1577]
example : ¬ expertDeadlineCompliesByCanon1577p3 { mandate1577 with examinationDeadlineFixed := false } := by
  simp [expertDeadlineCompliesByCanon1577p3, mandate1577]

-- CIC:1578:p1: default separate reports or properly ordered and signed joint report.
example : expertReportFormCompliesByCanon1578p1 ⟨.separateReports,true,false,false,false,false,false⟩ := by simp [expertReportFormCompliesByCanon1578p1]
example : expertReportFormCompliesByCanon1578p1 ⟨.jointReport,false,true,true,true,true,true⟩ := by simp [expertReportFormCompliesByCanon1578p1]
example : ¬ expertReportFormCompliesByCanon1578p1 ⟨.jointReport,false,false,true,true,true,true⟩ := by simp [expertReportFormCompliesByCanon1578p1]
example : ¬ expertReportFormCompliesByCanon1578p1 ⟨.jointReport,false,true,true,false,true,true⟩ := by simp [expertReportFormCompliesByCanon1578p1]
example : ¬ expertReportFormCompliesByCanon1578p1 ⟨.jointReport,false,true,true,true,true,false⟩ := by simp [expertReportFormCompliesByCanon1578p1]
example : expertReportFormCompliesByCanon1578p1 ⟨.jointReport,false,true,true,true,false,false⟩ := by simp [expertReportFormCompliesByCanon1578p1]

-- CIC:1578:p2: identity basis, method, principal arguments; independent report form.
example : expertReportContentsComplyByCanon1578p2 ⟨true,true,true⟩ := by simp [expertReportContentsComplyByCanon1578p2]
example : ¬ expertReportContentsComplyByCanon1578p2 ⟨false,true,true⟩ := by simp [expertReportContentsComplyByCanon1578p2]
example : ¬ expertReportContentsComplyByCanon1578p2 ⟨true,false,true⟩ := by simp [expertReportContentsComplyByCanon1578p2]
example : ¬ expertReportContentsComplyByCanon1578p2 ⟨true,true,false⟩ := by simp [expertReportContentsComplyByCanon1578p2]

-- CIC:1578:p3: ability to summon independently of actual recall.
example : expertClarificationSummonsAvailableByCanon1578p3 ⟨true,false⟩ = true := rfl
example : expertClarificationSummonsAvailableByCanon1578p3 ⟨true,true⟩ = true := rfl
example : expertClarificationSummonsAvailableByCanon1578p3 ⟨false,true⟩ = false := rfl

-- CIC:1579:p1: all circumstances along with conclusions; p2 decision reasons independent.
example : expertConclusionsComplyByCanon1579p1 ⟨true,true,true,false,false⟩ := by simp [expertConclusionsComplyByCanon1579p1]
example : ¬ expertConclusionsComplyByCanon1579p1 ⟨true,true,false,true,true⟩ := by simp [expertConclusionsComplyByCanon1579p1]
example : ¬ expertConclusionsComplyByCanon1579p1 ⟨true,false,true,true,true⟩ := by simp [expertConclusionsComplyByCanon1579p1]
example : expertConclusionsComplyByCanon1579p1 ⟨false,false,false,false,false⟩ := by simp [expertConclusionsComplyByCanon1579p1]

-- CIC:1579:p2: arguments motivating acceptance or rejection when reasons given.
example : expertDecisionReasonsComplyByCanon1579p2 ⟨true,false,false,true,true⟩ := by simp [expertDecisionReasonsComplyByCanon1579p2]
example : ¬ expertDecisionReasonsComplyByCanon1579p2 ⟨true,true,true,true,false⟩ := by simp [expertDecisionReasonsComplyByCanon1579p2]
example : expertDecisionReasonsComplyByCanon1579p2 ⟨true,true,true,false,false⟩ := by simp [expertDecisionReasonsComplyByCanon1579p2]

-- CIC:1580: each payable class, actual payment, particular law and equitable determination.
def comp1580 : ExpertCompensationReviewByCanon1580 := ⟨true,true,true,true,true,true,true,3,9,3,9⟩
example : expertCompensationCompliesByCanon1580 comp1580 := by simp [expertCompensationCompliesByCanon1580, expertCompensationRequiredByCanon1580, comp1580]
example : ¬ expertCompensationCompliesByCanon1580 { comp1580 with paidFees := 8 } := by simp [expertCompensationCompliesByCanon1580, expertCompensationRequiredByCanon1580, comp1580]
example : ¬ expertCompensationCompliesByCanon1580 { comp1580 with paidExpenses := 2 } := by simp [expertCompensationCompliesByCanon1580, expertCompensationRequiredByCanon1580, comp1580]
example : ¬ expertCompensationCompliesByCanon1580 { comp1580 with particularLawRespected := false } := by simp [expertCompensationCompliesByCanon1580, expertCompensationRequiredByCanon1580, comp1580]
example : ¬ expertCompensationCompliesByCanon1580 { comp1580 with judgeEquitablyDeterminedFees := false } := by simp [expertCompensationCompliesByCanon1580, expertCompensationRequiredByCanon1580, comp1580]
example : expertCompensationCompliesByCanon1580 { comp1580 with reviewedFeesDueUnderParticularLaw := false, judgeEquitablyDeterminedFees := false, paidFees := 0 } := by simp [expertCompensationCompliesByCanon1580, expertCompensationRequiredByCanon1580, comp1580]
example : expertCompensationCompliesByCanon1580 { comp1580 with reviewedExpensesDueUnderParticularLaw := false, judgeEquitablyDeterminedExpenses := false, paidExpenses := 0 } := by simp [expertCompensationCompliesByCanon1580, expertCompensationRequiredByCanon1580, comp1580]
example : expertCompensationRequiredByCanon1580 { comp1580 with reviewedExpensesDueUnderParticularLaw := false, reviewedFeesDueUnderParticularLaw := false } = false := rfl
example : expertCompensationRequiredByCanon1580 { comp1580 with expertServicesRendered := false, reviewedFeesDueUnderParticularLaw := false } = true := rfl
example : ¬ expertCompensationCompliesByCanon1580 { comp1580 with expertServicesRendered := false, reviewedFeesDueUnderParticularLaw := false, paidExpenses := 0 } := by simp [expertCompensationCompliesByCanon1580, expertCompensationRequiredByCanon1580, comp1580]
example : expertCompensationCompliesByCanon1580 { comp1580 with expertServicesRendered := false, reviewedFeesDueUnderParticularLaw := false, paidFees := 0 } := by simp [expertCompensationCompliesByCanon1580, expertCompensationRequiredByCanon1580, comp1580]
example : expertCompensationCompliesByCanon1580 ⟨false,false,false,false,false,false,false,0,0,0,0⟩ := by simp [expertCompensationCompliesByCanon1580, expertCompensationRequiredByCanon1580]

-- CIC:1581:p1: designation right, approval prerequisite and actual approval are separate.
example : privateExpertDesignationAvailableByCanon1581p1 ⟨true,false,false⟩ = true := rfl
example : privateExpertApprovalRequiredByCanon1581p1 ⟨true,true,false⟩ = true := rfl
example : approvedPrivateExpertByCanon1581p1 ⟨true,true,false⟩ = false := rfl
example : approvedPrivateExpertByCanon1581p1 ⟨true,true,true⟩ = true := rfl
example : privateExpertDesignationAvailableByCanon1581p1 ⟨false,true,true⟩ = false := rfl

-- CIC:1581:p2: inspection necessity, independent attendance and always-own-report rights.
example : privateExpertInspectionAvailableByCanon1581p2 ⟨true,true,true,false⟩ = true := rfl
example : privateExpertInspectionAvailableByCanon1581p2 ⟨true,true,false,true⟩ = false := rfl
example : privateExpertAttendanceAvailableByCanon1581p2 ⟨true,false,false,true⟩ = true := rfl
example : privateExpertAttendanceAvailableByCanon1581p2 ⟨true,true,true,false⟩ = false := rfl
example : privateExpertOwnReportAvailableByCanon1581p2 ⟨true,false,false,false⟩ = true := rfl
example : privateExpertOwnReportAvailableByCanon1581p2 ⟨false,true,true,true⟩ = false := rfl

-- CIC:1582: opportune visit/inspection, decree after hearing with described scope.
example : judicialInspectionOrderRequiredByCanon1582 ⟨.visitPlace,true,false,false,false⟩ = true := rfl
example : judicialInspectionOrderCompliesByCanon1582 ⟨.inspectThing,true,true,true,true⟩ := by simp [judicialInspectionOrderCompliesByCanon1582, judicialInspectionOrderRequiredByCanon1582]
example : ¬ judicialInspectionOrderCompliesByCanon1582 ⟨.visitPlace,true,false,true,true⟩ := by simp [judicialInspectionOrderCompliesByCanon1582, judicialInspectionOrderRequiredByCanon1582]
example : ¬ judicialInspectionOrderCompliesByCanon1582 ⟨.inspectThing,true,true,true,false⟩ := by simp [judicialInspectionOrderCompliesByCanon1582, judicialInspectionOrderRequiredByCanon1582]
example : judicialInspectionOrderCompliesByCanon1582 ⟨.visitPlace,false,false,false,false⟩ := by simp [judicialInspectionOrderCompliesByCanon1582, judicialInspectionOrderRequiredByCanon1582]

-- CIC:1583: completion triggers drafting requirement but not fabricated actual report.
example : judicialInspectionRecordRequiredByCanon1583 ⟨true,false⟩ = true := rfl
example : ¬ judicialInspectionRecordCompliesByCanon1583 ⟨true,false⟩ := by simp [judicialInspectionRecordCompliesByCanon1583, judicialInspectionRecordRequiredByCanon1583]
example : judicialInspectionRecordCompliesByCanon1583 ⟨true,true⟩ := by simp [judicialInspectionRecordCompliesByCanon1583, judicialInspectionRecordRequiredByCanon1583]
example : judicialInspectionRecordCompliesByCanon1583 ⟨false,false⟩ := by simp [judicialInspectionRecordCompliesByCanon1583, judicialInspectionRecordRequiredByCanon1583]

-- CIC:1585: favorable legal presumption moves burden to actual opposing party.
def presumption1585 : LegalPresumptionReviewByCanon1585 := ⟨"petitioner","respondent",true,true,true⟩
example : freedFromProofBurdenByCanon1585 presumption1585 = some "petitioner" := by decide
example : receivingProofBurdenByCanon1585 presumption1585 = some "respondent" := by decide
example : receivingProofBurdenByCanon1585 { presumption1585 with presumptionEstablishedByLaw := false } = none := by decide
example : receivingProofBurdenByCanon1585 { presumption1585 with inFavourOfNamedParty := false } = none := by decide
example : receivingProofBurdenByCanon1585 { presumption1585 with opposingParty := "petitioner" } = none := by decide
example : receivingProofBurdenByCanon1585 { presumption1585 with partiesActuallyOpposedInCase := false } = none := by decide

-- CIC:1586: every element including direct relation to the disputed fact.
example : humanPresumptionAvailableByCanon1586 true true true = true := rfl
example : humanPresumptionAvailableByCanon1586 false true true = false := rfl
example : humanPresumptionAvailableByCanon1586 true false true = false := rfl
example : humanPresumptionAvailableByCanon1586 true true false = false := rfl


-- CIC:1587: later related question and no invented mandatory libellus omission.
example : incidentalCauseClassifiedByCanon1587 ⟨true,true,true,false⟩ = true := rfl
example : incidentalCauseClassifiedByCanon1587 ⟨true,true,true,true⟩ = true := rfl
example : incidentalCauseClassifiedByCanon1587 ⟨true,false,true,false⟩ = false := rfl
example : incidentalCauseClassifiedByCanon1587 ⟨true,true,false,false⟩ = false := rfl
example : incidentalCauseClassifiedByCanon1587 ⟨false,true,true,false⟩ = false := rfl

-- CIC:1588: the two proposal modes in the competent forum with stated nexus.
example : incidentalPetitionCompliesByCanon1588 ⟨.written,true,true⟩ := by simp [incidentalPetitionCompliesByCanon1588]
example : incidentalPetitionCompliesByCanon1588 ⟨.oral,true,true⟩ := by simp [incidentalPetitionCompliesByCanon1588]
example : ¬ incidentalPetitionCompliesByCanon1588 ⟨.neither,true,true⟩ := by simp [incidentalPetitionCompliesByCanon1588]
example : ¬ incidentalPetitionCompliesByCanon1588 ⟨.oral,false,true⟩ := by simp [incidentalPetitionCompliesByCanon1588]
example : ¬ incidentalPetitionCompliesByCanon1588 ⟨.written,true,false⟩ := by simp [incidentalPetitionCompliesByCanon1588]

-- CIC:1589:p1: prompt ruling after petition/hearing; rejection or correct admission route.
def preliminary1589 : IncidentalPreliminaryReviewByCanon1589p1 := ⟨true,true,true,true,true,true,true,some .admitByInterlocutorySentence⟩
example : incidentalPreliminaryDecisionCompliesByCanon1589p1 preliminary1589 := by simp [incidentalPreliminaryDecisionCompliesByCanon1589p1, incidentalHearingRequiredByCanon1589p1, incidentalPromptDecisionRequiredByCanon1589p1, incidentalDispositionRequiredByCanon1589p1, incidentalDispositionFromReviewedFindingsByCanon1589p1, preliminary1589]
example : ¬ incidentalPreliminaryDecisionCompliesByCanon1589p1 { preliminary1589 with disposition := some .admitByDecree } := by simp [incidentalPreliminaryDecisionCompliesByCanon1589p1, incidentalHearingRequiredByCanon1589p1, incidentalPromptDecisionRequiredByCanon1589p1, incidentalDispositionRequiredByCanon1589p1, incidentalDispositionFromReviewedFindingsByCanon1589p1, preliminary1589]
example : incidentalPreliminaryDecisionCompliesByCanon1589p1 { preliminary1589 with judgeFoundGravityRequiresInterlocutorySentence := false, disposition := some .admitByDecree } := by simp [incidentalPreliminaryDecisionCompliesByCanon1589p1, incidentalHearingRequiredByCanon1589p1, incidentalPromptDecisionRequiredByCanon1589p1, incidentalDispositionRequiredByCanon1589p1, incidentalDispositionFromReviewedFindingsByCanon1589p1, preliminary1589]
example : incidentalPreliminaryDecisionCompliesByCanon1589p1 { preliminary1589 with judgeFoundPrincipalCauseConnection := false, disposition := some .rejectAtThreshold } := by simp [incidentalPreliminaryDecisionCompliesByCanon1589p1, incidentalHearingRequiredByCanon1589p1, incidentalPromptDecisionRequiredByCanon1589p1, incidentalDispositionRequiredByCanon1589p1, incidentalDispositionFromReviewedFindingsByCanon1589p1, preliminary1589]
example : ¬ incidentalPreliminaryDecisionCompliesByCanon1589p1 { preliminary1589 with judgeDecidedAsPromptlyAsPossible := false } := by simp [incidentalPreliminaryDecisionCompliesByCanon1589p1, incidentalHearingRequiredByCanon1589p1, incidentalPromptDecisionRequiredByCanon1589p1, preliminary1589]
example : incidentalPromptDecisionRequiredByCanon1589p1 { preliminary1589 with partiesHeard := false } = false := rfl
example : incidentalDispositionRequiredByCanon1589p1 { preliminary1589 with partiesHeard := false } = none := rfl
example : incidentalDispositionRequiredByCanon1589p1 { preliminary1589 with petitionReceived := false } = none := rfl
example : ¬ incidentalPreliminaryDecisionCompliesByCanon1589p1 { preliminary1589 with partiesHeard := false } := by simp [incidentalPreliminaryDecisionCompliesByCanon1589p1, incidentalHearingRequiredByCanon1589p1, incidentalPromptDecisionRequiredByCanon1589p1, preliminary1589]
example : ¬ incidentalPreliminaryDecisionCompliesByCanon1589p1 { preliminary1589 with partiesHeard := false, partiesHeardBeforeDisposition := false, disposition := none, judgeDecidedAsPromptlyAsPossible := false } := by simp [incidentalPreliminaryDecisionCompliesByCanon1589p1, incidentalHearingRequiredByCanon1589p1, incidentalPromptDecisionRequiredByCanon1589p1, preliminary1589]

example : incidentalHearingRequiredByCanon1589p1 { preliminary1589 with partiesHeard := false } = true := rfl
example : ¬ incidentalPreliminaryDecisionCompliesByCanon1589p1 { preliminary1589 with partiesHeardBeforeDisposition := false } := by simp [incidentalPreliminaryDecisionCompliesByCanon1589p1, incidentalHearingRequiredByCanon1589p1, incidentalPromptDecisionRequiredByCanon1589p1, preliminary1589]
example : ¬ incidentalPreliminaryDecisionCompliesByCanon1589p1 { preliminary1589 with petitionReceived := false } := by simp [incidentalPreliminaryDecisionCompliesByCanon1589p1, incidentalHearingRequiredByCanon1589p1, incidentalPromptDecisionRequiredByCanon1589p1, preliminary1589]
example : incidentalPreliminaryDecisionCompliesByCanon1589p1 { preliminary1589 with petitionReceived := false, partiesHeard := false, partiesHeardBeforeDisposition := false, disposition := none, judgeDecidedAsPromptlyAsPossible := false } := by simp [incidentalPreliminaryDecisionCompliesByCanon1589p1, incidentalHearingRequiredByCanon1589p1, incidentalPromptDecisionRequiredByCanon1589p1, preliminary1589]

-- CIC:1589:p2: decree directs consideration with principal cause where deferred.
example : deferredIncidentalDecreeRequiredByCanon1589p2 ⟨true,false⟩ = true := rfl
example : deferredIncidentalDecreeCompliesByCanon1589p2 ⟨true,true⟩ := by simp [deferredIncidentalDecreeCompliesByCanon1589p2, deferredIncidentalDecreeRequiredByCanon1589p2]
example : ¬ deferredIncidentalDecreeCompliesByCanon1589p2 ⟨true,false⟩ := by simp [deferredIncidentalDecreeCompliesByCanon1589p2, deferredIncidentalDecreeRequiredByCanon1589p2]
example : deferredIncidentalDecreeCompliesByCanon1589p2 ⟨false,false⟩ := by simp [deferredIncidentalDecreeCompliesByCanon1589p2, deferredIncidentalDecreeRequiredByCanon1589p2]

-- CIC:1590:p1: sentence route imposes ordinary process unless gravity-based contrary choice.
example : oralIncidentalProcessRequiredByCanon1590p1 ⟨true,false,false⟩ = true := rfl
example : ¬ oralIncidentalProcessCompliesByCanon1590p1 ⟨true,false,false⟩ := by simp [oralIncidentalProcessCompliesByCanon1590p1, oralIncidentalProcessRequiredByCanon1590p1]
example : oralIncidentalProcessCompliesByCanon1590p1 ⟨true,false,true⟩ := by simp [oralIncidentalProcessCompliesByCanon1590p1, oralIncidentalProcessRequiredByCanon1590p1]
example : oralIncidentalProcessCompliesByCanon1590p1 ⟨true,true,false⟩ := by simp [oralIncidentalProcessCompliesByCanon1590p1, oralIncidentalProcessRequiredByCanon1590p1]
example : oralIncidentalProcessRequiredByCanon1590p1 ⟨false,false,false⟩ = false := rfl

-- CIC:1590:p2: tribunal actor can delegate decree route to auditor or president.
example : incidentalDecreeDelegationAvailableByCanon1590p2 ⟨true,.tribunal,.auditorByDelegation⟩ := by simp [incidentalDecreeDelegationAvailableByCanon1590p2]
example : incidentalDecreeDelegationAvailableByCanon1590p2 ⟨true,.tribunal,.presidentByDelegation⟩ := by simp [incidentalDecreeDelegationAvailableByCanon1590p2]
example : ¬ incidentalDecreeDelegationAvailableByCanon1590p2 ⟨true,.tribunal,.tribunalByDecree⟩ := by simp [incidentalDecreeDelegationAvailableByCanon1590p2]
example : ¬ incidentalDecreeDelegationAvailableByCanon1590p2 ⟨false,.tribunal,.auditorByDelegation⟩ := by simp [incidentalDecreeDelegationAvailableByCanon1590p2]
example : ¬ incidentalDecreeDelegationAvailableByCanon1590p2 ⟨true,.other,.auditorByDelegation⟩ := by simp [incidentalDecreeDelegationAvailableByCanon1590p2]
example : ¬ incidentalDecreeDelegationAvailableByCanon1590p2 ⟨true,.other,.presidentByDelegation⟩ := by simp [incidentalDecreeDelegationAvailableByCanon1590p2]

-- CIC:1591: qualified actors/origins and both decree/sentence/revoke/reform branches.
def change1591 : InterlocutoryChangeReviewByCanon1591 := ⟨true,.decree,.revoke,.judge,.partyRequest,true,true⟩
example : interlocutoryChangeAvailableByCanon1591 change1591 := by simp [interlocutoryChangeAvailableByCanon1591, change1591]
example : interlocutoryChangeAvailableByCanon1591 { change1591 with decision := .interlocutorySentence, action := .reform, actor := .tribunal, origin := .exOfficio } := by simp [interlocutoryChangeAvailableByCanon1591, change1591]
example : ¬ interlocutoryChangeAvailableByCanon1591 { change1591 with principalCauseNotFinished := false } := by simp [interlocutoryChangeAvailableByCanon1591, change1591]
example : ¬ interlocutoryChangeAvailableByCanon1591 { change1591 with partiesPreviouslyHeard := false } := by simp [interlocutoryChangeAvailableByCanon1591, change1591]
example : ¬ interlocutoryChangeAvailableByCanon1591 { change1591 with decision := .otherDecision } := by simp [interlocutoryChangeAvailableByCanon1591, change1591]
example : ¬ interlocutoryChangeAvailableByCanon1591 { change1591 with origin := .other } := by simp [interlocutoryChangeAvailableByCanon1591, change1591]
example : ¬ interlocutoryChangeAvailableByCanon1591 { change1591 with actor := .other } := by simp [interlocutoryChangeAvailableByCanon1591, change1591]

-- CIC:1592:p1: two source grounds, proper procedural prerequisites and mandatory two-part disposition.
def absent1592 : RespondentAbsenceReviewByCanon1592p1 := ⟨true,true,true,false,true,true,true⟩
example : absenceDeclarationRequiredByCanon1592p1 absent1592 := by simp [absenceDeclarationRequiredByCanon1592p1, absent1592]
example : absenceDeclarationRequiredByCanon1592p1 { absent1592 with respondentDidNotAppear := false, noSuitableAbsenceExcuse := false, reviewedNonresponseUnderCanon1507p1 := true } := by simp [absenceDeclarationRequiredByCanon1592p1, absent1592]
example : ¬ absenceDeclarationRequiredByCanon1592p1 { absent1592 with noSuitableAbsenceExcuse := false } := by simp [absenceDeclarationRequiredByCanon1592p1, absent1592]
example : ¬ absenceDeclarationRequiredByCanon1592p1 { absent1592 with respondentCited := false } := by simp [absenceDeclarationRequiredByCanon1592p1, absent1592]
example : ¬ absenceDeclarationRequiredByCanon1592p1 { absent1592 with applicableProceduralPrerequisitesSatisfied := false } := by simp [absenceDeclarationRequiredByCanon1592p1, absent1592]
example : absenceDeclarationCompliesByCanon1592p1 absent1592 := by simp [absenceDeclarationCompliesByCanon1592p1, absenceDeclarationRequiredByCanon1592p1, absent1592]
example : ¬ absenceDeclarationCompliesByCanon1592p1 { absent1592 with judgeDeclaredRespondentAbsent := false } := by simp [absenceDeclarationCompliesByCanon1592p1, absenceDeclarationRequiredByCanon1592p1, absent1592]
example : ¬ absenceDeclarationCompliesByCanon1592p1 { absent1592 with judgeOrderedProceedThroughDefinitiveSentenceAndExecution := false } := by simp [absenceDeclarationCompliesByCanon1592p1, absenceDeclarationRequiredByCanon1592p1, absent1592]

-- CIC:1592:p2: evidence of timely receipt must precede proposed decree, recite when needed.
def service1592 : AbsenceDecreeCitationReviewByCanon1592p2 := ⟨true,true,true,false,false,10,11⟩
example : absenceDecreeCitationPrerequisiteByCanon1592p2 service1592 := by simp [absenceDecreeCitationPrerequisiteByCanon1592p2, service1592]
example : ¬ absenceDecreeCitationPrerequisiteByCanon1592p2 { service1592 with judgeHasProofOfThatTimelyLegitimateReceipt := false } := by simp [absenceDecreeCitationPrerequisiteByCanon1592p2, service1592]
example : ¬ absenceDecreeCitationPrerequisiteByCanon1592p2 { service1592 with proofEstablishedAt := 11 } := by simp [absenceDecreeCitationPrerequisiteByCanon1592p2, service1592]
example : ¬ absenceDecreeCitationPrerequisiteByCanon1592p2 { service1592 with proofEstablishedAt := 12 } := by simp [absenceDecreeCitationPrerequisiteByCanon1592p2, service1592]
example : ¬ absenceDecreeCitationPrerequisiteByCanon1592p2 { service1592 with newCitationNeededToEstablishReceipt := true } := by simp [absenceDecreeCitationPrerequisiteByCanon1592p2, service1592]
example : absenceDecreeCitationPrerequisiteByCanon1592p2 { service1592 with newCitationNeededToEstablishReceipt := true, newCitationActuallyIssuedWhenNeeded := true } := by simp [absenceDecreeCitationPrerequisiteByCanon1592p2, service1592]

-- CIC:1592 linked p1/p2: same proposed decree, grounds and timely prior receipt proof.
example : absenceDeclarationSourceConditionsByCanon1592 ⟨absent1592,service1592,true⟩ := by
  simp [absenceDeclarationSourceConditionsByCanon1592, absenceDeclarationRequiredByCanon1592p1, absenceDecreeCitationPrerequisiteByCanon1592p2, absent1592, service1592]
example : ¬ absenceDeclarationSourceConditionsByCanon1592 ⟨absent1592,service1592,false⟩ := by
  simp [absenceDeclarationSourceConditionsByCanon1592]
example : ¬ absenceDeclarationSourceConditionsByCanon1592 ⟨absent1592,{ service1592 with judgeHasProofOfThatTimelyLegitimateReceipt := false },true⟩ := by
  simp [absenceDeclarationSourceConditionsByCanon1592, absenceDeclarationRequiredByCanon1592p1, absenceDecreeCitationPrerequisiteByCanon1592p2, absent1592, service1592]
example : ¬ absenceDeclarationSourceConditionsByCanon1592 ⟨absent1592,{ service1592 with proofEstablishedAt := 11 },true⟩ := by
  simp [absenceDeclarationSourceConditionsByCanon1592, absenceDeclarationRequiredByCanon1592p1, absenceDecreeCitationPrerequisiteByCanon1592p2, absent1592, service1592]

-- CIC:1593:p1: late response before definition and positive reviewed proof classification.
def late1593 : LateRespondentReviewByCanon1593p1 := ⟨true,false,true,.reviewedAdmissible,false,true⟩
example : lateRespondentConclusionsAvailableByCanon1593p1 late1593 = true := rfl
example : lateRespondentProofAvailableByCanon1593p1 { late1593 with respondentSubsequentlyAppeared := false, respondentSubsequentlyResponded := true } = true := rfl
example : lateRespondentProofAvailableByCanon1593p1 { late1593 with proofReviewUnderCanon1600 := .reviewedOutsideScope } = true := rfl
example : lateRespondentProofAvailableByCanon1593p1 { late1593 with proofReviewUnderCanon1600 := .reviewedInadmissible } = false := rfl
example : lateRespondentProofAvailableByCanon1593p1 { late1593 with proofReviewUnderCanon1600 := .notReviewed } = false := rfl
example : lateRespondentConclusionsAvailableByCanon1593p1 { late1593 with proofReviewUnderCanon1600 := .reviewedInadmissible } = true := rfl
example : lateRespondentProofAvailableByCanon1593p1 { late1593 with beforeCauseDefinition := false } = false := rfl
example : lateRespondentProofAdmissionCompliesByCanon1593p1 { late1593 with proofActuallyAdmittedThroughLateRespondentRoute := true } := by simp [lateRespondentProofAdmissionCompliesByCanon1593p1, lateRespondentProofAvailableByCanon1593p1, lateProofGateSatisfiedByCanon1600, lateResponseScopeByCanon1593p1, late1593]
example : ¬ lateRespondentProofAdmissionCompliesByCanon1593p1 { late1593 with proofReviewUnderCanon1600 := .reviewedInadmissible, proofActuallyAdmittedThroughLateRespondentRoute := true } := by simp [lateRespondentProofAdmissionCompliesByCanon1593p1, lateRespondentProofAvailableByCanon1593p1, lateProofGateSatisfiedByCanon1600, lateResponseScopeByCanon1593p1, late1593]
example : ¬ lateRespondentProofAdmissionCompliesByCanon1593p1 { late1593 with proofReviewUnderCanon1600 := .notReviewed, proofActuallyAdmittedThroughLateRespondentRoute := true } := by simp [lateRespondentProofAdmissionCompliesByCanon1593p1, lateRespondentProofAvailableByCanon1593p1, lateProofGateSatisfiedByCanon1600, lateResponseScopeByCanon1593p1, late1593]
example : lateRespondentProofAdmissionCompliesByCanon1593p1 { late1593 with proofReviewUnderCanon1600 := .reviewedInadmissible } := by simp [lateRespondentProofAdmissionCompliesByCanon1593p1, late1593]
example : lateRespondentDelayGuardCompliesByCanon1593p1 late1593 := by simp [lateRespondentDelayGuardCompliesByCanon1593p1, lateResponseScopeByCanon1593p1, late1593]
example : ¬ lateRespondentDelayGuardCompliesByCanon1593p1 { late1593 with judgeActedToPreventIntentionalProlongedUnnecessaryDelay := false } := by simp [lateRespondentDelayGuardCompliesByCanon1593p1, lateResponseScopeByCanon1593p1, late1593]

end ComprehensiveSemantic.Worker3.W6Batch001
