import Std

namespace CanonLaw.BookVII.Canon1684

/- Canon 1684: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Additional petition contents for briefer procedure. -/
def brieferPetitionContentsGate (ordinaryContents : Bool) (clearCompleteConciseFacts : Bool) (promptlyCollectableProofs : Bool) (attachedSupportingDocuments : Bool) : Bool :=
  (ordinaryContents && clearCompleteConciseFacts && promptlyCollectableProofs && attachedSupportingDocuments)

/- Sufficient local test: fixing attachedSupportingDocuments = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem brieferPetitionContentsGate_blocked (ordinaryContents : Bool) (clearCompleteConciseFacts : Bool) (promptlyCollectableProofs : Bool) :
    brieferPetitionContentsGate ordinaryContents clearCompleteConciseFacts promptlyCollectableProofs false = false := by
  cases ordinaryContents <;> cases clearCompleteConciseFacts <;> cases promptlyCollectableProofs <;> decide

/-- [maini1] Petition facts must be brief complete and clear. -/
def brieferPetitionFactsRequirementMet (briefFacts : Bool) (completeFacts : Bool) (clearFacts : Bool) : Bool :=
  (briefFacts && completeFacts && clearFacts)

/- Sufficient local test: fixing clearFacts = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem brieferPetitionFactsRequirementMet_blocked (briefFacts : Bool) (completeFacts : Bool) :
    brieferPetitionFactsRequirementMet briefFacts completeFacts false = false := by
  cases briefFacts <;> cases completeFacts <;> decide

/-- [maini2] Indication of proofs immediately collectable by the judge. -/
def brieferPetitionProofIndicationRequirementMet (proofsIndicated : Bool) (immediatelyCollectable : Bool) : Bool :=
  (proofsIndicated && immediatelyCollectable)

/- Sufficient local test: fixing immediatelyCollectable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem brieferPetitionProofIndicationRequirementMet_blocked (proofsIndicated : Bool) :
    brieferPetitionProofIndicationRequirementMet proofsIndicated false = false := by
  cases proofsIndicated <;> decide

/-- [maini3] Supporting documents attached to petition. -/
def brieferPetitionDocumentAttachmentRequirementMet (supportingDocumentsAttached : Bool) : Bool :=
  supportingDocumentsAttached

/-- Original 1983 §1: new marriage follows appellate confirmation and notice, absent a prohibition. -/
structure OriginalRemarriageAfterNullityByCanon1684 where
  firstNullitySentenceConfirmedOnAppeal : Bool
  confirmationByDecreeOrSecondSentence : Bool
  confirmationNotifiedToBothInterestedSpouses : Bool
  prohibitionAttachedToSentenceOrDecree : Bool
  prohibitionSetByLocalOrdinary : Bool

def OriginalCanon1684p1RemarriageConditions (c : OriginalRemarriageAfterNullityByCanon1684) : Prop :=
  c.firstNullitySentenceConfirmedOnAppeal = true /\
    c.confirmationByDecreeOrSecondSentence = true /\
    c.confirmationNotifiedToBothInterestedSpouses = true /\
    c.prohibitionAttachedToSentenceOrDecree = false /\
    c.prohibitionSetByLocalOrdinary = false

theorem canon1684p1_1983_remarriage_permission_has_confirmation_notice_and_no_prohibition
    (c : OriginalRemarriageAfterNullityByCanon1684) :
    OriginalCanon1684p1RemarriageConditions c ↔
      (c.firstNullitySentenceConfirmedOnAppeal = true /\
       c.confirmationByDecreeOrSecondSentence = true /\
       c.confirmationNotifiedToBothInterestedSpouses = true /\
       c.prohibitionAttachedToSentenceOrDecree = false /\
       c.prohibitionSetByLocalOrdinary = false) := by
  rfl

/-- Original 1983 §2: c.1644 remains applicable under either confirmation form. -/
structure OriginalCanon1644ConfirmationByCanon1684 where
  confirmedBySecondSentence : Bool
  confirmedByDecree : Bool
  canon1644Observed : Bool

def OriginalCanon1684p2RequiresCanon1644 (c : OriginalCanon1644ConfirmationByCanon1684) : Prop :=
  (c.confirmedBySecondSentence = true \/ c.confirmedByDecree = true) →
    c.canon1644Observed = true

theorem canon1684p2_1983_canon1644_applies_to_sentence_or_decree_confirmation
    (c : OriginalCanon1644ConfirmationByCanon1684)
    (rule : OriginalCanon1684p2RequiresCanon1644 c)
    (confirmation : c.confirmedBySecondSentence = true \/ c.confirmedByDecree = true) :
    c.canon1644Observed = true := rule confirmation

end CanonLaw.BookVII.Canon1684
