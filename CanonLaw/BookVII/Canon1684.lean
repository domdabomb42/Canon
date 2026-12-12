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

end CanonLaw.BookVII.Canon1684
