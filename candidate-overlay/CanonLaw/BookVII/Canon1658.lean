import Std

namespace CanonLaw.BookVII.Canon1658

/- Canon 1658: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Additional libellus requirements. -/
def oralLibellusAdditionalGate (clearCompleteFacts : Bool) (proofIndication : Bool) (documentsAttached : Bool) : Bool :=
  (clearCompleteFacts && proofIndication && documentsAttached)

/-- Sufficient local test: fixing documentsAttached = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oralLibellusAdditionalGate_blocked (clearCompleteFacts : Bool) (proofIndication : Bool) :
    oralLibellusAdditionalGate clearCompleteFacts proofIndication false = false := by
  cases clearCompleteFacts <;> cases proofIndication <;> decide

/-- p1i1: Additional pleading content. -/
def oralLibellusFactsGate (factsBriefCompleteClear : Bool) : Bool :=
  factsBriefCompleteClear

/-- p1i2: Identification of proof not immediately available. -/
def oralLibellusEvidenceIdentification (unavailableProofIdentified : Bool) (allowsImmediateCollection : Bool) : Bool :=
  (unavailableProofIdentified && allowsImmediateCollection)

/-- Sufficient local test: fixing allowsImmediateCollection = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oralLibellusEvidenceIdentification_blocked (unavailableProofIdentified : Bool) :
    oralLibellusEvidenceIdentification unavailableProofIdentified false = false := by
  cases unavailableProofIdentified <;> decide

/-- p2: Attachment of documents in original or authentic copy. -/
def oralLibellusDocumentAttachment (underlyingDocumentsAttachedAuthentic : Bool) : Bool :=
  underlyingDocumentsAttachedAuthentic

end CanonLaw.BookVII.Canon1658
