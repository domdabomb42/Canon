import Std

namespace CanonLaw.BookII.Canon645

/- Canon 645: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: evidence requirements; not automatic validity. -/
def basicDocumentGate (baptismProof : Bool) (confirmationProof : Bool) (freeStatusProof : Bool) : Bool :=
  (baptismProof && confirmationProof && freeStatusProof)

/-- Sufficient local test: fixing freeStatusProof = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem basicDocumentGate_blocked (baptismProof : Bool) (confirmationProof : Bool) :
    basicDocumentGate baptismProof confirmationProof false = false := by
  cases baptismProof <;> cases confirmationProof <;> decide

/-- [p2] Testimony from relevant ordinary, superior or rector. -/
def novitiatePriorStatusTestimonyDuty (candidateClericOrPreviouslyAdmitted : Bool) : Bool :=
  candidateClericOrPreviouslyAdmitted

/-- [p3] Additional suitability/freedom evidence. -/
def novitiateAdditionalProofDuty (properLawRequiresProof : Bool) : Bool :=
  properLawRequiresProof

/-- [p4] Discretionary inquiry including confidentiality; c.220 applies. -/
def novitiateFurtherInquiryGate (superior : Bool) (deemsNecessary : Bool) : Bool :=
  (superior && deemsNecessary)

/-- Sufficient local test: fixing deemsNecessary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem novitiateFurtherInquiryGate_blocked (superior : Bool) :
    novitiateFurtherInquiryGate superior false = false := by
  cases superior <;> decide

end CanonLaw.BookII.Canon645
