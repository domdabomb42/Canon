import Std

namespace CanonLaw.BookVII.Canon1473

/- Canon 1473: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Note and attest read verbatim. -/
def missingSignatureNotationDuty (signatureRequired : Bool) (unableOrUnwillingToSign : Bool) : Bool :=
  (signatureRequired && unableOrUnwillingToSign)

/-- Sufficient local test: fixing unableOrUnwillingToSign = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missingSignatureNotationDuty_blocked (signatureRequired : Bool) :
    missingSignatureNotationDuty signatureRequired false = false := by
  cases signatureRequired <;> decide

/-- Judge and notary attest verbatim reading and refusal/inability. -/
def verbatimReadingAttestationDuty (signatureRequired : Bool) (unableOrUnwilling : Bool) : Bool :=
  (signatureRequired && unableOrUnwilling)

/-- Sufficient local test: fixing unableOrUnwilling = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem verbatimReadingAttestationDuty_blocked (signatureRequired : Bool) :
    verbatimReadingAttestationDuty signatureRequired false = false := by
  cases signatureRequired <;> decide

end CanonLaw.BookVII.Canon1473
