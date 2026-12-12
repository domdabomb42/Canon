import Std

namespace CanonLaw.BookVII.Canon1541

/- Canon 1541: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Rebuttable probative force. -/
def publicDocumentTrustGate (publicDocument : Bool) (directlyPrincipallyAffirms : Bool) (noEvidentContraryProof : Bool) : Bool :=
  (publicDocument && directlyPrincipallyAffirms && noEvidentContraryProof)

/-- Sufficient local test: fixing noEvidentContraryProof = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicDocumentTrustGate_blocked (publicDocument : Bool) (directlyPrincipallyAffirms : Bool) :
    publicDocumentTrustGate publicDocument directlyPrincipallyAffirms false = false := by
  cases publicDocument <;> cases directlyPrincipallyAffirms <;> decide

end CanonLaw.BookVII.Canon1541
