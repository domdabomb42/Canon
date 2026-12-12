import Std

namespace CanonLaw.BookIV.Canon1208

/- Canon 1208: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Prepare two copies for archives. -/
def dedicationDocumentDuty (churchDedicatedOrBlessed : Bool) (cemeteryBlessed : Bool) : Bool :=
  (churchDedicatedOrBlessed || cemeteryBlessed)

/-- Sufficient local test: fixing cemeteryBlessed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dedicationDocumentDuty_sufficient (churchDedicatedOrBlessed : Bool) :
    dedicationDocumentDuty churchDedicatedOrBlessed true = true := by
  cases churchDedicatedOrBlessed <;> decide

end CanonLaw.BookIV.Canon1208
