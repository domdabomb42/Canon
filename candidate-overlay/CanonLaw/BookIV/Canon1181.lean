import Std

namespace CanonLaw.BookIV.Canon1181

/- Canon 1181: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No deprivation of fitting funeral for poverty. -/
def funeralPovertyProtection (poorDeceased : Bool) (otherwiseEligible : Bool) : Bool :=
  (poorDeceased && otherwiseEligible)

/-- Sufficient local test: fixing otherwiseEligible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem funeralPovertyProtection_blocked (poorDeceased : Bool) :
    funeralPovertyProtection poorDeceased false = false := by
  cases poorDeceased <;> decide

end CanonLaw.BookIV.Canon1181
