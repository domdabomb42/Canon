import Std

namespace CanonLaw.BookIV.Canon948

/- Canon 948: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Separate Mass for each accepted offering. -/
def separateMassDuty (distinctIntentions : Bool) (separateAcceptedOfferings : Bool) : Bool :=
  (distinctIntentions && separateAcceptedOfferings)

/-- Sufficient local test: fixing separateAcceptedOfferings = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem separateMassDuty_blocked (distinctIntentions : Bool) :
    separateMassDuty distinctIntentions false = false := by
  cases distinctIntentions <;> decide

end CanonLaw.BookIV.Canon948
