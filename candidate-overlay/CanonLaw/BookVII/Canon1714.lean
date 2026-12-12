import Std

namespace CanonLaw.BookVII.Canon1714

/- Canon 1714: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Fallback to applicable local civil law. -/
def civilLawFallback (partiesSelectedNorms : Bool) (conferenceLawExists : Bool) : Bool :=
  ((!partiesSelectedNorms) && (!conferenceLawExists))

/-- Sufficient local test: fixing conferenceLawExists = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilLawFallback_blocked (partiesSelectedNorms : Bool) :
    civilLawFallback partiesSelectedNorms true = false := by
  cases partiesSelectedNorms <;> decide

end CanonLaw.BookVII.Canon1714
