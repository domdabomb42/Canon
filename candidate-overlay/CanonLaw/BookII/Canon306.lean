import Std

namespace CanonLaw.BookII.Canon306

/- Canon 306: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Necessary and sufficient membership gate for association's rights, privileges and spiritual favors as specified. -/
def associationBenefits (validlyReceived : Bool) (legitimatelyDismissed : Bool) : Bool :=
  (validlyReceived && (!legitimatelyDismissed))

/-- Sufficient local test: fixing legitimatelyDismissed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem associationBenefits_blocked (validlyReceived : Bool) :
    associationBenefits validlyReceived true = false := by
  cases validlyReceived <;> decide

end CanonLaw.BookII.Canon306
