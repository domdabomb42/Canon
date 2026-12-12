import Std

namespace CanonLaw.BookII.Canon692

/- Canon 692: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Automatic dispensation upon nonrejected notice. -/
def vowsDispensed (legitimateDepartureIndult : Bool) (notified : Bool) (rejectedAtNotification : Bool) : Bool :=
  (legitimateDepartureIndult && notified && (!rejectedAtNotification))

/-- Sufficient local test: fixing rejectedAtNotification = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vowsDispensed_blocked (legitimateDepartureIndult : Bool) (notified : Bool) :
    vowsDispensed legitimateDepartureIndult notified true = false := by
  cases legitimateDepartureIndult <;> cases notified <;> decide

end CanonLaw.BookII.Canon692
