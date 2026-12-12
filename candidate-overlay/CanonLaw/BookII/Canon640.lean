import Std

namespace CanonLaw.BookII.Canon640

/- Canon 640: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- According to ability and local conditions. -/
def charitableContributionDuty (institute : Bool) (hasMeans : Bool) : Bool :=
  (institute && hasMeans)

/-- Sufficient local test: fixing hasMeans = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem charitableContributionDuty_blocked (institute : Bool) :
    charitableContributionDuty institute false = false := by
  cases institute <;> decide

end CanonLaw.BookII.Canon640
