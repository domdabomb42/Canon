import Std

namespace CanonLaw.BookI.Canon195

/- Canon 195: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Support for suitable period required, duration adjudicated. -/
def supportDuty (removedByDecree : Bool) (officeProvidedSupport : Bool) (otherProvision : Bool) : Bool :=
  (removedByDecree && officeProvidedSupport && (!otherProvision))

/-- Sufficient local test: fixing otherProvision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem supportDuty_blocked (removedByDecree : Bool) (officeProvidedSupport : Bool) :
    supportDuty removedByDecree officeProvidedSupport true = false := by
  cases removedByDecree <;> cases officeProvidedSupport <;> decide

end CanonLaw.BookI.Canon195
