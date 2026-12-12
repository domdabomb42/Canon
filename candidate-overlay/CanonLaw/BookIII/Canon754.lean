import Std

namespace CanonLaw.BookIII.Canon754

/- Canon 754: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann747-755_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty to observe qualifying constitutions and decrees. -/
def decreeObservanceDuty (faithful : Bool) (legitimateAuthority : Bool) (doctrinalDecree : Bool) : Bool :=
  (faithful && legitimateAuthority && doctrinalDecree)

/-- Sufficient local test: fixing doctrinalDecree = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem decreeObservanceDuty_blocked (faithful : Bool) (legitimateAuthority : Bool) :
    decreeObservanceDuty faithful legitimateAuthority false = false := by
  cases faithful <;> cases legitimateAuthority <;> decide

end CanonLaw.BookIII.Canon754
