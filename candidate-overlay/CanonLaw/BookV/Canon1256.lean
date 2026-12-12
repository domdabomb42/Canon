import Std

namespace CanonLaw.BookV.Canon1256

/- Canon 1256: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Ownership attributed to acquiring person under papal supreme authority. -/
def ownershipAttribution (juridicPerson : Bool) (legitimatelyAcquired : Bool) : Bool :=
  (juridicPerson && legitimatelyAcquired)

/-- Sufficient local test: fixing legitimatelyAcquired = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ownershipAttribution_blocked (juridicPerson : Bool) :
    ownershipAttribution juridicPerson false = false := by
  cases juridicPerson <;> decide

end CanonLaw.BookV.Canon1256
