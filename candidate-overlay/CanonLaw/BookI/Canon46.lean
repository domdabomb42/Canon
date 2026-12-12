import Std

namespace CanonLaw.BookI.Canon46

/- Canon 46: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Issuer expiry alone does not end act. -/
def issuerExpiryPreservation (issuerAuthorityCeased : Bool) (expressOther : Bool) : Bool :=
  (issuerAuthorityCeased && (!expressOther))

/-- Sufficient local test: fixing expressOther = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem issuerExpiryPreservation_blocked (issuerAuthorityCeased : Bool) :
    issuerExpiryPreservation issuerAuthorityCeased true = false := by
  cases issuerAuthorityCeased <;> decide

end CanonLaw.BookI.Canon46
