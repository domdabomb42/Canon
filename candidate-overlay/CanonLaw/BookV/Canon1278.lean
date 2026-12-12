import Std

namespace CanonLaw.BookV.Canon1278

/- Canon 1278: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- May entrust functions in canons 1276 and 1279. -/
def financeOfficerDelegation (diocesanBishop : Bool) (financeOfficer : Bool) (specifiedFunction : Bool) : Bool :=
  (diocesanBishop && financeOfficer && specifiedFunction)

/-- Sufficient local test: fixing specifiedFunction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem financeOfficerDelegation_blocked (diocesanBishop : Bool) (financeOfficer : Bool) :
    financeOfficerDelegation diocesanBishop financeOfficer false = false := by
  cases diocesanBishop <;> cases financeOfficer <;> decide

end CanonLaw.BookV.Canon1278
