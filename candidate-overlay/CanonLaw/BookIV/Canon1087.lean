import Std

namespace CanonLaw.BookIV.Canon1087

/- Canon 1087: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Orders impediment. -/
def ordersInvalidity (inSacredOrders : Bool) (notDispensed : Bool) : Bool :=
  (inSacredOrders && notDispensed)

/-- Sufficient local test: fixing notDispensed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordersInvalidity_blocked (inSacredOrders : Bool) :
    ordersInvalidity inSacredOrders false = false := by
  cases inSacredOrders <;> decide

end CanonLaw.BookIV.Canon1087
