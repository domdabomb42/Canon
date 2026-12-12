import Std

namespace CanonLaw.BookIV.Canon1178

/- Canon 1178: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Own cathedral default. -/
def bishopCathedralDefault (diocesanBishop : Bool) (notChoseOtherChurch : Bool) : Bool :=
  (diocesanBishop && notChoseOtherChurch)

/-- Sufficient local test: fixing notChoseOtherChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopCathedralDefault_blocked (diocesanBishop : Bool) :
    bishopCathedralDefault diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookIV.Canon1178
