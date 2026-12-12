import Std

namespace CanonLaw.BookII.Canon384

/- Canon 384: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty of solicitude and support. -/
def presbyterSupportDuty (diocesanBishop : Bool) (presbyterUnderCare : Bool) : Bool :=
  (diocesanBishop && presbyterUnderCare)

/-- Sufficient local test: fixing presbyterUnderCare = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presbyterSupportDuty_blocked (diocesanBishop : Bool) :
    presbyterSupportDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon384
