import Std

namespace CanonLaw.BookV.Canon1261

/- Canon 1261: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: freedom to give goods to Church. -/
def freeDonationRight (faithful : Bool) : Bool :=
  faithful

/-- §1: freedom of contribution. -/
def voluntaryGiftRight (faithful : Bool) (churchBenefit : Bool) : Bool :=
  (faithful && churchBenefit)

/-- Sufficient local test: fixing churchBenefit = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem voluntaryGiftRight_blocked (faithful : Bool) :
    voluntaryGiftRight faithful false = false := by
  cases faithful <;> decide

/-- §2: admonition and urging of c.222 §1 obligation. -/
def bishopSupportAdmonitionDuty (diocesanBishop : Bool) : Bool :=
  diocesanBishop

end CanonLaw.BookV.Canon1261
