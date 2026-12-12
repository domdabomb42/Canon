import Std

namespace CanonLaw.BookIV.Canon1117

/- Canon 1117: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Amended 2009: formal defection not an exemption. -/
def formObligation (atLeastOneCatholic : Bool) (noApplicable1127Exception : Bool) : Bool :=
  (atLeastOneCatholic && noApplicable1127Exception)

/-- Sufficient local test: fixing noApplicable1127Exception = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem formObligation_blocked (atLeastOneCatholic : Bool) :
    formObligation atLeastOneCatholic false = false := by
  cases atLeastOneCatholic <;> decide

end CanonLaw.BookIV.Canon1117
