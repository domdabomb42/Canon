import Std

namespace CanonLaw.BookII.Canon416

/- Canon 416: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Transfer effectiveness determined under c.418. -/
def vacancyTrigger (bishopDied : Bool) (resignationAccepted : Bool) (transferEffective : Bool) (privationNotified : Bool) : Bool :=
  (bishopDied || resignationAccepted || transferEffective || privationNotified)

/-- Sufficient local test: fixing privationNotified = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vacancyTrigger_sufficient (bishopDied : Bool) (resignationAccepted : Bool) (transferEffective : Bool) :
    vacancyTrigger bishopDied resignationAccepted transferEffective true = true := by
  cases bishopDied <;> cases resignationAccepted <;> cases transferEffective <;> decide

end CanonLaw.BookII.Canon416
