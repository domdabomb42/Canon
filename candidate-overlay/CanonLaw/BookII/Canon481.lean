import Std

namespace CanonLaw.BookII.Canon481

/- Canon 481: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: episcopal exception. -/
def suspendedPower (vicar : Bool) (bishopFunctionSuspended : Bool) (vicarIsBishop : Bool) : Bool :=
  (vicar && bishopFunctionSuspended && (!vicarIsBishop))

/-- Sufficient local test: fixing vicarIsBishop = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem suspendedPower_blocked (vicar : Bool) (bishopFunctionSuspended : Bool) :
    suspendedPower vicar bishopFunctionSuspended true = false := by
  cases vicar <;> cases bishopFunctionSuspended <;> decide

/-- [p1] Listed cessation routes; exception pertains to vacancy. -/
def vicarTermExpiryOrLoss (termExpired : Bool) (resignationEffective : Bool) (removalNotified : Bool) (seeVacant : Bool) (exception406409 : Bool) : Bool :=
  (termExpired || resignationEffective || removalNotified || (seeVacant && (!exception406409)))

/-- Sufficient local test: fixing removalNotified = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicarTermExpiryOrLoss_sufficient (termExpired : Bool) (resignationEffective : Bool) (seeVacant : Bool) (exception406409 : Bool) :
    vicarTermExpiryOrLoss termExpired resignationEffective true seeVacant exception406409 = true := by
  cases termExpired <;> cases resignationEffective <;> cases seeVacant <;> cases exception406409 <;> decide

end CanonLaw.BookII.Canon481
