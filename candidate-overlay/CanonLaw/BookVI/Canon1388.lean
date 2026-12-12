import Std

namespace CanonLaw.BookVI.Canon1388

/- Canon 1388: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: statutory suspension ground. -/
def concealedIrregularitySuspensionGround (approachesSacredOrders : Bool) (censureOrIrregularity : Bool) (voluntarilyConceals : Bool) : Bool :=
  (approachesSacredOrders && censureOrIrregularity && voluntarilyConceals)

/-- Sufficient local test: fixing voluntarilyConceals = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem concealedIrregularitySuspensionGround_blocked (approachesSacredOrders : Bool) (censureOrIrregularity : Bool) :
    concealedIrregularitySuspensionGround approachesSacredOrders censureOrIrregularity false = false := by
  cases approachesSacredOrders <;> cases censureOrIrregularity <;> decide

/-- Statutory one-year prohibition ground for bishop. -/
def unlawfulOrdinationBishopOneYearBar (bishop : Bool) (ordainsAnothersSubject : Bool) (noLegitimateDimissorialLetters : Bool) (contrary1015 : Bool) : Bool :=
  (bishop && ordainsAnothersSubject && noLegitimateDimissorialLetters && contrary1015)

/-- Sufficient local test: fixing contrary1015 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unlawfulOrdinationBishopOneYearBar_blocked (bishop : Bool) (ordainsAnothersSubject : Bool) (noLegitimateDimissorialLetters : Bool) :
    unlawfulOrdinationBishopOneYearBar bishop ordainsAnothersSubject noLegitimateDimissorialLetters false = false := by
  cases bishop <;> cases ordainsAnothersSubject <;> cases noLegitimateDimissorialLetters <;> decide

/-- Automatic suspension from order received, general liability separate. -/
def unlawfulOrdinationRecipientSuspensionGround (receivedOrdinationUnder1388p1 : Bool) : Bool :=
  receivedOrdinationUnder1388p1

end CanonLaw.BookVI.Canon1388
