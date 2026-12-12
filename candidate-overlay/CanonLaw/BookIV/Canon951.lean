import Std

namespace CanonLaw.BookIV.Canon951

/- Canon 951: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: no offering under any title for second concelebration same day. -/
def secondConcelebrationStipendProhibition (secondMassConcelebrated : Bool) : Bool :=
  secondMassConcelebrated

/-- p1: Ordinarily transfer additional offerings to purposes prescribed by ordinary; extrinsic title separate. -/
def multipleMassOfferingTransferDuty (multipleMasses : Bool) (receivedExtraOffering : Bool) (notChristmas : Bool) : Bool :=
  (multipleMasses && receivedExtraOffering && notChristmas)

/-- Sufficient local test: fixing notChristmas = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem multipleMassOfferingTransferDuty_blocked (multipleMasses : Bool) (receivedExtraOffering : Bool) :
    multipleMassOfferingTransferDuty multipleMasses receivedExtraOffering false = false := by
  cases multipleMasses <;> cases receivedExtraOffering <;> decide

end CanonLaw.BookIV.Canon951
