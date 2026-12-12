import Std

namespace CanonLaw.BookVII.Canon1489

/- Canon 1489: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Suspension and suitable sanctions. -/
def officeBetrayalSuspensionGround (advocateOrProcurator : Bool) (betraysOffice : Bool) : Bool :=
  (advocateOrProcurator && betraysOffice)

/-- Sufficient local test: fixing betraysOffice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officeBetrayalSuspensionGround_blocked (advocateOrProcurator : Bool) :
    officeBetrayalSuspensionGround advocateOrProcurator false = false := by
  cases advocateOrProcurator <;> decide

/-- Fine or other suitable penalty in addition to suspension. -/
def officeBetrayalAdditionalPenaltyDuty (advocateOrProcurator : Bool) (betraysOffice : Bool) : Bool :=
  (advocateOrProcurator && betraysOffice)

/-- Sufficient local test: fixing betraysOffice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officeBetrayalAdditionalPenaltyDuty_blocked (advocateOrProcurator : Bool) :
    officeBetrayalAdditionalPenaltyDuty advocateOrProcurator false = false := by
  cases advocateOrProcurator <;> decide

end CanonLaw.BookVII.Canon1489
