import Std

namespace CanonLaw.BookVII.Canon1485

/- Canon 1485: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Validity gate for renunciation, settlement etc. -/
def specialMandateValidityGate (actRequiresSpecialMandate : Bool) (hasSpecialMandate : Bool) : Bool :=
  ((!actRequiresSpecialMandate) || hasSpecialMandate)

/-- Sufficient local test: fixing hasSpecialMandate = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specialMandateValidityGate_sufficient (actRequiresSpecialMandate : Bool) :
    specialMandateValidityGate actRequiresSpecialMandate true = true := by
  cases actRequiresSpecialMandate <;> decide

/-- Concrete statutory categories. -/
def listedSpecialMandateRequired (renounceAction : Bool) (renounceInstance : Bool) (renounceActs : Bool) (settlement : Bool) (bargain : Bool) (arbitration : Bool) (otherLegalRequirement : Bool) : Bool :=
  (renounceAction || renounceInstance || renounceActs || settlement || bargain || arbitration || otherLegalRequirement)

/-- Sufficient local test: fixing otherLegalRequirement = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem listedSpecialMandateRequired_sufficient (renounceAction : Bool) (renounceInstance : Bool) (renounceActs : Bool) (settlement : Bool) (bargain : Bool) (arbitration : Bool) :
    listedSpecialMandateRequired renounceAction renounceInstance renounceActs settlement bargain arbitration true = true := by
  cases renounceAction <;> cases renounceInstance <;> cases renounceActs <;> cases settlement <;> cases bargain <;> cases arbitration <;> decide

end CanonLaw.BookVII.Canon1485
