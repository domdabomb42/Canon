import Std

namespace CanonLaw.BookIV.Canon958

/- Canon 958: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: annual register inspection. -/
def annualBookInspection (ordinaryOrDelegate : Bool) (massOfferingRegister : Bool) : Bool :=
  (ordinaryOrDelegate && massOfferingRegister)

/-- Sufficient local test: fixing massOfferingRegister = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem annualBookInspection_blocked (ordinaryOrDelegate : Bool) :
    annualBookInspection ordinaryOrDelegate false = false := by
  cases ordinaryOrDelegate <;> decide

/-- p1: Special register of obligations, offerings and fulfillment. -/
def massOfferingRegisterDuty (pastorOrRector : Bool) (regularlyReceivesMassOfferings : Bool) : Bool :=
  (pastorOrRector && regularlyReceivesMassOfferings)

/-- Sufficient local test: fixing regularlyReceivesMassOfferings = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem massOfferingRegisterDuty_blocked (pastorOrRector : Bool) :
    massOfferingRegisterDuty pastorOrRector false = false := by
  cases pastorOrRector <;> decide

end CanonLaw.BookIV.Canon958
