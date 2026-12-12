import Std

namespace CanonLaw.BookI.Canon128

/- Canon 128: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann124-128_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty to repair unlawfully inflicted harm; causal connection supplied. -/
def repairDuty (unlawfulDamage : Bool) (juridicAct : Bool) (maliceOrNegligence : Bool) : Bool :=
  (unlawfulDamage && (juridicAct || maliceOrNegligence))

/-- Sufficient local test: fixing unlawfulDamage = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem repairDuty_blocked (juridicAct : Bool) (maliceOrNegligence : Bool) :
    repairDuty false juridicAct maliceOrNegligence = false := by
  cases juridicAct <;> cases maliceOrNegligence <;> decide

/-- Sufficient local test: fixing unlawfulDamage = true, maliceOrNegligence = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem repairDuty_sufficient (juridicAct : Bool) :
    repairDuty true juridicAct true = true := by
  cases juridicAct <;> decide

end CanonLaw.BookI.Canon128
