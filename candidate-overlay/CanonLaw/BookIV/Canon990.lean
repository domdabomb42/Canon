import Std

namespace CanonLaw.BookIV.Canon990

/- Canon 990: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- May confess through interpreter subject to seal. -/
def interpreterGate (abuseAvoided : Bool) (scandalAvoided : Bool) : Bool :=
  (abuseAvoided && scandalAvoided)

/-- Sufficient local test: fixing scandalAvoided = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interpreterGate_blocked (abuseAvoided : Bool) :
    interpreterGate abuseAvoided false = false := by
  cases abuseAvoided <;> decide

/-- Interpreter route subject to 983 §2. -/
def interpreterConfessionPermission (abuseAvoided : Bool) (scandalAvoided : Bool) (confidentialityObserved : Bool) : Bool :=
  (abuseAvoided && scandalAvoided && confidentialityObserved)

/-- Sufficient local test: fixing confidentialityObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interpreterConfessionPermission_blocked (abuseAvoided : Bool) (scandalAvoided : Bool) :
    interpreterConfessionPermission abuseAvoided scandalAvoided false = false := by
  cases abuseAvoided <;> cases scandalAvoided <;> decide

end CanonLaw.BookIV.Canon990
