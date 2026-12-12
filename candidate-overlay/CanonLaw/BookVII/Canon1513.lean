import Std

namespace CanonLaw.BookVII.Canon1513

/- Canon 1513: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: joinder of issue. -/
def joinderClassification (controversyTermsDefined : Bool) (judgeDecree : Bool) : Bool :=
  (controversyTermsDefined && judgeDecree)

/-- Sufficient local test: fixing judgeDecree = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem joinderClassification_blocked (controversyTermsDefined : Bool) :
    joinderClassification controversyTermsDefined false = false := by
  cases controversyTermsDefined <;> decide

/-- p2: Convene parties to formulate doubt. -/
def difficultCasePartiesConveningDuty (difficultCase : Bool) : Bool :=
  difficultCase

/-- p3: Recourse to judge to change terms. -/
def joinderDecreeRecourseTimeGate (termsNotAgreed : Bool) (decreeCommunicated : Bool) (days : Nat) : Bool :=
  (termsNotAgreed && decreeCommunicated && (decide (days ≤ 10)))

end CanonLaw.BookVII.Canon1513
