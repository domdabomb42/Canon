import Std

namespace CanonLaw.BookVII.Canon1633

/- Canon 1633: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- One-month default; longer granted period separately. -/
def ordinaryAppealPursuitTimeGate (monthsSinceIntroduction : Nat) (noLongerGrantedPeriod : Bool) : Bool :=
  ((decide (monthsSinceIntroduction ≤ 1)) && noLongerGrantedPeriod)

/-- Longer term is specific exception to one-month default. -/
def appealPursuitLongerTimeException (originalJudgeExtended : Bool) (withinExtendedTime : Bool) : Bool :=
  (originalJudgeExtended && withinExtendedTime)

/-- Sufficient local test: fixing withinExtendedTime = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem appealPursuitLongerTimeException_blocked (originalJudgeExtended : Bool) :
    appealPursuitLongerTimeException originalJudgeExtended false = false := by
  cases originalJudgeExtended <;> decide

end CanonLaw.BookVII.Canon1633
