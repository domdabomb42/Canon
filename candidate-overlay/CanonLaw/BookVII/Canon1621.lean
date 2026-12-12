import Std

namespace CanonLaw.BookVII.Canon1621

/- Canon 1621: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Action within ten years; exception perpetual. -/
def irremediableActionTimeGate (yearsFromPublication : Nat) : Bool :=
  (decide (yearsFromPublication ≤ 10))

/-- main: Exception not time-barred; action has separate ten-year clock. -/
def irremediableExceptionPerpetual (irremediableNullity : Bool) (assertedByException : Bool) : Bool :=
  (irremediableNullity && assertedByException)

/-- Sufficient local test: fixing assertedByException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem irremediableExceptionPerpetual_blocked (irremediableNullity : Bool) :
    irremediableExceptionPerpetual irremediableNullity false = false := by
  cases irremediableNullity <;> decide

end CanonLaw.BookVII.Canon1621
