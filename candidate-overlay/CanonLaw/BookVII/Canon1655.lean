import Std

namespace CanonLaw.BookVII.Canon1655

/- Canon 1655: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: minimum fifteen days maximum six months. -/
def personalExecutionTimeGate (days : Nat) (withinSixMonths : Bool) : Bool :=
  ((decide (days ≥ 15)) && withinSixMonths)

/-- p1: Transfer upon finality. -/
def realActionTransferDuty (realAction : Bool) (petitionerAwardedObject : Bool) (resJudicata : Bool) : Bool :=
  (realAction && petitionerAwardedObject && resJudicata)

/-- Sufficient local test: fixing resJudicata = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem realActionTransferDuty_blocked (realAction : Bool) (petitionerAwardedObject : Bool) :
    realActionTransferDuty realAction petitionerAwardedObject false = false := by
  cases realAction <;> cases petitionerAwardedObject <;> decide

/-- Judge considers nature and difficulty within statutory range. -/
def personalExecutionTimeSettingDuty (personalPerformanceOrdered : Bool) : Bool :=
  personalPerformanceOrdered

end CanonLaw.BookVII.Canon1655
