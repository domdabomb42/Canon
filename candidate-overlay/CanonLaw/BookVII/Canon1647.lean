import Std

namespace CanonLaw.BookVII.Canon1647

/- Canon 1647: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §1: execution suspended subject to anti-delay exception. -/
def restitutioExecutionSuspension (restitutioPetition : Bool) : Bool :=
  restitutioPetition

/-- p2: Judicial exception to suspensive effect. -/
def suspectedDelayExecutionGate (probableIndicationsOfDelay : Bool) (suitableIndemnityGuarantee : Bool) : Bool :=
  (probableIndicationsOfDelay && suitableIndemnityGuarantee)

/-- Sufficient local test: fixing suitableIndemnityGuarantee = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem suspectedDelayExecutionGate_blocked (probableIndicationsOfDelay : Bool) :
    suspectedDelayExecutionGate probableIndicationsOfDelay false = false := by
  cases probableIndicationsOfDelay <;> decide

/-- Suspension only before execution starts; §2 anti-delay exception. -/
def restitutioInitialExecutionSuspension (restitutioPetition : Bool) (executionAlreadyBegun : Bool) : Bool :=
  (restitutioPetition && (!executionAlreadyBegun))

/-- Sufficient local test: fixing executionAlreadyBegun = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem restitutioInitialExecutionSuspension_blocked (restitutioPetition : Bool) :
    restitutioInitialExecutionSuspension restitutioPetition true = false := by
  cases restitutioPetition <;> decide

end CanonLaw.BookVII.Canon1647
