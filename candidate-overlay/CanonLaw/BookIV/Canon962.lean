import Std

namespace CanonLaw.BookIV.Canon962

/- Canon 962: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: necessary for valid general absolution reception. -/
def generalAbsolutionRecipientGate (properDisposition : Bool) (intentionIndividualGraveConfession : Bool) : Bool :=
  (properDisposition && intentionIndividualGraveConfession)

/-- Sufficient local test: fixing intentionIndividualGraveConfession = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem generalAbsolutionRecipientGate_blocked (properDisposition : Bool) :
    generalAbsolutionRecipientGate properDisposition false = false := by
  cases properDisposition <;> decide

/-- p2: Explain reception requirements where feasible. -/
def generalAbsolutionInstructionDuty (generalAbsolution : Bool) (instructionFeasible : Bool) : Bool :=
  (generalAbsolution && instructionFeasible)

/-- Sufficient local test: fixing instructionFeasible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem generalAbsolutionInstructionDuty_blocked (generalAbsolution : Bool) :
    generalAbsolutionInstructionDuty generalAbsolution false = false := by
  cases generalAbsolution <;> decide

/-- p2: Exhort contrition even in danger of death if time. -/
def contritionExhortationDuty (generalAbsolution : Bool) (timeAvailable : Bool) : Bool :=
  (generalAbsolution && timeAvailable)

/-- Sufficient local test: fixing timeAvailable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contritionExhortationDuty_blocked (generalAbsolution : Bool) :
    contritionExhortationDuty generalAbsolution false = false := by
  cases generalAbsolution <;> decide

end CanonLaw.BookIV.Canon962
