import Std

namespace CanonLaw.BookVII.Canon1701

/- Canon 1701: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: defender must participate. -/
def bondDefenderInterventionDuty (nonconsummationProcess : Bool) : Bool :=
  nonconsummationProcess

/-- §2: exception for expert assistance, not admission of representative. -/
def legalExpertAssistanceGate (caseDifficulty : Bool) (bishopPermission : Bool) : Bool :=
  (caseDifficulty && bishopPermission)

/-- Sufficient local test: fixing bishopPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legalExpertAssistanceGate_blocked (caseDifficulty : Bool) :
    legalExpertAssistanceGate caseDifficulty false = false := by
  cases caseDifficulty <;> decide

/-- Expert assistance exception not general representation. -/
def legalRepresentativeNotAdmitted (nonconsummationProcess : Bool) (legalRepresentative : Bool) : Bool :=
  (nonconsummationProcess && legalRepresentative)

/-- Sufficient local test: fixing legalRepresentative = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legalRepresentativeNotAdmitted_blocked (nonconsummationProcess : Bool) :
    legalRepresentativeNotAdmitted nonconsummationProcess false = false := by
  cases nonconsummationProcess <;> decide

end CanonLaw.BookVII.Canon1701
