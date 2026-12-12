import Std

namespace CanonLaw.BookVII.Canon1470

/- Canon 1470: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: restrict presence subject to particular law. -/
def courtPresenceOrdinaryGate (personNeededByLawOrJudge : Bool) (particularLawPermits : Bool) : Bool :=
  (personNeededByLawOrJudge || particularLawPermits)

/-- Sufficient local test: fixing particularLawPermits = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem courtPresenceOrdinaryGate_sufficient (personNeededByLawOrJudge : Bool) :
    courtPresenceOrdinaryGate personNeededByLawOrJudge true = true := by
  cases personNeededByLawOrJudge <;> decide

/-- p2: Judicial disciplinary competence. -/
def courtDisrespectSanctionGate (presentAtTrial : Bool) (graveDisrespectOrDisobedience : Bool) : Bool :=
  (presentAtTrial && graveDisrespectOrDisobedience)

/-- Sufficient local test: fixing graveDisrespectOrDisobedience = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem courtDisrespectSanctionGate_blocked (presentAtTrial : Bool) :
    courtDisrespectSanctionGate presentAtTrial false = false := by
  cases presentAtTrial <;> decide

end CanonLaw.BookVII.Canon1470
