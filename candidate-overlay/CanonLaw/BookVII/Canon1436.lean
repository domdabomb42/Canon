import Std

namespace CanonLaw.BookVII.Canon1436

/- Canon 1436: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: same person may hold both offices but not same case. -/
def dualRoleSameCaseBar (samePerson : Bool) (promoterAndDefender : Bool) (sameCase : Bool) : Bool :=
  (samePerson && promoterAndDefender && sameCase)

/-- Sufficient local test: fixing sameCase = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dualRoleSameCaseBar_blocked (samePerson : Bool) (promoterAndDefender : Bool) :
    dualRoleSameCaseBar samePerson promoterAndDefender false = false := by
  cases samePerson <;> cases promoterAndDefender <;> decide

/-- p2: Removal competence, not arbitrary dismissal. -/
def promoterDefenderRemovalGate (bishop : Bool) (justCause : Bool) : Bool :=
  (bishop && justCause)

/-- Sufficient local test: fixing justCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem promoterDefenderRemovalGate_blocked (bishop : Bool) :
    promoterDefenderRemovalGate bishop false = false := by
  cases bishop <;> decide

/-- Dual office permitted; same-case prohibition retained. -/
def dualOfficePermittedInDifferentCases (samePerson : Bool) (bothOffices : Bool) (sameCase : Bool) : Bool :=
  (samePerson && bothOffices && (!sameCase))

/-- Sufficient local test: fixing sameCase = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dualOfficePermittedInDifferentCases_blocked (samePerson : Bool) (bothOffices : Bool) :
    dualOfficePermittedInDifferentCases samePerson bothOffices true = false := by
  cases samePerson <;> cases bothOffices <;> decide

end CanonLaw.BookVII.Canon1436
