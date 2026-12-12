import Std

namespace CanonLaw.BookIV.Canon986

/- Canon 986: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: every priest obliged in danger of death. -/
def deathConfessionDuty (priest : Bool) (dangerOfDeath : Bool) : Bool :=
  (priest && dangerOfDeath)

/-- Sufficient local test: fixing dangerOfDeath = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deathConfessionDuty_blocked (priest : Bool) :
    deathConfessionDuty priest false = false := by
  cases priest <;> decide

/-- p1: Provide opportunity for confession on reasonable request. -/
def reasonableConfessionProvisionDuty (pastoralOffice : Bool) (faithfulReasonablyRequest : Bool) : Bool :=
  (pastoralOffice && faithfulReasonablyRequest)

/-- Sufficient local test: fixing faithfulReasonablyRequest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reasonableConfessionProvisionDuty_blocked (pastoralOffice : Bool) :
    reasonableConfessionProvisionDuty pastoralOffice false = false := by
  cases pastoralOffice <;> decide

/-- Urgent necessity binds any confessor; death binds any priest. -/
def urgentNecessityConfessionDuty (confessor : Bool) (urgentNecessity : Bool) : Bool :=
  (confessor && urgentNecessity)

/-- Sufficient local test: fixing urgentNecessity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem urgentNecessityConfessionDuty_blocked (confessor : Bool) :
    urgentNecessityConfessionDuty confessor false = false := by
  cases confessor <;> decide

end CanonLaw.BookIV.Canon986
