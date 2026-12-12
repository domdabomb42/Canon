import Std

namespace CanonLaw.BookVII.Canon1432

/- Canon 1432: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Defender of bond appointment cases. -/
def bondDefenderAppointmentDuty (ordinationNullity : Bool) (marriageNullityOrDissolution : Bool) : Bool :=
  (ordinationNullity || marriageNullityOrDissolution)

/-- Sufficient local test: fixing marriageNullityOrDissolution = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bondDefenderAppointmentDuty_sufficient (ordinationNullity : Bool) :
    bondDefenderAppointmentDuty ordinationNullity true = true := by
  cases ordinationNullity <;> decide

/-- Propose and explain reasonable contrary arguments. -/
def bondDefenseArgumentDuty (defenderOfBond : Bool) (reasonableAgainstNullityOrDissolution : Bool) : Bool :=
  (defenderOfBond && reasonableAgainstNullityOrDissolution)

/-- Sufficient local test: fixing reasonableAgainstNullityOrDissolution = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bondDefenseArgumentDuty_blocked (defenderOfBond : Bool) :
    bondDefenseArgumentDuty defenderOfBond false = false := by
  cases defenderOfBond <;> decide

end CanonLaw.BookVII.Canon1432
