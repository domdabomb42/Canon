import Std

namespace CanonLaw.BookVII.Canon1479

/- Canon 1479: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Judge appoints if absent or inadmissible. -/
def judgeCuratorAppointmentDuty (noCivilGuardian : Bool) (civilGuardianInadmissible : Bool) : Bool :=
  (noCivilGuardian || civilGuardianInadmissible)

/-- Sufficient local test: fixing civilGuardianInadmissible = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judgeCuratorAppointmentDuty_sufficient (noCivilGuardian : Bool) :
    judgeCuratorAppointmentDuty noCivilGuardian true = true := by
  cases noCivilGuardian <;> decide

/-- Possible bishop consultation precedes discretionary admission. -/
def civilCuratorAdmissionPermission (civilCurator : Bool) (admissible : Bool) (bishopHeardIfPossible : Bool) : Bool :=
  (civilCurator && admissible && bishopHeardIfPossible)

/-- Sufficient local test: fixing bishopHeardIfPossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilCuratorAdmissionPermission_blocked (civilCurator : Bool) (admissible : Bool) :
    civilCuratorAdmissionPermission civilCurator admissible false = false := by
  cases civilCurator <;> cases admissible <;> decide

end CanonLaw.BookVII.Canon1479
