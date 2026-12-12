import Std

namespace CanonLaw.BookII.Canon567

/- Canon 567: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: consultation required. -/
def consultSuperiorDuty (layReligiousHouse : Bool) (chaplainAppointment : Bool) : Bool :=
  (layReligiousHouse && chaplainAppointment)

/-- Sufficient local test: fixing chaplainAppointment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consultSuperiorDuty_blocked (layReligiousHouse : Bool) :
    consultSuperiorDuty layReligiousHouse false = false := by
  cases layReligiousHouse <;> decide

/-- [p2] No participation in internal governance by this appointment. -/
def chaplainInternalGovernanceBar (chaplain : Bool) (internalInstituteGovernance : Bool) : Bool :=
  (chaplain && internalInstituteGovernance)

/-- Sufficient local test: fixing internalInstituteGovernance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem chaplainInternalGovernanceBar_blocked (chaplain : Bool) :
    chaplainInternalGovernanceBar chaplain false = false := by
  cases chaplain <;> decide

end CanonLaw.BookII.Canon567
