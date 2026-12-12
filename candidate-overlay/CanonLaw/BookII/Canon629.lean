import Std

namespace CanonLaw.BookII.Canon629

/- Canon 629: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Residence exception. -/
def superiorAbsenceGate (superior : Bool) (absenceConformsProperLaw : Bool) : Bool :=
  (superior && absenceConformsProperLaw)

/-- Sufficient local test: fixing absenceConformsProperLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem superiorAbsenceGate_blocked (superior : Bool) :
    superiorAbsenceGate superior false = false := by
  cases superior <;> decide

end CanonLaw.BookII.Canon629
