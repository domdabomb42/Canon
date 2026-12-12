import Std

namespace CanonLaw.BookIV.Canon976

/- Canon 976: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Any priest validly and licitly absolves in danger of death. -/
def deathAbsolutionFaculty (priest : Bool) (penitentDangerOfDeath : Bool) : Bool :=
  (priest && penitentDangerOfDeath)

/-- Sufficient local test: fixing penitentDangerOfDeath = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deathAbsolutionFaculty_blocked (priest : Bool) :
    deathAbsolutionFaculty priest false = false := by
  cases priest <;> decide

end CanonLaw.BookIV.Canon976
