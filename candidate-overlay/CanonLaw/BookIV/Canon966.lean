import Std

namespace CanonLaw.BookIV.Canon966

/- Canon 966: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary validity gate, canon 976 supplies exceptional faculty. -/
def absolutionMinisterValidityGate (priest : Bool) (faculty : Bool) : Bool :=
  (priest && faculty)

/-- Sufficient local test: fixing faculty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absolutionMinisterValidityGate_blocked (priest : Bool) :
    absolutionMinisterValidityGate priest false = false := by
  cases priest <;> decide

/-- p2: Legal sources of faculty. -/
def confessionFacultySource (byLaw : Bool) (competentGrant : Bool) : Bool :=
  (byLaw || competentGrant)

/-- Sufficient local test: fixing competentGrant = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem confessionFacultySource_sufficient (byLaw : Bool) :
    confessionFacultySource byLaw true = true := by
  cases byLaw <;> decide

end CanonLaw.BookIV.Canon966
