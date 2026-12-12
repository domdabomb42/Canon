import Std

namespace CanonLaw.BookIII.Canon812

/- Canon 812: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Mandate requirement. -/
def theologyMandateDuty (teachesTheologicalDiscipline : Bool) (higherStudiesInstitute : Bool) : Bool :=
  (teachesTheologicalDiscipline && higherStudiesInstitute)

/-- Sufficient local test: fixing higherStudiesInstitute = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem theologyMandateDuty_blocked (teachesTheologicalDiscipline : Bool) :
    theologyMandateDuty teachesTheologicalDiscipline false = false := by
  cases teachesTheologicalDiscipline <;> decide

end CanonLaw.BookIII.Canon812
