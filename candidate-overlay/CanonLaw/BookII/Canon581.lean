import Std

namespace CanonLaw.BookII.Canon581

/- Canon 581: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Internal division or boundary revision. -/
def divisionCompetence (competentInstituteAuthority : Bool) (conformsConstitutions : Bool) : Bool :=
  (competentInstituteAuthority && conformsConstitutions)

/-- Sufficient local test: fixing conformsConstitutions = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem divisionCompetence_blocked (competentInstituteAuthority : Bool) :
    divisionCompetence competentInstituteAuthority false = false := by
  cases competentInstituteAuthority <;> decide

end CanonLaw.BookII.Canon581
