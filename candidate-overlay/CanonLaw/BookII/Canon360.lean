import Std

namespace CanonLaw.BookII.Canon360

/- Canon 360: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Historical institutional text; current constitution separately reviewed. -/
def curialAuthorityGate (curialInstitution : Bool) (papalAuthority : Bool) (legallyAssignedCompetence : Bool) : Bool :=
  (curialInstitution && papalAuthority && legallyAssignedCompetence)

/-- Sufficient local test: fixing legallyAssignedCompetence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem curialAuthorityGate_blocked (curialInstitution : Bool) (papalAuthority : Bool) :
    curialAuthorityGate curialInstitution papalAuthority false = false := by
  cases curialInstitution <;> cases papalAuthority <;> decide

end CanonLaw.BookII.Canon360
