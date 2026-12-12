import Std

namespace CanonLaw.BookII.Canon715

/- Canon 715: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: subject to bishop except institute consecrated life matters. -/
def diocesanAuthority (clericalMember : Bool) (incardinatedInDiocese : Bool) : Bool :=
  (clericalMember && incardinatedInDiocese)

/-- Sufficient local test: fixing incardinatedInDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanAuthority_blocked (clericalMember : Bool) :
    diocesanAuthority clericalMember false = false := by
  cases clericalMember <;> decide

/-- [p2] Dependence on bishop analogous to religious when assigned to proper works/governance. -/
def instituteIncardinatedClericDependence (clericalMember : Bool) (incardinatedInInstitute : Bool) (assignedProperWorksOrGovernance : Bool) : Bool :=
  (clericalMember && incardinatedInInstitute && assignedProperWorksOrGovernance)

/-- Sufficient local test: fixing assignedProperWorksOrGovernance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instituteIncardinatedClericDependence_blocked (clericalMember : Bool) (incardinatedInInstitute : Bool) :
    instituteIncardinatedClericDependence clericalMember incardinatedInInstitute false = false := by
  cases clericalMember <;> cases incardinatedInInstitute <;> decide

end CanonLaw.BookII.Canon715
