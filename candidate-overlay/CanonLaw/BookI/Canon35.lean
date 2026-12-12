import Std

namespace CanonLaw.BookI.Canon35

/- Canon 35: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Ordinary route for singular decree/precept/rescript; c.76 privilege route remains separate. -/
def executiveActAuthorized (executive : Bool) (competent : Bool) : Bool :=
  (executive && competent)

/-- Sufficient local test: fixing competent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executiveActAuthorized_blocked (executive : Bool) :
    executiveActAuthorized executive false = false := by
  cases executive <;> decide

/-- Preserves special competence route of c.76 §1, without assuming every rescript is a privilege. -/
def privilegeRouteReservation (particularFavor : Bool) (legislativeAuthority : Bool) (executiveGrantedPower : Bool) : Bool :=
  (particularFavor && (legislativeAuthority || executiveGrantedPower))

/-- Sufficient local test: fixing particularFavor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privilegeRouteReservation_blocked (legislativeAuthority : Bool) (executiveGrantedPower : Bool) :
    privilegeRouteReservation false legislativeAuthority executiveGrantedPower = false := by
  cases legislativeAuthority <;> cases executiveGrantedPower <;> decide

/-- Sufficient local test: fixing particularFavor = true, executiveGrantedPower = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privilegeRouteReservation_sufficient (legislativeAuthority : Bool) :
    privilegeRouteReservation true legislativeAuthority true = true := by
  cases legislativeAuthority <;> decide

end CanonLaw.BookI.Canon35
