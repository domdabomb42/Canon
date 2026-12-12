import Std

namespace CanonLaw.BookII.Canon236

/- Canon 236: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- n.1: duration gate; special house and formation norms separately required. -/
def youngerDeaconFormationGate (youngCandidate : Bool) (years : Nat) (bishopGraveException : Bool) : Bool :=
  (youngCandidate && ((decide (years ≥ 3)) || bishopGraveException))

/-- [main] Second formation route; marital status does not alter this duration. -/
def matureDeaconFormationGate (matureCandidate : Bool) (years : Nat) (conferenceProgram : Bool) : Bool :=
  (matureCandidate && (decide (years ≥ 3)) && conferenceProgram)

/-- [maini1] Formation house route unless bishop grave reason; duration distinct. -/
def youngDeaconResidentialFormationGate (youngCandidate : Bool) (formationHouse : Bool) (bishopGraveException : Bool) : Bool :=
  (youngCandidate && (formationHouse || bishopGraveException))

/-- Sufficient local test: fixing youngCandidate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem youngDeaconResidentialFormationGate_blocked (formationHouse : Bool) (bishopGraveException : Bool) :
    youngDeaconResidentialFormationGate false formationHouse bishopGraveException = false := by
  cases formationHouse <;> cases bishopGraveException <;> decide

/-- Sufficient local test: fixing youngCandidate = true, bishopGraveException = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem youngDeaconResidentialFormationGate_sufficient (formationHouse : Bool) :
    youngDeaconResidentialFormationGate true formationHouse true = true := by
  cases formationHouse <;> decide

end CanonLaw.BookII.Canon236
