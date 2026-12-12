import Std

namespace CanonLaw.BookII.Canon691

/- Canon 691: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: reserved indult. -/
def pontificalDepartureReserved (perpetuallyProfessed : Bool) (pontificalRight : Bool) (seeksDeparture : Bool) : Bool :=
  (perpetuallyProfessed && pontificalRight && seeksDeparture)

/-- Sufficient local test: fixing seeksDeparture = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pontificalDepartureReserved_blocked (perpetuallyProfessed : Bool) (pontificalRight : Bool) :
    pontificalDepartureReserved perpetuallyProfessed pontificalRight false = false := by
  cases perpetuallyProfessed <;> cases pontificalRight <;> decide

/-- [p1] Petition includes superior and council opinions to competent authority. -/
def perpetualDeparturePetitionGate (perpetuallyProfessed : Bool) (mostGraveCauses : Bool) (petitionViaSupremeModerator : Bool) : Bool :=
  (perpetuallyProfessed && mostGraveCauses && petitionViaSupremeModerator)

/-- Sufficient local test: fixing petitionViaSupremeModerator = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem perpetualDeparturePetitionGate_blocked (perpetuallyProfessed : Bool) (mostGraveCauses : Bool) :
    perpetualDeparturePetitionGate perpetuallyProfessed mostGraveCauses false = false := by
  cases perpetuallyProfessed <;> cases mostGraveCauses <;> decide

end CanonLaw.BookII.Canon691
