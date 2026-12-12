import Std

namespace CanonLaw.BookII.Canon726

/- Canon 726: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: indult route. -/
def midtermDepartureGate (temporarilyIncorporated : Bool) (freePetition : Bool) (graveCause : Bool) (supremeModerator : Bool) (councilConsent : Bool) : Bool :=
  (temporarilyIncorporated && freePetition && graveCause && supremeModerator && councilConsent)

/-- Sufficient local test: fixing councilConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem midtermDepartureGate_blocked (temporarilyIncorporated : Bool) (freePetition : Bool) (graveCause : Bool) (supremeModerator : Bool) :
    midtermDepartureGate temporarilyIncorporated freePetition graveCause supremeModerator false = false := by
  cases temporarilyIncorporated <;> cases freePetition <;> cases graveCause <;> cases supremeModerator <;> decide

/-- [p1] Free departure when term ends. -/
def secularDepartureAtTerm (temporaryIncorporationTermEnded : Bool) (memberWishesLeave : Bool) : Bool :=
  (temporaryIncorporationTermEnded && memberWishesLeave)

/-- Sufficient local test: fixing memberWishesLeave = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secularDepartureAtTerm_blocked (temporaryIncorporationTermEnded : Bool) :
    secularDepartureAtTerm temporaryIncorporationTermEnded false = false := by
  cases temporaryIncorporationTermEnded <;> decide

/-- [p1] Distinct from midterm indult. -/
def secularRenewalExclusionGate (temporaryIncorporationTermEnded : Bool) (majorModerator : Bool) (councilHeard : Bool) (justCause : Bool) : Bool :=
  (temporaryIncorporationTermEnded && majorModerator && councilHeard && justCause)

/-- Sufficient local test: fixing justCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secularRenewalExclusionGate_blocked (temporaryIncorporationTermEnded : Bool) (majorModerator : Bool) (councilHeard : Bool) :
    secularRenewalExclusionGate temporaryIncorporationTermEnded majorModerator councilHeard false = false := by
  cases temporaryIncorporationTermEnded <;> cases majorModerator <;> cases councilHeard <;> decide

end CanonLaw.BookII.Canon726
