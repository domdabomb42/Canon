import Std

namespace CanonLaw.BookIV.Canon1031

/- Canon 1031: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: universal ordinary baseline subject to higher local age and dispensation. -/
def ordinaryPresbyterAgeGate (years : Nat) (monthsSinceDiaconate : Nat) (mature : Bool) : Bool :=
  ((decide (years ≥ 25)) && (decide (monthsSinceDiaconate ≥ 6)) && mature)

/-- §2: ordinary minimum and spousal consent. -/
def ordinaryMarriedPermanentDeaconAge (years : Nat) (wifeConsent : Bool) : Bool :=
  ((decide (years ≥ 35)) && wifeConsent)

/-- p3: Conference may set higher minimum age. -/
def conferenceHigherAgeCompetence (bishopsConference : Bool) (higherAge : Bool) : Bool :=
  (bishopsConference && higherAge)

/-- Sufficient local test: fixing higherAge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conferenceHigherAgeCompetence_blocked (bishopsConference : Bool) :
    conferenceHigherAgeCompetence bishopsConference false = false := by
  cases bishopsConference <;> decide

/-- p4: Reserved to Apostolic See. -/
def ageDispensationReserved (dispensationExceedsOneYear : Bool) : Bool :=
  dispensationExceedsOneYear

/-- Ordinary minimum for presbyterate-bound deacon, subject to applicable dispensations. -/
def transitionalDeaconAgeMinimum (years : Nat) : Bool :=
  (decide (years ≥ 23))

/-- Ordinary minimum for unmarried permanent deacon. -/
def unmarriedPermanentDeaconAgeMinimum (years : Nat) : Bool :=
  (decide (years ≥ 25))

end CanonLaw.BookIV.Canon1031
