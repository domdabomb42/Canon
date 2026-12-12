import Std

namespace CanonLaw.BookII.Canon566

/- Canon 566: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: office-based faculty. -/
def dangerOfDeathConfirmationFaculty (chaplain : Bool) (entrustedFaithful : Bool) (dangerOfDeath : Bool) : Bool :=
  (chaplain && entrustedFaithful && dangerOfDeath)

/-- Sufficient local test: fixing dangerOfDeath = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dangerOfDeathConfirmationFaculty_blocked (chaplain : Bool) (entrustedFaithful : Bool) :
    dangerOfDeathConfirmationFaculty chaplain entrustedFaithful false = false := by
  cases chaplain <;> cases entrustedFaithful <;> decide

/-- [p1] Faculty by office, separate from other sacramental requirements. -/
def chaplainEntrustedConfessionFaculty (chaplain : Bool) (faithfulEntrusted : Bool) : Bool :=
  (chaplain && faithfulEntrusted)

/-- Sufficient local test: fixing faithfulEntrusted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem chaplainEntrustedConfessionFaculty_blocked (chaplain : Bool) :
    chaplainEntrustedConfessionFaculty chaplain false = false := by
  cases chaplain <;> decide

/-- [p1] Faculty to preach to those entrusted. -/
def chaplainEntrustedPreachingFaculty (chaplain : Bool) (faithfulEntrusted : Bool) : Bool :=
  (chaplain && faithfulEntrusted)

/-- Sufficient local test: fixing faithfulEntrusted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem chaplainEntrustedPreachingFaculty_blocked (chaplain : Bool) :
    chaplainEntrustedPreachingFaculty chaplain false = false := by
  cases chaplain <;> decide

/-- [p1] Faculty by office; recipient eligibility separate. -/
def chaplainViaticumAnointingFaculty (chaplain : Bool) (faithfulEntrusted : Bool) : Bool :=
  (chaplain && faithfulEntrusted)

/-- Sufficient local test: fixing faithfulEntrusted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem chaplainViaticumAnointingFaculty_blocked (chaplain : Bool) :
    chaplainViaticumAnointingFaculty chaplain false = false := by
  cases chaplain <;> decide

/-- [p2] Local faculty for undeclared unreserved automatic censures; c.976 exception remains. -/
def chaplainCensureAbsolutionGate (chaplain : Bool) (hospitalPrisonOrSeaJourney : Bool) (samePlace : Bool) (lataeSententiae : Bool) (censureReserved : Bool) (censureDeclared : Bool) : Bool :=
  (chaplain && hospitalPrisonOrSeaJourney && samePlace && lataeSententiae && (!censureReserved) && (!censureDeclared))

/-- Sufficient local test: fixing censureDeclared = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem chaplainCensureAbsolutionGate_blocked (chaplain : Bool) (hospitalPrisonOrSeaJourney : Bool) (samePlace : Bool) (lataeSententiae : Bool) (censureReserved : Bool) :
    chaplainCensureAbsolutionGate chaplain hospitalPrisonOrSeaJourney samePlace lataeSententiae censureReserved true = false := by
  cases chaplain <;> cases hospitalPrisonOrSeaJourney <;> cases samePlace <;> cases lataeSententiae <;> cases censureReserved <;> decide

end CanonLaw.BookII.Canon566
