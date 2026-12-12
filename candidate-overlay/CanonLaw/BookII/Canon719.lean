import Std

namespace CanonLaw.BookII.Canon719

/- Canon 719: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: annual retreat. -/
def annualRetreatDuty (secularInstituteMember : Bool) : Bool :=
  secularInstituteMember

/-- [p2] Daily if possible, source of consecrated life. -/
def secularDailyEucharistIfPossible (secularInstituteMember : Bool) (dailyCelebrationPossible : Bool) : Bool :=
  (secularInstituteMember && dailyCelebrationPossible)

/-- Sufficient local test: fixing dailyCelebrationPossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secularDailyEucharistIfPossible_blocked (secularInstituteMember : Bool) :
    secularDailyEucharistIfPossible secularInstituteMember false = false := by
  cases secularInstituteMember <;> decide

/-- [p3] Free approach and frequent reception. -/
def secularPenanceFreedomDuty (secularInstituteMember : Bool) : Bool :=
  secularInstituteMember

/-- [p4] Freely seek necessary direction, even from moderators if desired. -/
def secularConscienceDirectionFreedom (secularInstituteMember : Bool) : Bool :=
  secularInstituteMember

end CanonLaw.BookII.Canon719
