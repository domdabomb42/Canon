import Std

namespace CanonLaw.BookIV.Canon921

/- Canon 921: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: strongly urged repeat reception as viaticum. -/
def repeatViaticum (dangerOfDeath : Bool) (alreadyReceivedToday : Bool) : Bool :=
  (dangerOfDeath && alreadyReceivedToday)

/-- Sufficient local test: fixing alreadyReceivedToday = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem repeatViaticum_blocked (dangerOfDeath : Bool) :
    repeatViaticum dangerOfDeath false = false := by
  cases dangerOfDeath <;> decide

/-- p1: Danger of death triggers pastoral duty. -/
def viaticumNourishmentDuty (faithful : Bool) (deathDanger : Bool) : Bool :=
  (faithful && deathDanger)

/-- Sufficient local test: fixing deathDanger = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem viaticumNourishmentDuty_blocked (faithful : Bool) :
    viaticumNourishmentDuty faithful false = false := by
  cases faithful <;> decide

/-- p3: Frequent reception on separate days recommended. -/
def repeatedViaticumRecommendation (deathDangerPersists : Bool) (distinctDays : Bool) : Bool :=
  (deathDangerPersists && distinctDays)

/-- Sufficient local test: fixing distinctDays = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem repeatedViaticumRecommendation_blocked (deathDangerPersists : Bool) :
    repeatedViaticumRecommendation deathDangerPersists false = false := by
  cases deathDangerPersists <;> decide

end CanonLaw.BookIV.Canon921
