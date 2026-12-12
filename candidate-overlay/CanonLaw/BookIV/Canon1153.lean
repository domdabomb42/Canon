import Std

namespace CanonLaw.BookIV.Canon1153

/- Canon 1153: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: may leave on own authority if delay dangerous. -/
def immediateSeparationGate (graveDangerOrExcessiveDifficulty : Bool) (dangerInDelay : Bool) : Bool :=
  (graveDangerOrExcessiveDifficulty && dangerInDelay)

/-- Sufficient local test: fixing dangerInDelay = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem immediateSeparationGate_blocked (graveDangerOrExcessiveDifficulty : Bool) :
    immediateSeparationGate graveDangerOrExcessiveDifficulty false = false := by
  cases graveDangerOrExcessiveDifficulty <;> decide

/-- p2: Restoration after cause ceases. -/
def restoreCohabitationDuty (causeCeased : Bool) (authorityProvidesOtherwise : Bool) : Bool :=
  (causeCeased && (!authorityProvidesOtherwise))

/-- Sufficient local test: fixing authorityProvidesOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem restoreCohabitationDuty_blocked (causeCeased : Bool) :
    restoreCohabitationDuty causeCeased true = false := by
  cases causeCeased <;> decide

/-- Ordinary decree route; immediate self-help on danger in delay separately. -/
def separationByOrdinaryDecreeGate (graveSpiritualOrBodilyDanger : Bool) (spouseOrChildren : Bool) (commonLifeTooDifficult : Bool) (ordinaryDecree : Bool) : Bool :=
  (((graveSpiritualOrBodilyDanger && spouseOrChildren) || commonLifeTooDifficult) && ordinaryDecree)

/-- Sufficient local test: fixing ordinaryDecree = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem separationByOrdinaryDecreeGate_blocked (graveSpiritualOrBodilyDanger : Bool) (spouseOrChildren : Bool) (commonLifeTooDifficult : Bool) :
    separationByOrdinaryDecreeGate graveSpiritualOrBodilyDanger spouseOrChildren commonLifeTooDifficult false = false := by
  cases graveSpiritualOrBodilyDanger <;> cases spouseOrChildren <;> cases commonLifeTooDifficult <;> decide

/-- Sufficient local test: fixing commonLifeTooDifficult = true, ordinaryDecree = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem separationByOrdinaryDecreeGate_sufficient (graveSpiritualOrBodilyDanger : Bool) (spouseOrChildren : Bool) :
    separationByOrdinaryDecreeGate graveSpiritualOrBodilyDanger spouseOrChildren true true = true := by
  cases graveSpiritualOrBodilyDanger <;> cases spouseOrChildren <;> decide

end CanonLaw.BookIV.Canon1153
