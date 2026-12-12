import Std

namespace CanonLaw.BookII.Canon340

/- Canon 340: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Suspension until successor decides. -/
def councilInterrupted (councilUnderway : Bool) (seeBecomesVacant : Bool) (newPopeContinues : Bool) (newPopeDissolves : Bool) : Bool :=
  (councilUnderway && seeBecomesVacant && (!newPopeContinues) && (!newPopeDissolves))

/-- Sufficient local test: fixing newPopeDissolves = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem councilInterrupted_blocked (councilUnderway : Bool) (seeBecomesVacant : Bool) (newPopeContinues : Bool) :
    councilInterrupted councilUnderway seeBecomesVacant newPopeContinues true = false := by
  cases councilUnderway <;> cases seeBecomesVacant <;> cases newPopeContinues <;> decide

/-- New pontiff decides continuation or dissolution; no automatic resumption. -/
def councilResumptionCompetence (interruptedCouncil : Bool) (newRomanPontiff : Bool) : Bool :=
  (interruptedCouncil && newRomanPontiff)

/-- Sufficient local test: fixing newRomanPontiff = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem councilResumptionCompetence_blocked (interruptedCouncil : Bool) :
    councilResumptionCompetence interruptedCouncil false = false := by
  cases interruptedCouncil <;> decide

end CanonLaw.BookII.Canon340
