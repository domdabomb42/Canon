import Std

namespace CanonLaw.BookIV.Canon1048

/- Canon 1048: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Exceptional exercise; subsequent recourse duty remains. -/
def urgentOccultExerciseGate (occult : Bool) (urgent : Bool) (authorityInaccessible : Bool) (graveHarmOrInfamyImminent : Bool) : Bool :=
  (occult && urgent && authorityInaccessible && graveHarmOrInfamyImminent)

/-- Sufficient local test: fixing graveHarmOrInfamyImminent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem urgentOccultExerciseGate_blocked (occult : Bool) (urgent : Bool) (authorityInaccessible : Bool) :
    urgentOccultExerciseGate occult urgent authorityInaccessible false = false := by
  cases occult <;> cases urgent <;> cases authorityInaccessible <;> decide

/-- main: Recourse promptly via confessor with name omitted remains obligatory. -/
def urgentOccultRecourseDuty (usedUrgentExerciseException : Bool) : Bool :=
  usedUrgentExerciseException

end CanonLaw.BookIV.Canon1048
