import Std

namespace CanonLaw.BookIV.Canon869

/- Canon 869: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: conditional baptism for persisting doubt about reception or validity. -/
def conditionalBaptismGate (seriousInvestigation : Bool) (doubtRemains : Bool) : Bool :=
  (seriousInvestigation && doubtRemains)

/-- Sufficient local test: fixing doubtRemains = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conditionalBaptismGate_blocked (seriousInvestigation : Bool) :
    conditionalBaptismGate seriousInvestigation false = false := by
  cases seriousInvestigation <;> decide

/-- p2: No conditional repetition merely because previous baptism was outside Catholic communion. -/
def nonCatholicConditionalBaptismBar (priorNonCatholicBaptism : Bool) (seriousValidityDoubtAfterInvestigation : Bool) : Bool :=
  (priorNonCatholicBaptism && (!seriousValidityDoubtAfterInvestigation))

/-- Sufficient local test: fixing seriousValidityDoubtAfterInvestigation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonCatholicConditionalBaptismBar_blocked (priorNonCatholicBaptism : Bool) :
    nonCatholicConditionalBaptismBar priorNonCatholicBaptism true = false := by
  cases priorNonCatholicBaptism <;> decide

/-- p3: Prior explanation of doubtful validity and, to an adult, doctrine required before conferral. -/
def priorExplanationDuty (doubtPersists : Bool) (priorExplanationGiven : Bool) : Bool :=
  (doubtPersists && (!priorExplanationGiven))

/-- Sufficient local test: fixing priorExplanationGiven = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priorExplanationDuty_blocked (doubtPersists : Bool) :
    priorExplanationDuty doubtPersists true = false := by
  cases doubtPersists <;> decide

end CanonLaw.BookIV.Canon869
