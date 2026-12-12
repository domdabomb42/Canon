import Std

namespace CanonLaw.BookII.Canon234

/- Canon 234: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: duty to erect minor seminary or similar institution where judged expedient. -/
def minorSeminaryErectionDuty (bishopJudgesExpedient : Bool) : Bool :=
  bishopJudgesExpedient

/-- [p1] Existing institution to be maintained and fostered. -/
def minorSeminaryPreservationDuty (existingMinorSeminary : Bool) : Bool :=
  existingMinorSeminary

/-- [p2] Default preparation comparable to local higher-study entry education. -/
def regionalPreparationDuty (youngPriestCandidate : Bool) (particularCircumstancesOtherwise : Bool) : Bool :=
  (youngPriestCandidate && (!particularCircumstancesOtherwise))

/-- Sufficient local test: fixing particularCircumstancesOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem regionalPreparationDuty_blocked (youngPriestCandidate : Bool) :
    regionalPreparationDuty youngPriestCandidate true = false := by
  cases youngPriestCandidate <;> decide

end CanonLaw.BookII.Canon234
