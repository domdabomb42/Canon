import Std

namespace CanonLaw.BookII.Canon240

/- Canon 240: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: opinion may never be sought for these decisions. -/
def consultationBar (decisionOrdersOrDismissal : Bool) (spiritualDirectorOrConfessor : Bool) : Bool :=
  (decisionOrdersOrDismissal && spiritualDirectorOrConfessor)

/-- Sufficient local test: fixing spiritualDirectorOrConfessor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consultationBar_blocked (decisionOrdersOrDismissal : Bool) :
    consultationBar decisionOrdersOrDismissal false = false := by
  cases decisionOrdersOrDismissal <;> decide

/-- [p1] Regular additional confessors. -/
def additionalConfessorsDuty (seminary : Bool) : Bool :=
  seminary

/-- [p1] Inside and outside seminary. -/
def choiceConfessorRight (seminarian : Bool) (disciplineObserved : Bool) : Bool :=
  (seminarian && disciplineObserved)

/-- Sufficient local test: fixing disciplineObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem choiceConfessorRight_blocked (seminarian : Bool) :
    choiceConfessorRight seminarian false = false := by
  cases seminarian <;> decide

end CanonLaw.BookII.Canon240
