import Std

namespace CanonLaw.BookVII.Canon1734

/- Canon 1734: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: exceptions to prior written petition. -/
def priorPetitionRequired (recourseToBishopAgainstSubject : Bool) (decreeDecidingRecourseNotByBishop : Bool) (recourseUnder57Or1735 : Bool) : Bool :=
  (!(recourseToBishopAgainstSubject || decreeDecidingRecourseNotByBishop || recourseUnder57Or1735))

/-- Sufficient local test: fixing recourseUnder57Or1735 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priorPetitionRequired_blocked (recourseToBishopAgainstSubject : Bool) (decreeDecidingRecourseNotByBishop : Bool) :
    priorPetitionRequired recourseToBishopAgainstSubject decreeDecidingRecourseNotByBishop true = false := by
  cases recourseToBishopAgainstSubject <;> cases decreeDecidingRecourseNotByBishop <;> decide

/-- §2: peremptory window after legitimate notification. -/
def priorPetitionTimeliness (usefulDays : Nat) : Bool :=
  (decide (usefulDays ≤ 10))

/-- §1: deemed request, not automatic grant. -/
def suspensionDeemedRequested (priorWrittenPetitionSubmitted : Bool) : Bool :=
  priorWrittenPetitionSubmitted

end CanonLaw.BookVII.Canon1734
