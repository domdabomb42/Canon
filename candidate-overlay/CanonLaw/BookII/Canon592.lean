import Std

namespace CanonLaw.BookII.Canon592

/- Canon 592: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: periodic report per Apostolic See. -/
def reportDuty (supremeModerator : Bool) (reportingTimeReached : Bool) : Bool :=
  (supremeModerator && reportingTimeReached)

/-- Sufficient local test: fixing reportingTimeReached = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reportDuty_blocked (supremeModerator : Bool) :
    reportDuty supremeModerator false = false := by
  cases supremeModerator <;> decide

/-- [p2] Promote knowledge and observance by members. -/
def holySeeDocumentObservanceDuty (instituteModerator : Bool) (relevantHolySeeDocument : Bool) : Bool :=
  (instituteModerator && relevantHolySeeDocument)

/-- Sufficient local test: fixing relevantHolySeeDocument = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem holySeeDocumentObservanceDuty_blocked (instituteModerator : Bool) :
    holySeeDocumentObservanceDuty instituteModerator false = false := by
  cases instituteModerator <;> decide

end CanonLaw.BookII.Canon592
