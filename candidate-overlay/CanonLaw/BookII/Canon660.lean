import Std

namespace CanonLaw.BookII.Canon660

/- Canon 660: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: protect formation. -/
def impedingAssignmentProhibited (formationPeriod : Bool) (assignmentImpedesFormation : Bool) : Bool :=
  (formationPeriod && assignmentImpedesFormation)

/-- Sufficient local test: fixing assignmentImpedesFormation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem impedingAssignmentProhibited_blocked (formationPeriod : Bool) :
    impedingAssignmentProhibited formationPeriod false = false := by
  cases formationPeriod <;> decide

/-- [p1] Adapted spiritual, apostolic, doctrinal, practical formation; degrees when appropriate. -/
def systematicFormationDuty (religiousInFormation : Bool) : Bool :=
  religiousInFormation

end CanonLaw.BookII.Canon660
