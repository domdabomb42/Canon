import Std

namespace CanonLaw.BookVI.Canon1317

/- Canon 1317: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Lower legislator cannot establish dismissal penalty. -/
def lowerDismissalBar (lowerLegislator : Bool) (dismissalFromClericalState : Bool) : Bool :=
  (lowerLegislator && dismissalFromClericalState)

/-- Sufficient local test: fixing dismissalFromClericalState = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lowerDismissalBar_blocked (lowerLegislator : Bool) :
    lowerDismissalBar lowerLegislator false = false := by
  cases lowerLegislator <;> decide

/-- Necessity requirement independent of lower legislator dismissal bar. -/
def unnecessaryPenaltyLegislationBar (establishesPenalty : Bool) (necessaryForDiscipline : Bool) : Bool :=
  (establishesPenalty && (!necessaryForDiscipline))

/-- Sufficient local test: fixing necessaryForDiscipline = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unnecessaryPenaltyLegislationBar_blocked (establishesPenalty : Bool) :
    unnecessaryPenaltyLegislationBar establishesPenalty true = false := by
  cases establishesPenalty <;> decide

end CanonLaw.BookVI.Canon1317
