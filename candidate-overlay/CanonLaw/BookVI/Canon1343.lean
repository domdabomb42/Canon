import Std

namespace CanonLaw.BookVI.Canon1343

/- Canon 1343: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Discretion subject to aggravation and justice/reform/scandal criteria. -/
def discretionaryDecisionGate (discretionaryPenalty : Bool) (no1326MandatoryException : Bool) : Bool :=
  (discretionaryPenalty && no1326MandatoryException)

/-- Sufficient local test: fixing no1326MandatoryException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem discretionaryDecisionGate_blocked (discretionaryPenalty : Bool) :
    discretionaryDecisionGate discretionaryPenalty false = false := by
  cases discretionaryPenalty <;> decide

end CanonLaw.BookVI.Canon1343
