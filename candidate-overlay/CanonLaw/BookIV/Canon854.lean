import Std

namespace CanonLaw.BookIV.Canon854

/- Canon 854: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Permitted ordinary modes subject to conference norms. -/
def ordinaryMode (immersion : Bool) (pouring : Bool) : Bool :=
  (immersion || pouring)

/-- Sufficient local test: fixing pouring = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryMode_sufficient (immersion : Bool) :
    ordinaryMode immersion true = true := by
  cases immersion <;> decide

/-- Mode and conference norms; no universal sufficiency of validity. -/
def baptismMethodCompliance (immersion : Bool) (pouring : Bool) (conferenceNormsObserved : Bool) : Bool :=
  ((immersion || pouring) && conferenceNormsObserved)

/-- Sufficient local test: fixing conferenceNormsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem baptismMethodCompliance_blocked (immersion : Bool) (pouring : Bool) :
    baptismMethodCompliance immersion pouring false = false := by
  cases immersion <;> cases pouring <;> decide

/-- Sufficient local test: fixing pouring = true, conferenceNormsObserved = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem baptismMethodCompliance_sufficient (immersion : Bool) :
    baptismMethodCompliance immersion true true = true := by
  cases immersion <;> decide

end CanonLaw.BookIV.Canon854
