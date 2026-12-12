import Std

namespace CanonLaw.BookI.Canon21

/- Canon 21: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- In doubt do not presume repeal; reconcile insofar as possible. -/
def noPresumedRevocation (doubt : Bool) : Bool :=
  doubt

/-- Duty to reconcile later and earlier laws insofar as possible; not presumed repeal. -/
def reconciliationRequired (doubt : Bool) (reconciliationPossible : Bool) : Bool :=
  (doubt && reconciliationPossible)

/-- Sufficient local test: fixing reconciliationPossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reconciliationRequired_blocked (doubt : Bool) :
    reconciliationRequired doubt false = false := by
  cases doubt <;> decide

end CanonLaw.BookI.Canon21
