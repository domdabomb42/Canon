import Std

namespace CanonLaw.BookI.Canon77

/- Canon 77: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Interpretive constraint: c.36 and actual benefit; no fabricated benefit measure. -/
def interpretationAdmissible (conforms36 : Bool) (givesActualFavor : Bool) : Bool :=
  (conforms36 && givesActualFavor)

/-- Sufficient local test: fixing givesActualFavor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interpretationAdmissible_blocked (conforms36 : Bool) :
    interpretationAdmissible conforms36 false = false := by
  cases conforms36 <;> decide

end CanonLaw.BookI.Canon77
