import Std

namespace CanonLaw.BookVII.Canon1564

/- Canon 1564: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Question quality constraints. -/
def questionQualityGate (brief : Bool) (adapted : Bool) (singlePoint : Bool) (notDeceptiveOrLeading : Bool) (notOffensive : Bool) (relevant : Bool) : Bool :=
  (brief && adapted && singlePoint && notDeceptiveOrLeading && notOffensive && relevant)

/-- Sufficient local test: fixing relevant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem questionQualityGate_blocked (brief : Bool) (adapted : Bool) (singlePoint : Bool) (notDeceptiveOrLeading : Bool) (notOffensive : Bool) :
    questionQualityGate brief adapted singlePoint notDeceptiveOrLeading notOffensive false = false := by
  cases brief <;> cases adapted <;> cases singlePoint <;> cases notDeceptiveOrLeading <;> cases notOffensive <;> decide

end CanonLaw.BookVII.Canon1564
