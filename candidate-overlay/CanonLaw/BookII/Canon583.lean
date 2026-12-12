import Std

namespace CanonLaw.BookII.Canon583

/- Canon 583: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Apostolic permission prerequisite. -/
def changePermissionRequired (change : Bool) (affectsApostolicApprovedMatter : Bool) : Bool :=
  (change && affectsApostolicApprovedMatter)

/-- Sufficient local test: fixing affectsApostolicApprovedMatter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem changePermissionRequired_blocked (change : Bool) :
    changePermissionRequired change false = false := by
  cases change <;> decide

end CanonLaw.BookII.Canon583
