import Std

namespace CanonLaw.BookVII.Canon1511

/- Canon 1511: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Acts null subject to 1507 §3. -/
def citationDefectNullity (notLegitimatelyCommunicated : Bool) (noAppearanceException : Bool) : Bool :=
  (notLegitimatelyCommunicated && noAppearanceException)

/-- Sufficient local test: fixing noAppearanceException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem citationDefectNullity_blocked (notLegitimatelyCommunicated : Bool) :
    citationDefectNullity notLegitimatelyCommunicated false = false := by
  cases notLegitimatelyCommunicated <;> decide

end CanonLaw.BookVII.Canon1511
