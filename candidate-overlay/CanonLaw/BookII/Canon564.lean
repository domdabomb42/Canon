import Std

namespace CanonLaw.BookII.Canon564

/- Canon 564: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Classification; at least partial pastoral care. -/
def chaplainClassification (priest : Bool) (stableEntrustedGroupCare : Bool) : Bool :=
  (priest && stableEntrustedGroupCare)

/-- Sufficient local test: fixing stableEntrustedGroupCare = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem chaplainClassification_blocked (priest : Bool) :
    chaplainClassification priest false = false := by
  cases priest <;> decide

end CanonLaw.BookII.Canon564
