import Std

namespace CanonLaw.BookI.Canon73

/- Canon 73: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Contrary law alone does not revoke rescript; not perpetual survival. -/
def contraryLawNoRevocation (contraryLaw : Bool) (lawProvidesOtherwise : Bool) : Bool :=
  (contraryLaw && (!lawProvidesOtherwise))

/-- Sufficient local test: fixing lawProvidesOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contraryLawNoRevocation_blocked (contraryLaw : Bool) :
    contraryLawNoRevocation contraryLaw true = false := by
  cases contraryLaw <;> decide

end CanonLaw.BookI.Canon73
