import Std

namespace CanonLaw.BookII.Canon420

/- Canon 420: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Fallback in mission jurisdiction. -/
def proVicarOrPrefectSucceeds (vicariateOrPrefectureVacant : Bool) (designatedProOfficial : Bool) (holySeeOtherwise : Bool) : Bool :=
  (vicariateOrPrefectureVacant && designatedProOfficial && (!holySeeOtherwise))

/-- Sufficient local test: fixing holySeeOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proVicarOrPrefectSucceeds_blocked (vicariateOrPrefectureVacant : Bool) (designatedProOfficial : Bool) :
    proVicarOrPrefectSucceeds vicariateOrPrefectureVacant designatedProOfficial true = false := by
  cases vicariateOrPrefectureVacant <;> cases designatedProOfficial <;> decide

end CanonLaw.BookII.Canon420
