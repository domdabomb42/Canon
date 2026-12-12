import Std

namespace CanonLaw.BookII.Canon419

/- Canon 419: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Interim government by consultors. -/
def consultorsFallback (seeVacant : Bool) (administratorDesignated : Bool) (auxiliaryAvailable : Bool) (holySeeOtherwise : Bool) : Bool :=
  (seeVacant && (!administratorDesignated) && (!auxiliaryAvailable) && (!holySeeOtherwise))

/-- Sufficient local test: fixing holySeeOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consultorsFallback_blocked (seeVacant : Bool) (administratorDesignated : Bool) (auxiliaryAvailable : Bool) :
    consultorsFallback seeVacant administratorDesignated auxiliaryAvailable true = false := by
  cases seeVacant <;> cases administratorDesignated <;> cases auxiliaryAvailable <;> decide

end CanonLaw.BookII.Canon419
