import Std

namespace CanonLaw.BookI.Canon186

/- Canon 186: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Effectiveness requires written communication by competent authority. -/
def effectiveTimeAgeLoss (termOrAgeGround : Bool) (competentWrittenNotice : Bool) : Bool :=
  (termOrAgeGround && competentWrittenNotice)

/-- Sufficient local test: fixing competentWrittenNotice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem effectiveTimeAgeLoss_blocked (termOrAgeGround : Bool) :
    effectiveTimeAgeLoss termOrAgeGround false = false := by
  cases termOrAgeGround <;> decide

end CanonLaw.BookI.Canon186
