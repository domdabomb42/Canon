import Std

namespace CanonLaw.BookIV.Canon1230

/- Canon 1230: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Shrine classification. -/
def shrineClassification (sacredPlace : Bool) (pilgrims : Bool) (specialPiety : Bool) (localOrdinaryApproval : Bool) : Bool :=
  (sacredPlace && pilgrims && specialPiety && localOrdinaryApproval)

/-- Sufficient local test: fixing localOrdinaryApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem shrineClassification_blocked (sacredPlace : Bool) (pilgrims : Bool) (specialPiety : Bool) :
    shrineClassification sacredPlace pilgrims specialPiety false = false := by
  cases sacredPlace <;> cases pilgrims <;> cases specialPiety <;> decide

end CanonLaw.BookIV.Canon1230
