import Std

namespace CanonLaw.BookIV.Canon1081

/- Canon 1081: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Prompt notification and marriage register notation. -/
def externalDispensationNoticeDuty (externalForumDispensation : Bool) (ministerUnder1079 : Bool) : Bool :=
  (externalForumDispensation && ministerUnder1079)

/-- Sufficient local test: fixing ministerUnder1079 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem externalDispensationNoticeDuty_blocked (externalForumDispensation : Bool) :
    externalDispensationNoticeDuty externalForumDispensation false = false := by
  cases externalForumDispensation <;> decide

end CanonLaw.BookIV.Canon1081
