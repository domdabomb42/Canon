import Std

namespace CanonLaw.BookIV.Canon979

/- Canon 979: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Do not inquire name of accomplice. -/
def nameInquiryProhibition (confessor : Bool) (asksAccompliceName : Bool) : Bool :=
  (confessor && asksAccompliceName)

/-- Sufficient local test: fixing asksAccompliceName = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nameInquiryProhibition_blocked (confessor : Bool) :
    nameInquiryProhibition confessor false = false := by
  cases confessor <;> decide

/-- Prudence and discretion considering age and condition. -/
def confessorQuestioningDuty (confessorPosesQuestions : Bool) : Bool :=
  confessorPosesQuestions

end CanonLaw.BookIV.Canon979
