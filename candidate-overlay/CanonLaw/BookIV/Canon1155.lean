import Std

namespace CanonLaw.BookIV.Canon1155

/- Canon 1155: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Praiseworthy readmission renounces separation right. -/
def readmissionRenouncesRight (innocentSpouse : Bool) (readmitsOther : Bool) : Bool :=
  (innocentSpouse && readmitsOther)

/-- Sufficient local test: fixing readmitsOther = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem readmissionRenouncesRight_blocked (innocentSpouse : Bool) :
    readmissionRenouncesRight innocentSpouse false = false := by
  cases innocentSpouse <;> decide

end CanonLaw.BookIV.Canon1155
