import Std

namespace CanonLaw.BookIV.Canon975

/- Canon 975: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Relevant faculty ceases on applicable basis loss; separate revocation. -/
def habitualFacultyCessation (lossOffice : Bool) (excardination : Bool) (lossDomicile : Bool) : Bool :=
  (lossOffice || excardination || lossDomicile)

/-- Sufficient local test: fixing lossDomicile = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem habitualFacultyCessation_sufficient (lossOffice : Bool) (excardination : Bool) :
    habitualFacultyCessation lossOffice excardination true = true := by
  cases lossOffice <;> cases excardination <;> decide

end CanonLaw.BookIV.Canon975
