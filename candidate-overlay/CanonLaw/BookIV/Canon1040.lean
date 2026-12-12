import Std

namespace CanonLaw.BookIV.Canon1040

/- Canon 1040: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Only legally specified impediments count. -/
def receivingOrdersBlocked (irregularity : Bool) (simpleImpediment : Bool) : Bool :=
  (irregularity || simpleImpediment)

/-- Sufficient local test: fixing simpleImpediment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem receivingOrdersBlocked_sufficient (irregularity : Bool) :
    receivingOrdersBlocked irregularity true = true := by
  cases irregularity <;> decide

/-- No unlisted irregularity or simple impediment inferred. -/
def statutoryImpedimentClassification (impedimentEnumeratedByLaw : Bool) : Bool :=
  impedimentEnumeratedByLaw

end CanonLaw.BookIV.Canon1040
