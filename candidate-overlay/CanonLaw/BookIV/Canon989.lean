import Std

namespace CanonLaw.BookIV.Canon989

/- Canon 989: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- At least annual faithful confession of grave sins. -/
def annualGraveConfessionDuty (ageOfDiscretion : Bool) (graveSins : Bool) : Bool :=
  (ageOfDiscretion && graveSins)

/-- Sufficient local test: fixing graveSins = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem annualGraveConfessionDuty_blocked (ageOfDiscretion : Bool) :
    annualGraveConfessionDuty ageOfDiscretion false = false := by
  cases ageOfDiscretion <;> decide

end CanonLaw.BookIV.Canon989
