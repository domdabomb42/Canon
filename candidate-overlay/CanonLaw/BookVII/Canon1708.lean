import Std

namespace CanonLaw.BookVII.Canon1708

/- Canon 1708: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Standing to contest ordination validity. -/
def ordinationChallengeStanding (cleric : Bool) (subjectOrdinary : Bool) (ordinationDioceseOrdinary : Bool) : Bool :=
  (cleric || subjectOrdinary || ordinationDioceseOrdinary)

/-- Sufficient local test: fixing ordinationDioceseOrdinary = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinationChallengeStanding_sufficient (cleric : Bool) (subjectOrdinary : Bool) :
    ordinationChallengeStanding cleric subjectOrdinary true = true := by
  cases cleric <;> cases subjectOrdinary <;> decide

end CanonLaw.BookVII.Canon1708
