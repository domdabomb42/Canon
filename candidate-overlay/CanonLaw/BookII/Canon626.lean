import Std

namespace CanonLaw.BookII.Canon626

/- Canon 626: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No direct or indirect canvassing for votes. -/
def voteProcurementProhibited (instituteElection : Bool) (voteProcurement : Bool) : Bool :=
  (instituteElection && voteProcurement)

/-- Sufficient local test: fixing voteProcurement = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem voteProcurementProhibited_blocked (instituteElection : Bool) :
    voteProcurementProhibited instituteElection false = false := by
  cases instituteElection <;> decide

end CanonLaw.BookII.Canon626
