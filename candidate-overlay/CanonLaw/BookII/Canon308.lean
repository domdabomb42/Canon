import Std

namespace CanonLaw.BookII.Canon308

/- Canon 308: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No dismissal of lawful member without cause and applicable procedure. -/
def dismissalBar (legitimatelyEnrolled : Bool) (justCause : Bool) (accordingToLawAndStatutes : Bool) : Bool :=
  (legitimatelyEnrolled && (!(justCause && accordingToLawAndStatutes)))

/-- Sufficient local test: fixing legitimatelyEnrolled = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissalBar_blocked (justCause : Bool) (accordingToLawAndStatutes : Bool) :
    dismissalBar false justCause accordingToLawAndStatutes = false := by
  cases justCause <;> cases accordingToLawAndStatutes <;> decide

/-- Sufficient local test: fixing legitimatelyEnrolled = true, accordingToLawAndStatutes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissalBar_sufficient (justCause : Bool) :
    dismissalBar true justCause false = true := by
  cases justCause <;> decide

end CanonLaw.BookII.Canon308
