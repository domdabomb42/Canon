import Std

namespace CanonLaw.BookII.Canon268

/- Canon 268: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: five-year route with both notices and no opposition within applicable four-month windows. -/
def incardinationByLaw (legitimateMove : Bool) (years : Nat) (writtenBoth : Bool) (noTimelyWrittenOpposition : Bool) : Bool :=
  (legitimateMove && (decide (years ≥ 5)) && writtenBoth && noTimelyWrittenOpposition)

/-- [p2] Loss of previous particular-church incardination. -/
def instituteExcardinationEffect (perpetualOrDefinitiveAdmission : Bool) (incardinatedUnder266p2 : Bool) : Bool :=
  (perpetualOrDefinitiveAdmission && incardinatedUnder266p2)

/-- Sufficient local test: fixing incardinatedUnder266p2 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instituteExcardinationEffect_blocked (perpetualOrDefinitiveAdmission : Bool) :
    instituteExcardinationEffect perpetualOrDefinitiveAdmission false = false := by
  cases perpetualOrDefinitiveAdmission <;> decide

end CanonLaw.BookII.Canon268
