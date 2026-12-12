import Std

namespace CanonLaw.BookIV.Canon1251

/- Canon 1251: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1244-1253_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Ordinary universal Friday requirement; local substitutions and personal scope separate. -/
def fridayAbstinenceBaseline (friday : Bool) (notSolemnity : Bool) : Bool :=
  (friday && notSolemnity)

/-- Sufficient local test: fixing notSolemnity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fridayAbstinenceBaseline_blocked (friday : Bool) :
    fridayAbstinenceBaseline friday false = false := by
  cases friday <;> decide

/-- main: Both practices prescribed, age and dispensation conditions external. -/
def ashWednesdayGoodFridayFastAbstinence (ashWednesday : Bool) (goodFriday : Bool) : Bool :=
  (ashWednesday || goodFriday)

/-- Sufficient local test: fixing goodFriday = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ashWednesdayGoodFridayFastAbstinence_sufficient (ashWednesday : Bool) :
    ashWednesdayGoodFridayFastAbstinence ashWednesday true = true := by
  cases ashWednesday <;> decide

end CanonLaw.BookIV.Canon1251
