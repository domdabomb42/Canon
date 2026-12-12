import Std

namespace CanonLaw.BookII.Canon302

/- Canon 302: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Clerical association classification. -/
def clericalAssociation (directedByClerics : Bool) (exerciseSacredOrders : Bool) (competentRecognition : Bool) : Bool :=
  (directedByClerics && exerciseSacredOrders && competentRecognition)

/-- Sufficient local test: fixing competentRecognition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericalAssociation_blocked (directedByClerics : Bool) (exerciseSacredOrders : Bool) :
    clericalAssociation directedByClerics exerciseSacredOrders false = false := by
  cases directedByClerics <;> cases exerciseSacredOrders <;> decide

end CanonLaw.BookII.Canon302
