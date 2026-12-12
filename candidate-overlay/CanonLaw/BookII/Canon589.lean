import Std

namespace CanonLaw.BookII.Canon589

/- Canon 589: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Alternative routes. -/
def pontificalRight (apostolicErection : Bool) (formalApostolicApproval : Bool) : Bool :=
  (apostolicErection || formalApostolicApproval)

/-- Sufficient local test: fixing formalApostolicApproval = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pontificalRight_sufficient (apostolicErection : Bool) :
    pontificalRight apostolicErection true = true := by
  cases apostolicErection <;> decide

end CanonLaw.BookII.Canon589
