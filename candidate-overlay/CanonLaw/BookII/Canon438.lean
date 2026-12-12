import Std

namespace CanonLaw.BookII.Canon438

/- Canon 438: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Exception to honorary title. -/
def governanceFromTitleException (patriarchOrPrimate : Bool) (apostolicPrivilege : Bool) (approvedCustom : Bool) : Bool :=
  (patriarchOrPrimate && (apostolicPrivilege || approvedCustom))

/-- Sufficient local test: fixing patriarchOrPrimate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem governanceFromTitleException_blocked (apostolicPrivilege : Bool) (approvedCustom : Bool) :
    governanceFromTitleException false apostolicPrivilege approvedCustom = false := by
  cases apostolicPrivilege <;> cases approvedCustom <;> decide

/-- Sufficient local test: fixing patriarchOrPrimate = true, approvedCustom = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem governanceFromTitleException_sufficient (apostolicPrivilege : Bool) :
    governanceFromTitleException true apostolicPrivilege true = true := by
  cases apostolicPrivilege <;> decide

end CanonLaw.BookII.Canon438
