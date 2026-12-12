import Std

namespace CanonLaw.BookII.Canon243

/- Canon 243: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty to have approved particular seminary rule. -/
def ownRuleDuty (seminary : Bool) : Bool :=
  seminary

/-- Particular seminary rule requires approval of competent bishop or bishops; contents complement national program. -/
def seminaryRuleApprovalDuty (seminary : Bool) (properRule : Bool) : Bool :=
  (seminary && properRule)

/-- Sufficient local test: fixing properRule = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem seminaryRuleApprovalDuty_blocked (seminary : Bool) :
    seminaryRuleApprovalDuty seminary false = false := by
  cases seminary <;> decide

end CanonLaw.BookII.Canon243
