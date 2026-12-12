import Std

namespace CanonLaw.BookVI.Canon1393

/- Canon 1393: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: specific offence ground. -/
def unlawfulCommerceOffenceGround (clericOrReligious : Bool) (tradingContraryToCanons : Bool) : Bool :=
  (clericOrReligious && tradingContraryToCanons)

/-- Sufficient local test: fixing tradingContraryToCanons = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unlawfulCommerceOffenceGround_blocked (clericOrReligious : Bool) :
    unlawfulCommerceOffenceGround clericOrReligious false = false := by
  cases clericOrReligious <;> decide

/-- Listed sanctions, repair obligation. -/
def residualFinancialOffenceGround (clericOrReligious : Bool) (notOtherwiseProvided : Bool) (financialOffence : Bool) (graveViolation285p4 : Bool) : Bool :=
  (clericOrReligious && notOtherwiseProvided && (financialOffence || graveViolation285p4))

/-- Sufficient local test: fixing notOtherwiseProvided = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residualFinancialOffenceGround_blocked (clericOrReligious : Bool) (financialOffence : Bool) (graveViolation285p4 : Bool) :
    residualFinancialOffenceGround clericOrReligious false financialOffence graveViolation285p4 = false := by
  cases clericOrReligious <;> cases financialOffence <;> cases graveViolation285p4 <;> decide

/-- Sufficient local test: fixing clericOrReligious = true, notOtherwiseProvided = true, graveViolation285p4 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residualFinancialOffenceGround_sufficient (financialOffence : Bool) :
    residualFinancialOffenceGround true true financialOffence true = true := by
  cases financialOffence <;> decide

end CanonLaw.BookVI.Canon1393
