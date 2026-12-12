import Std

namespace CanonLaw.BookI.Canon123

/- Canon 123: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Default successor is immediately superior juridic person, subject to protected interests. -/
def superiorFallback (extinct : Bool) (publicPerson : Bool) (noDirectionInLawOrStatutes : Bool) : Bool :=
  (extinct && publicPerson && noDirectionInLawOrStatutes)

/-- Sufficient local test: fixing noDirectionInLawOrStatutes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem superiorFallback_blocked (extinct : Bool) (publicPerson : Bool) :
    superiorFallback extinct publicPerson false = false := by
  cases extinct <;> cases publicPerson <;> decide

/-- Public extinction allocation under law/statutes; founders, donors and acquired rights reserved. -/
def publicLawStatutesGovern (publicExtinguished : Bool) (lawOrStatutesProvide : Bool) : Bool :=
  (publicExtinguished && lawOrStatutesProvide)

/-- Sufficient local test: fixing lawOrStatutesProvide = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicLawStatutesGovern_blocked (publicExtinguished : Bool) :
    publicLawStatutesGovern publicExtinguished false = false := by
  cases publicExtinguished <;> decide

/-- Private extinction goods/obligations allocated under own statutes. -/
def privateStatutesGovern (privateExtinguished : Bool) : Bool :=
  privateExtinguished

end CanonLaw.BookI.Canon123
