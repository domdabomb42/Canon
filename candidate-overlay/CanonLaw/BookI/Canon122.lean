import Std

namespace CanonLaw.BookI.Canon122

/- Canon 122: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty of equitable allocation respecting protected interests; no numerical allocation formula. -/
def divisionDuty (publicPerson : Bool) (dividedIntoQualifyingEntities : Bool) (competentAuthority : Bool) : Bool :=
  (publicPerson && dividedIntoQualifyingEntities && competentAuthority)

/-- Sufficient local test: fixing competentAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem divisionDuty_blocked (publicPerson : Bool) (dividedIntoQualifyingEntities : Bool) :
    divisionDuty publicPerson dividedIntoQualifyingEntities false = false := by
  cases publicPerson <;> cases dividedIntoQualifyingEntities <;> decide

/-- n.1: equitable proportional division of divisible goods, rights, debts and burdens after circumstances/needs. -/
def divisibleAllocationDuty (qualifyingPublicDivision : Bool) (commonDivisiblePatrimony : Bool) : Bool :=
  (qualifyingPublicDivision && commonDivisiblePatrimony)

/-- Sufficient local test: fixing commonDivisiblePatrimony = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem divisibleAllocationDuty_blocked (qualifyingPublicDivision : Bool) :
    divisibleAllocationDuty qualifyingPublicDivision false = false := by
  cases qualifyingPublicDivision <;> decide

/-- n.2: use/usufruct and associated burdens allocated proportionately in equity. -/
def indivisibleUseAllocationDuty (qualifyingPublicDivision : Bool) (commonIndivisibleGoods : Bool) : Bool :=
  (qualifyingPublicDivision && commonIndivisibleGoods)

/-- Sufficient local test: fixing commonIndivisibleGoods = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem indivisibleUseAllocationDuty_blocked (qualifyingPublicDivision : Bool) :
    indivisibleUseAllocationDuty qualifyingPublicDivision false = false := by
  cases qualifyingPublicDivision <;> decide

end CanonLaw.BookI.Canon122
