import Std

namespace CanonLaw.BookI.Canon95

/- Canon 95: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann94-95_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: rules of order; assembly convener need not be ecclesiastical authority. -/
def orderClassification (assemblyOrCelebration : Bool) (regulatesOrganizationAndProcedure : Bool) : Bool :=
  (assemblyOrCelebration && regulatesOrganizationAndProcedure)

/-- Sufficient local test: fixing regulatesOrganizationAndProcedure = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem orderClassification_blocked (assemblyOrCelebration : Bool) :
    orderClassification assemblyOrCelebration false = false := by
  cases assemblyOrCelebration <;> decide

/-- §2: rules bind participants. -/
def orderBinds (participant : Bool) : Bool :=
  participant

/-- §1: scope includes assembly constitution, direction and procedure. -/
def orderProcedureContent (ruleOfOrder : Bool) : Bool :=
  ruleOfOrder

end CanonLaw.BookI.Canon95
