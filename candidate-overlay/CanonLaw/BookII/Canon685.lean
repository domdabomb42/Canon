import Std

namespace CanonLaw.BookII.Canon685

/- Canon 685: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: old vows remain despite suspension of rights and duties. -/
def priorRightsSuspended (transferProbation : Bool) (newProfession : Bool) : Bool :=
  (transferProbation && (!newProfession))

/-- Sufficient local test: fixing newProfession = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priorRightsSuspended_blocked (transferProbation : Bool) :
    priorRightsSuspended transferProbation true = false := by
  cases transferProbation <;> decide

/-- [p2] New incorporation and prior vows/rights/obligations cease. -/
def newProfessionPriorBondCessation (professionInNewInstitute : Bool) : Bool :=
  professionInNewInstitute

end CanonLaw.BookII.Canon685
