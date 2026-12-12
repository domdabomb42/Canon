import Std

namespace CanonLaw.BookI.Canon52

/- Canon 52: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Matter/person scope and territorial exception. -/
def forceScope (decidedMatter : Bool) (intendedPerson : Bool) (contraryTerritorialLimit : Bool) (presentInAllowedPlace : Bool) : Bool :=
  (decidedMatter && intendedPerson && ((!contraryTerritorialLimit) || presentInAllowedPlace))

/-- Sufficient local test: fixing intendedPerson = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem forceScope_blocked (decidedMatter : Bool) (contraryTerritorialLimit : Bool) (presentInAllowedPlace : Bool) :
    forceScope decidedMatter false contraryTerritorialLimit presentInAllowedPlace = false := by
  cases decidedMatter <;> cases contraryTerritorialLimit <;> cases presentInAllowedPlace <;> decide

/-- Sufficient local test: fixing decidedMatter = true, intendedPerson = true, presentInAllowedPlace = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem forceScope_sufficient (contraryTerritorialLimit : Bool) :
    forceScope true true contraryTerritorialLimit true = true := by
  cases contraryTerritorialLimit <;> decide

end CanonLaw.BookI.Canon52
