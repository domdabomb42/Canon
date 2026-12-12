import Std

namespace CanonLaw.BookIV.Canon925

/- Canon 925: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Wine alone in necessity. -/
def wineOnlyException (necessity : Bool) : Bool :=
  necessity

/-- Local permitted species, not complete admission decision. -/
def communionSpeciesPermission (breadAlone : Bool) (bothSpecies : Bool) (liturgicalNormsObserved : Bool) (wineAlone : Bool) (necessity : Bool) : Bool :=
  (breadAlone || (bothSpecies && liturgicalNormsObserved) || (wineAlone && necessity))

/-- Sufficient local test: fixing breadAlone = false, liturgicalNormsObserved = false, necessity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem communionSpeciesPermission_blocked (bothSpecies : Bool) (wineAlone : Bool) :
    communionSpeciesPermission false bothSpecies false wineAlone false = false := by
  cases bothSpecies <;> cases wineAlone <;> decide

/-- Sufficient local test: fixing breadAlone = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem communionSpeciesPermission_sufficient (bothSpecies : Bool) (liturgicalNormsObserved : Bool) (wineAlone : Bool) (necessity : Bool) :
    communionSpeciesPermission true bothSpecies liturgicalNormsObserved wineAlone necessity = true := by
  cases bothSpecies <;> cases liturgicalNormsObserved <;> cases wineAlone <;> cases necessity <;> decide

end CanonLaw.BookIV.Canon925
