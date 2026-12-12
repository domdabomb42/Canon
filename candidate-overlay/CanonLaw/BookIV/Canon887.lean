import Std

namespace CanonLaw.BookIV.Canon887

/- Canon 887: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Territorial validity limitation, with canon 883 item 3 exception; faculty required separately. -/
def externalPriestValidityGate (priest : Bool) (outsideAssignedTerritory : Bool) (dangerOfDeath : Bool) : Bool :=
  (priest && ((!outsideAssignedTerritory) || dangerOfDeath))

/-- Sufficient local test: fixing priest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem externalPriestValidityGate_blocked (outsideAssignedTerritory : Bool) (dangerOfDeath : Bool) :
    externalPriestValidityGate false outsideAssignedTerritory dangerOfDeath = false := by
  cases outsideAssignedTerritory <;> cases dangerOfDeath <;> decide

/-- Sufficient local test: fixing priest = true, dangerOfDeath = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem externalPriestValidityGate_sufficient (outsideAssignedTerritory : Bool) :
    externalPriestValidityGate true outsideAssignedTerritory true = true := by
  cases outsideAssignedTerritory <;> decide

end CanonLaw.BookIV.Canon887
