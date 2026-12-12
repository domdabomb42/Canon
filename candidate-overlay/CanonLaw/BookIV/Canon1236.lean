import Std

namespace CanonLaw.BookIV.Canon1236

/- Canon 1236: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: movable altar material. -/
def movableAltarMaterialGate (solidMaterial : Bool) (suitableForLiturgy : Bool) : Bool :=
  (solidMaterial && suitableForLiturgy)

/-- Sufficient local test: fixing suitableForLiturgy = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem movableAltarMaterialGate_blocked (solidMaterial : Bool) :
    movableAltarMaterialGate solidMaterial false = false := by
  cases solidMaterial <;> decide

/-- p1: Fixed altar table requirement; support material separate. -/
def fixedAltarMaterialGate (singleNaturalStone : Bool) (worthySolidAlternativeApprovedByConference : Bool) : Bool :=
  (singleNaturalStone || worthySolidAlternativeApprovedByConference)

/-- Sufficient local test: fixing worthySolidAlternativeApprovedByConference = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fixedAltarMaterialGate_sufficient (singleNaturalStone : Bool) :
    fixedAltarMaterialGate singleNaturalStone true = true := by
  cases singleNaturalStone <;> decide

end CanonLaw.BookIV.Canon1236
