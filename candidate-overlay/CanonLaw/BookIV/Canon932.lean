import Std

namespace CanonLaw.BookIV.Canon932

/- Canon 932: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: outside sacred place in necessity at decent location. -/
def outsideSacredPlaceGate (necessity : Bool) (decentPlace : Bool) : Bool :=
  (necessity && decentPlace)

/-- Sufficient local test: fixing decentPlace = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem outsideSacredPlaceGate_blocked (necessity : Bool) :
    outsideSacredPlaceGate necessity false = false := by
  cases necessity <;> decide

/-- p2: Local conditions for table in place of altar. -/
def outsideSacredPlaceTableGate (outsideSacredPlace : Bool) (suitableTable : Bool) (cloth : Bool) (corporal : Bool) : Bool :=
  (outsideSacredPlace && suitableTable && cloth && corporal)

/-- Sufficient local test: fixing corporal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem outsideSacredPlaceTableGate_blocked (outsideSacredPlace : Bool) (suitableTable : Bool) (cloth : Bool) :
    outsideSacredPlaceTableGate outsideSacredPlace suitableTable cloth false = false := by
  cases outsideSacredPlace <;> cases suitableTable <;> cases cloth <;> decide

/-- Ordinary place and necessity exception. -/
def celebrationPlacePrescription (sacredPlace : Bool) (necessity : Bool) (decentPlace : Bool) : Bool :=
  (sacredPlace || (necessity && decentPlace))

/-- Sufficient local test: fixing sacredPlace = false, decentPlace = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem celebrationPlacePrescription_blocked (necessity : Bool) :
    celebrationPlacePrescription false necessity false = false := by
  cases necessity <;> decide

/-- Sufficient local test: fixing sacredPlace = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem celebrationPlacePrescription_sufficient (necessity : Bool) (decentPlace : Bool) :
    celebrationPlacePrescription true necessity decentPlace = true := by
  cases necessity <;> cases decentPlace <;> decide

end CanonLaw.BookIV.Canon932
