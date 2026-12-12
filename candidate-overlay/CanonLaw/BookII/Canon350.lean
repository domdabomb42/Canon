import Std

namespace CanonLaw.BookII.Canon350

/- Canon 350: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §5: transfer to presbyteral order. -/
def diaconalTransferGate (cardinalDeacon : Bool) (yearsInOrder : Nat) (consistoryChoice : Bool) (papalApproval : Bool) (priorityObserved : Bool) : Bool :=
  (cardinalDeacon && (decide (yearsInOrder ≥ 10)) && consistoryChoice && papalApproval && priorityObserved)

/-- [p1] Canonical text classification; special papal derogations may govern other members. -/
def episcopalCardinalOrderRoute (cardinal : Bool) (suburbicarianTitle : Bool) (easternPatriarch : Bool) : Bool :=
  (cardinal && (suburbicarianTitle || easternPatriarch))

/-- Sufficient local test: fixing cardinal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem episcopalCardinalOrderRoute_blocked (suburbicarianTitle : Bool) (easternPatriarch : Bool) :
    episcopalCardinalOrderRoute false suburbicarianTitle easternPatriarch = false := by
  cases suburbicarianTitle <;> cases easternPatriarch <;> decide

/-- Sufficient local test: fixing cardinal = true, easternPatriarch = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem episcopalCardinalOrderRoute_sufficient (suburbicarianTitle : Bool) :
    episcopalCardinalOrderRoute true suburbicarianTitle true = true := by
  cases suburbicarianTitle <;> decide

/-- [p2] Own Roman title or diaconia assigned by pope. -/
def romanTitleAssignmentDuty (presbyteralOrDiaconalCardinal : Bool) : Bool :=
  presbyteralOrDiaconalCardinal

/-- [p3] Own patriarchal see as title. -/
def patriarchalTitleRoute (easternPatriarchCardinal : Bool) : Bool :=
  easternPatriarchCardinal

/-- [p4] Ostia in addition to prior title. -/
def deanOstiaAdditionalTitle (cardinalDean : Bool) : Bool :=
  cardinalDean

/-- [p5] Transfer of title or diaconia distinct from change of order. -/
def sameOrderTransferGate (presbyteralOrDiaconalCardinal : Bool) (consistoryChoice : Bool) (papalApproval : Bool) (priorityObserved : Bool) : Bool :=
  (presbyteralOrDiaconalCardinal && consistoryChoice && papalApproval && priorityObserved)

/-- Sufficient local test: fixing priorityObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sameOrderTransferGate_blocked (presbyteralOrDiaconalCardinal : Bool) (consistoryChoice : Bool) (papalApproval : Bool) :
    sameOrderTransferGate presbyteralOrDiaconalCardinal consistoryChoice papalApproval false = false := by
  cases presbyteralOrDiaconalCardinal <;> cases consistoryChoice <;> cases papalApproval <;> decide

/-- [p6] Precedence over cardinals raised to presbyteral order after original promotion; ordering date supplied. -/
def transferredPresbyteralPrecedence (diaconalCardinalTransferred : Bool) (earlierPromotionDate : Bool) : Bool :=
  (diaconalCardinalTransferred && earlierPromotionDate)

/-- Sufficient local test: fixing earlierPromotionDate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transferredPresbyteralPrecedence_blocked (diaconalCardinalTransferred : Bool) :
    transferredPresbyteralPrecedence diaconalCardinalTransferred false = false := by
  cases diaconalCardinalTransferred <;> decide

end CanonLaw.BookII.Canon350
