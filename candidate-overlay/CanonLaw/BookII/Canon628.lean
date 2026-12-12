import Std

namespace CanonLaw.BookII.Canon628

/- Canon 628: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: local visitation category; territorial context supplied. -/
def bishopVisitationGate (autonomousMonastery615 : Bool) (diocesanRightHouse : Bool) (withinDiocese : Bool) : Bool :=
  (autonomousMonastery615 || (diocesanRightHouse && withinDiocese))

/-- Sufficient local test: fixing autonomousMonastery615 = false, withinDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopVisitationGate_blocked (diocesanRightHouse : Bool) :
    bishopVisitationGate false diocesanRightHouse false = false := by
  cases diocesanRightHouse <;> decide

/-- Sufficient local test: fixing autonomousMonastery615 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopVisitationGate_sufficient (diocesanRightHouse : Bool) (withinDiocese : Bool) :
    bishopVisitationGate true diocesanRightHouse withinDiocese = true := by
  cases diocesanRightHouse <;> cases withinDiocese <;> decide

/-- [p1] Visit houses and members at required times. -/
def internalVisitationDuty (designatedSuperior : Bool) (visitationDueUnderProperLaw : Bool) : Bool :=
  (designatedSuperior && visitationDueUnderProperLaw)

/-- Sufficient local test: fixing visitationDueUnderProperLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem internalVisitationDuty_blocked (designatedSuperior : Bool) :
    internalVisitationDuty designatedSuperior false = false := by
  cases designatedSuperior <;> decide

/-- [p2i1] Visitation includes discipline. -/
def autonomousMonasteryBishopVisitation (diocesanBishop : Bool) (autonomousMonastery615 : Bool) (withinTerritory : Bool) : Bool :=
  (diocesanBishop && autonomousMonastery615 && withinTerritory)

/-- Sufficient local test: fixing withinTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem autonomousMonasteryBishopVisitation_blocked (diocesanBishop : Bool) (autonomousMonastery615 : Bool) :
    autonomousMonasteryBishopVisitation diocesanBishop autonomousMonastery615 false = false := by
  cases diocesanBishop <;> cases autonomousMonastery615 <;> decide

/-- [p2i2] Visitation includes discipline. -/
def diocesanRightHouseBishopVisitation (diocesanBishop : Bool) (diocesanRightHouse : Bool) (withinTerritory : Bool) : Bool :=
  (diocesanBishop && diocesanRightHouse && withinTerritory)

/-- Sufficient local test: fixing withinTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanRightHouseBishopVisitation_blocked (diocesanBishop : Bool) (diocesanRightHouse : Bool) :
    diocesanRightHouseBishopVisitation diocesanBishop diocesanRightHouse false = false := by
  cases diocesanBishop <;> cases diocesanRightHouse <;> decide

/-- [p3] Truthful response in charity; obstruction prohibited. -/
def visitationTruthDuty (member : Bool) (legitimateVisitorQuestion : Bool) : Bool :=
  (member && legitimateVisitorQuestion)

/-- Sufficient local test: fixing legitimateVisitorQuestion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem visitationTruthDuty_blocked (member : Bool) :
    visitationTruthDuty member false = false := by
  cases member <;> decide

/-- [p3] Independent prohibition. -/
def visitationObstructionBar (impedesLegitimateVisitation : Bool) : Bool :=
  impedesLegitimateVisitation

end CanonLaw.BookII.Canon628
