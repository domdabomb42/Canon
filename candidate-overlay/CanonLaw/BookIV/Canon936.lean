import Std

namespace CanonLaw.BookIV.Canon936

/- Canon 936: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Reservation elsewhere in religious house subject to permission. -/
def otherOratoryGate (justCause : Bool) (ordinaryPermission : Bool) : Bool :=
  (justCause && ordinaryPermission)

/-- Sufficient local test: fixing ordinaryPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherOratoryGate_blocked (justCause : Bool) :
    otherOratoryGate justCause false = false := by
  cases justCause <;> decide

/-- Default and exception limited to same house. -/
def religiousHouseReservationPlaceGate (attachedChurchOrPrincipalOratory : Bool) (otherOratorySameHouse : Bool) (justCause : Bool) (ordinaryPermission : Bool) : Bool :=
  (attachedChurchOrPrincipalOratory || (otherOratorySameHouse && justCause && ordinaryPermission))

/-- Sufficient local test: fixing attachedChurchOrPrincipalOratory = false, ordinaryPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousHouseReservationPlaceGate_blocked (otherOratorySameHouse : Bool) (justCause : Bool) :
    religiousHouseReservationPlaceGate false otherOratorySameHouse justCause false = false := by
  cases otherOratorySameHouse <;> cases justCause <;> decide

/-- Sufficient local test: fixing attachedChurchOrPrincipalOratory = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousHouseReservationPlaceGate_sufficient (otherOratorySameHouse : Bool) (justCause : Bool) (ordinaryPermission : Bool) :
    religiousHouseReservationPlaceGate true otherOratorySameHouse justCause ordinaryPermission = true := by
  cases otherOratorySameHouse <;> cases justCause <;> cases ordinaryPermission <;> decide

end CanonLaw.BookIV.Canon936
