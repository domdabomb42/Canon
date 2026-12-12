import Std

namespace CanonLaw.BookII.Canon285

/- Canon 285: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: civil public-power office barred, subject to c.288. -/
def civilOfficeBar (cleric : Bool) (exerciseCivilPower : Bool) (applicableUnder288 : Bool) : Bool :=
  (cleric && exerciseCivilPower && applicableUnder288)

/-- Sufficient local test: fixing applicableUnder288 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilOfficeBar_blocked (cleric : Bool) (exerciseCivilPower : Bool) :
    civilOfficeBar cleric exerciseCivilPower false = false := by
  cases cleric <;> cases exerciseCivilPower <;> decide

/-- [p1] Particular law classification. -/
def unbecomingConductBar (cleric : Bool) (conductUnbecoming : Bool) : Bool :=
  (cleric && conductUnbecoming)

/-- Sufficient local test: fixing conductUnbecoming = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unbecomingConductBar_blocked (cleric : Bool) :
    unbecomingConductBar cleric false = false := by
  cases cleric <;> decide

/-- [p2] Avoidance not identical to §1. -/
def foreignConductAvoidanceDuty (cleric : Bool) (conductForeignToState : Bool) : Bool :=
  (cleric && conductForeignToState)

/-- Sufficient local test: fixing conductForeignToState = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem foreignConductAvoidanceDuty_blocked (cleric : Bool) :
    foreignConductAvoidanceDuty cleric false = false := by
  cases cleric <;> decide

/-- [p4] Subject to c.288. -/
def layGoodsManagementBar (cleric : Bool) (managedLayGoodsOrAccountableSecularOffice : Bool) (ordinaryPermission : Bool) : Bool :=
  (cleric && managedLayGoodsOrAccountableSecularOffice && (!ordinaryPermission))

/-- Sufficient local test: fixing ordinaryPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layGoodsManagementBar_blocked (cleric : Bool) (managedLayGoodsOrAccountableSecularOffice : Bool) :
    layGoodsManagementBar cleric managedLayGoodsOrAccountableSecularOffice true = false := by
  cases cleric <;> cases managedLayGoodsOrAccountableSecularOffice <;> decide

/-- [p4] Consultation, not same as permission; c.288 applies. -/
def suretyBar (cleric : Bool) (givesSurety : Bool) (ordinaryConsulted : Bool) : Bool :=
  (cleric && givesSurety && (!ordinaryConsulted))

/-- Sufficient local test: fixing ordinaryConsulted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem suretyBar_blocked (cleric : Bool) (givesSurety : Bool) :
    suretyBar cleric givesSurety true = false := by
  cases cleric <;> cases givesSurety <;> decide

/-- [p4] Separate rule, c.288 applies. -/
def demandNoteAvoidanceDuty (cleric : Bool) (signsDemandPromissoryNote : Bool) : Bool :=
  (cleric && signsDemandPromissoryNote)

/-- Sufficient local test: fixing signsDemandPromissoryNote = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem demandNoteAvoidanceDuty_blocked (cleric : Bool) :
    demandNoteAvoidanceDuty cleric false = false := by
  cases cleric <;> decide

end CanonLaw.BookII.Canon285
