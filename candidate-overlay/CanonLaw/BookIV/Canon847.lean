import Std

namespace CanonLaw.BookIV.Canon847

/- Canon 847: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: source of holy oils, without prejudice to express exceptions. -/
def oilBlessingGate (bishopBlessedOrConsecrated : Bool) : Bool :=
  bishopBlessedOrConsecrated

/-- §1: necessity exception to old oil restriction. -/
def oldOilUseBar (oilRequired : Bool) (oldOil : Bool) (necessity : Bool) : Bool :=
  (oilRequired && oldOil && (!necessity))

/-- Sufficient local test: fixing necessity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oldOilUseBar_blocked (oilRequired : Bool) (oldOil : Bool) :
    oldOilUseBar oilRequired oldOil true = false := by
  cases oilRequired <;> cases oldOil <;> decide

/-- §2: procure from own bishop and carefully preserve. -/
def pastorOilCustodyDuty (pastor : Bool) (oilsForParish : Bool) : Bool :=
  (pastor && oilsForParish)

/-- Sufficient local test: fixing oilsForParish = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastorOilCustodyDuty_blocked (pastor : Bool) :
    pastorOilCustodyDuty pastor false = false := by
  cases pastor <;> decide

end CanonLaw.BookIV.Canon847
