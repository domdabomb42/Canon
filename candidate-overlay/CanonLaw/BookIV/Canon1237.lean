import Std

namespace CanonLaw.BookIV.Canon1237

/- Canon 1237: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: fixed altar requires dedication, movable may be blessed. -/
def altarDedicationGate (fixedAltar : Bool) (dedicated : Bool) (blessed : Bool) : Bool :=
  (dedicated || ((!fixedAltar) && blessed))

/-- Sufficient local test: fixing dedicated = false, blessed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem altarDedicationGate_blocked (fixedAltar : Bool) :
    altarDedicationGate fixedAltar false false = false := by
  cases fixedAltar <;> decide

/-- Sufficient local test: fixing dedicated = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem altarDedicationGate_sufficient (fixedAltar : Bool) (blessed : Bool) :
    altarDedicationGate fixedAltar true blessed = true := by
  cases fixedAltar <;> cases blessed <;> decide

/-- p2: Preserve tradition subject to liturgical norms. -/
def fixedAltarRelicsTraditionDuty (fixedAltar : Bool) : Bool :=
  fixedAltar

end CanonLaw.BookIV.Canon1237
