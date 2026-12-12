import Std

namespace CanonLaw.BookVI.Canon1347

/- Canon 1347: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: necessary warning and time for imposed censure. -/
def censureImpositionValidityGate (priorWarning : Bool) (adequateTimeToPurge : Bool) : Bool :=
  (priorWarning && adequateTimeToPurge)

/-- Sufficient local test: fixing adequateTimeToPurge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem censureImpositionValidityGate_blocked (priorWarning : Bool) :
    censureImpositionValidityGate priorWarning false = false := by
  cases priorWarning <;> decide

/-- Contempt purged; actual harm repair for remission separately under 1361 §4. -/
def contemptPurgedGate (trueRepentance : Bool) (suitableReparation : Bool) (seriousPromiseOfReparation : Bool) : Bool :=
  (trueRepentance && (suitableReparation || seriousPromiseOfReparation))

/-- Sufficient local test: fixing trueRepentance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contemptPurgedGate_blocked (suitableReparation : Bool) (seriousPromiseOfReparation : Bool) :
    contemptPurgedGate false suitableReparation seriousPromiseOfReparation = false := by
  cases suitableReparation <;> cases seriousPromiseOfReparation <;> decide

/-- Sufficient local test: fixing trueRepentance = true, seriousPromiseOfReparation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contemptPurgedGate_sufficient (suitableReparation : Bool) :
    contemptPurgedGate true suitableReparation true = true := by
  cases suitableReparation <;> decide

end CanonLaw.BookVI.Canon1347
