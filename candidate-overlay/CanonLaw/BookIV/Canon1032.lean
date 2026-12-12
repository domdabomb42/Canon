import Std

namespace CanonLaw.BookIV.Canon1032

/- Canon 1032: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: fifth year completion. -/
def transitionalDiaconateStudyGate (completedYears : Nat) : Bool :=
  (decide (completedYears ≥ 5))

/-- p2: Prior to priestly ordination. -/
def diaconalPastoralPeriodGate (studiesComplete : Bool) (suitablePastoralPeriodAsFixed : Bool) : Bool :=
  (studiesComplete && suitablePastoralPeriodAsFixed)

/-- Sufficient local test: fixing suitablePastoralPeriodAsFixed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diaconalPastoralPeriodGate_blocked (studiesComplete : Bool) :
    diaconalPastoralPeriodGate studiesComplete false = false := by
  cases studiesComplete <;> decide

/-- p3: Required formation before ordination. -/
def permanentDeaconFormationGate (permanentDeaconCandidate : Bool) (formationComplete : Bool) : Bool :=
  (permanentDeaconCandidate && formationComplete)

/-- Sufficient local test: fixing formationComplete = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem permanentDeaconFormationGate_blocked (permanentDeaconCandidate : Bool) :
    permanentDeaconFormationGate permanentDeaconCandidate false = false := by
  cases permanentDeaconCandidate <;> decide

end CanonLaw.BookIV.Canon1032
