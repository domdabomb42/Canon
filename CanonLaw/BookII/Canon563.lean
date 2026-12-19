import Std

namespace CanonLaw.BookII.Canon563

/- Canon 563: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Subject to c.682 §2. -/
def rectorRemovalGate (localOrdinary : Bool) (justCause : Bool) (prudentJudgment : Bool)
    (canon682p2Applies : Bool) (canon682p2Preserved : Bool) : Bool :=
  (localOrdinary && justCause && prudentJudgment && (!canon682p2Applies || canon682p2Preserved))

/- Sufficient local test: fixing prudentJudgment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rectorRemovalGate_blocked_for_lack_of_judgment (localOrdinary : Bool) (justCause : Bool)
    (canon682p2Applies : Bool) (canon682p2Preserved : Bool) :
    rectorRemovalGate localOrdinary justCause false canon682p2Applies canon682p2Preserved = false := by
  cases localOrdinary <;> cases justCause <;> cases canon682p2Applies <;>
    cases canon682p2Preserved <;> decide

theorem rectorRemovalGate_blocked_when_canon682p2_not_preserved (localOrdinary : Bool)
    (justCause : Bool) (prudentJudgment : Bool) :
    rectorRemovalGate localOrdinary justCause prudentJudgment true false = false := by
  cases localOrdinary <;> cases justCause <;> cases prudentJudgment <;> decide

end CanonLaw.BookII.Canon563
