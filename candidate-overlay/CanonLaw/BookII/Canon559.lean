import Std

namespace CanonLaw.BookII.Canon559

/- Canon 559: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Liturgical celebration permission. -/
def rectorCelebrationGate (rector : Bool) (entrustedChurch : Bool) (foundationLawsRespected : Bool) (ordinaryJudgesNoHarm : Bool) : Bool :=
  (rector && entrustedChurch && foundationLawsRespected && ordinaryJudgesNoHarm)

/-- Sufficient local test: fixing ordinaryJudgesNoHarm = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rectorCelebrationGate_blocked (rector : Bool) (entrustedChurch : Bool) (foundationLawsRespected : Bool) :
    rectorCelebrationGate rector entrustedChurch foundationLawsRespected false = false := by
  cases rector <;> cases entrustedChurch <;> cases foundationLawsRespected <;> decide

end CanonLaw.BookII.Canon559
