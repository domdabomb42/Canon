import Std

namespace CanonLaw.BookIV.Canon963

/- Canon 963: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Individual confession before another general absolution. -/
def subsequentIndividualConfessionDuty (generalAbsolutionGraveSins : Bool) (noJustCauseAgainst : Bool) : Bool :=
  (generalAbsolutionGraveSins && noJustCauseAgainst)

/-- Sufficient local test: fixing noJustCauseAgainst = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem subsequentIndividualConfessionDuty_blocked (generalAbsolutionGraveSins : Bool) :
    subsequentIndividualConfessionDuty generalAbsolutionGraveSins false = false := by
  cases generalAbsolutionGraveSins <;> decide

end CanonLaw.BookIV.Canon963
