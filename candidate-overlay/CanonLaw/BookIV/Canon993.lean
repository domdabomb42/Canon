import Std

namespace CanonLaw.BookIV.Canon993

/- Canon 993: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Plenary rather than partial classification. -/
def plenaryClassification (allTemporalPunishmentRemitted : Bool) : Bool :=
  allTemporalPunishmentRemitted

/-- Partial remission distinct from plenary. -/
def partialIndulgenceClassification (someTemporalPunishmentRemitted : Bool) (allTemporalPunishmentRemitted : Bool) : Bool :=
  (someTemporalPunishmentRemitted && (!allTemporalPunishmentRemitted))

/-- Sufficient local test: fixing allTemporalPunishmentRemitted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem partialIndulgenceClassification_blocked (someTemporalPunishmentRemitted : Bool) :
    partialIndulgenceClassification someTemporalPunishmentRemitted true = false := by
  cases someTemporalPunishmentRemitted <;> decide

end CanonLaw.BookIV.Canon993
