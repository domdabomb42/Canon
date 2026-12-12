import Std

namespace CanonLaw.BookVI.Canon1346

/- Canon 1346: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: judge may moderate equitably. -/
def multiplePenaltyModerationGate (multipleOffences : Bool) (aggregateExcessive : Bool) : Bool :=
  (multipleOffences && aggregateExcessive)

/-- Sufficient local test: fixing aggregateExcessive = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem multiplePenaltyModerationGate_blocked (multipleOffences : Bool) :
    multiplePenaltyModerationGate multipleOffences false = false := by
  cases multipleOffences <;> decide

/-- Ordinarily each offence has penalty; §2 moderation exception. -/
def ordinarySeparatePenaltyRule (multipleOffences : Bool) : Bool :=
  multipleOffences

end CanonLaw.BookVI.Canon1346
