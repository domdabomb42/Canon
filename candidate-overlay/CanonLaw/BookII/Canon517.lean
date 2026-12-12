import Std

namespace CanonLaw.BookII.Canon517

/- Canon 517: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: participation not office of pastor. -/
def nonPriestParticipationGate (priestShortage : Bool) (bishopDecision : Bool) (directingPriestWithFaculties : Bool) : Bool :=
  (priestShortage && bishopDecision && directingPriestWithFaculties)

/-- Sufficient local test: fixing directingPriestWithFaculties = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonPriestParticipationGate_blocked (priestShortage : Bool) (bishopDecision : Bool) :
    nonPriestParticipationGate priestShortage bishopDecision false = false := by
  cases priestShortage <;> cases bishopDecision <;> decide

/-- [p1] One moderator directs and answers to bishop; not multiple independent pastors. -/
def jointPriestPastoralCareGate (circumstancesRequire : Bool) (priestsInSolidum : Bool) (moderatorDesignated : Bool) : Bool :=
  (circumstancesRequire && priestsInSolidum && moderatorDesignated)

/-- Sufficient local test: fixing moderatorDesignated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem jointPriestPastoralCareGate_blocked (circumstancesRequire : Bool) (priestsInSolidum : Bool) :
    jointPriestPastoralCareGate circumstancesRequire priestsInSolidum false = false := by
  cases circumstancesRequire <;> cases priestsInSolidum <;> decide

end CanonLaw.BookII.Canon517
