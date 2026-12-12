import Std

namespace CanonLaw.BookII.Canon468

/- Canon 468: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: statutory interruption. -/
def synodInterrupted (synodUnderway : Bool) (seeVacantOrImpeded : Bool) (successorDecision : Bool) : Bool :=
  (synodUnderway && seeVacantOrImpeded && (!successorDecision))

/-- Sufficient local test: fixing successorDecision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem synodInterrupted_blocked (synodUnderway : Bool) (seeVacantOrImpeded : Bool) :
    synodInterrupted synodUnderway seeVacantOrImpeded true = false := by
  cases synodUnderway <;> cases seeVacantOrImpeded <;> decide

/-- [p1] Distinct from automatic interruption. -/
def synodSuspensionDissolutionPower (diocesanBishop : Bool) (prudentJudgment : Bool) : Bool :=
  (diocesanBishop && prudentJudgment)

/-- Sufficient local test: fixing prudentJudgment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem synodSuspensionDissolutionPower_blocked (diocesanBishop : Bool) :
    synodSuspensionDissolutionPower diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon468
