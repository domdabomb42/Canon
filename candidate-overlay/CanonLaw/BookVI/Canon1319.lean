import Std

namespace CanonLaw.BookVI.Canon1319

/- Canon 1319: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: precept cannot threaten perpetual expiatory penalty. -/
def perpetualPenaltyPreceptBar (penalPrecept : Bool) (perpetualExpiatoryPenalty : Bool) : Bool :=
  (penalPrecept && perpetualExpiatoryPenalty)

/-- Sufficient local test: fixing perpetualExpiatoryPenalty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem perpetualPenaltyPreceptBar_blocked (penalPrecept : Bool) :
    perpetualPenaltyPreceptBar penalPrecept false = false := by
  cases penalPrecept <;> decide

/-- Threatened penalty must be determined and not perpetual expiatory. -/
def penalPreceptCompetenceGate (canImposeExternalForumPrecept : Bool) (determinatePenalty : Bool) (perpetualExpiatory : Bool) : Bool :=
  (canImposeExternalForumPrecept && determinatePenalty && (!perpetualExpiatory))

/-- Sufficient local test: fixing perpetualExpiatory = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penalPreceptCompetenceGate_blocked (canImposeExternalForumPrecept : Bool) (determinatePenalty : Bool) :
    penalPreceptCompetenceGate canImposeExternalForumPrecept determinatePenalty true = false := by
  cases canImposeExternalForumPrecept <;> cases determinatePenalty <;> decide

/-- Careful deliberation and application of cc.1317–1318. -/
def penalPreceptConsiderationDuty (proposedPenalPrecept : Bool) : Bool :=
  proposedPenalPrecept

end CanonLaw.BookVI.Canon1319
