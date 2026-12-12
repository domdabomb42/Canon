import Std

namespace CanonLaw.BookVII.Canon1693

/- Canon 1693: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: default procedural track. -/
def oralSeparationDefault (separationCase : Bool) (ordinaryProcessRequestedByPartyOrPromoter : Bool) : Bool :=
  (separationCase && (!ordinaryProcessRequestedByPartyOrPromoter))

/-- Sufficient local test: fixing ordinaryProcessRequestedByPartyOrPromoter = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oralSeparationDefault_blocked (separationCase : Bool) :
    oralSeparationDefault separationCase true = false := by
  cases separationCase <;> decide

/-- p2: Apply referenced second-grade procedure; cross-reference after 2015 requires interpretation. -/
def separationOrdinaryAppealProcedure (ordinaryProcessUsed : Bool) (appealProposed : Bool) : Bool :=
  (ordinaryProcessUsed && appealProposed)

/-- Sufficient local test: fixing appealProposed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem separationOrdinaryAppealProcedure_blocked (ordinaryProcessUsed : Bool) :
    separationOrdinaryAppealProcedure ordinaryProcessUsed false = false := by
  cases ordinaryProcessUsed <;> decide

end CanonLaw.BookVII.Canon1693
