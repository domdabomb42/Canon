import Std

namespace CanonLaw.BookVII.Canon1451

/- Canon 1451: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: rescind specified acts. -/
def postObjectionRescissionGate (actAfterObjection : Bool) (objectionAccepted : Bool) (partyRequestsWithinTenDays : Bool) : Bool :=
  (actAfterObjection && objectionAccepted && partyRequestsWithinTenDays)

/-- Sufficient local test: fixing partyRequestsWithinTenDays = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem postObjectionRescissionGate_blocked (actAfterObjection : Bool) (objectionAccepted : Bool) :
    postObjectionRescissionGate actAfterObjection objectionAccepted false = false := by
  cases actAfterObjection <;> cases objectionAccepted <;> decide

/-- p1: Prompt decision after required hearing. -/
def objectionPromptDecisionDuty (objectionLodged : Bool) : Bool :=
  objectionLodged

/-- Objection itself does not invalidate prior acts. -/
def priorActValidityFromObjection (actBeforeObjection : Bool) : Bool :=
  actBeforeObjection

end CanonLaw.BookVII.Canon1451
