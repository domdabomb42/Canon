import Std

namespace CanonLaw.BookVII.Canon1675

/- Canon 1675: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Prior to acceptance judge must ascertain breakdown. -/
def caseAcceptanceGate (irreparableMarriageFailure : Bool) (knownToJudge : Bool) : Bool :=
  (irreparableMarriageFailure && knownToJudge)

/- Sufficient local test: fixing knownToJudge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem caseAcceptanceGate_blocked (irreparableMarriageFailure : Bool) :
    caseAcceptanceGate irreparableMarriageFailure false = false := by
  cases irreparableMarriageFailure <;> decide

/-- Original 1983 §1: the post-mortem bar and its prejudicial-controversy exception. -/
structure OriginalPostMortemChallengeByCanon1675 where
  noChallengeWhileBothSpousesLived : Bool
  challengeAfterDeath : Bool
  validityPrejudicialToAnotherControversy : Bool

def OriginalChallengeBarredByCanon1675p1 (c : OriginalPostMortemChallengeByCanon1675) : Prop :=
  c.noChallengeWhileBothSpousesLived = true /\
    c.challengeAfterDeath = true /\
    c.validityPrejudicialToAnotherControversy = false

theorem canon1675p1_1983_postmortem_challenge_bar_requires_all_three_conditions
    (c : OriginalPostMortemChallengeByCanon1675) :
    OriginalChallengeBarredByCanon1675p1 c ↔
      (c.noChallengeWhileBothSpousesLived = true /\
       c.challengeAfterDeath = true /\
       c.validityPrejudicialToAnotherControversy = false) := by
  rfl

/-- Original 1983 §2 sends a pending case to the referenced c.1518 procedure. -/
structure OriginalPendingDeathByCanon1675 where
  spouseDiesWhileCasePending : Bool
  canon1518ProcedureApplied : Bool

def OriginalCanon1675p2Rule (c : OriginalPendingDeathByCanon1675) : Prop :=
  c.spouseDiesWhileCasePending = true → c.canon1518ProcedureApplied = true

theorem canon1675p2_1983_pending_case_death_routes_to_canon1518
    (c : OriginalPendingDeathByCanon1675)
    (rule : OriginalCanon1675p2Rule c)
    (pendingDeath : c.spouseDiesWhileCasePending = true) :
    c.canon1518ProcedureApplied = true := rule pendingDeath

end CanonLaw.BookVII.Canon1675
