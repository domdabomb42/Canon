import Std

namespace CanonLaw.BookVII.Canon1674

/- Canon 1674: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: standing to challenge marriage. -/
def challengeStanding (spouse : Bool) (promoter : Bool) (publicNullity : Bool) (convalidationImpossibleOrInexpedient : Bool) : Bool :=
  (spouse || (promoter && publicNullity && convalidationImpossibleOrInexpedient))

/-- Sufficient local test: fixing spouse = false, convalidationImpossibleOrInexpedient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem challengeStanding_blocked (promoter : Bool) (publicNullity : Bool) :
    challengeStanding false promoter publicNullity false = false := by
  cases promoter <;> cases publicNullity <;> decide

/-- Sufficient local test: fixing spouse = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem challengeStanding_sufficient (promoter : Bool) (publicNullity : Bool) (convalidationImpossibleOrInexpedient : Bool) :
    challengeStanding true promoter publicNullity convalidationImpossibleOrInexpedient = true := by
  cases promoter <;> cases publicNullity <;> cases convalidationImpossibleOrInexpedient <;> decide

/-- §2: exception for prejudicial validity question. -/
def postDeathChallengeBar (notChallengedDuringLives : Bool) (spouseDead : Bool) (prejudicialToOtherControversy : Bool) : Bool :=
  (notChallengedDuringLives && spouseDead && (!prejudicialToOtherControversy))

/-- Sufficient local test: fixing prejudicialToOtherControversy = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem postDeathChallengeBar_blocked (notChallengedDuringLives : Bool) (spouseDead : Bool) :
    postDeathChallengeBar notChallengedDuringLives spouseDead true = false := by
  cases notChallengedDuringLives <;> cases spouseDead <;> decide

/-- §1 n.2 as amended 2015: distinct from spouses' standing. -/
def promoterMarriageChallengeGate (promoterOfJustice : Bool) (publicNullity : Bool) (convalidationNotPossibleOrExpedient : Bool) : Bool :=
  (promoterOfJustice && publicNullity && convalidationNotPossibleOrExpedient)

/-- Sufficient local test: fixing convalidationNotPossibleOrExpedient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem promoterMarriageChallengeGate_blocked (promoterOfJustice : Bool) (publicNullity : Bool) :
    promoterMarriageChallengeGate promoterOfJustice publicNullity false = false := by
  cases promoterOfJustice <;> cases publicNullity <;> decide

/-- §2: exception for prejudicial validity question in other litigation. -/
def postDeathNewChallengeBar (notChallengedWhileBothAlive : Bool) (spouseDied : Bool) (validityPrejudicialToOtherControversy : Bool) : Bool :=
  (notChallengedWhileBothAlive && spouseDied && (!validityPrejudicialToOtherControversy))

/-- Sufficient local test: fixing validityPrejudicialToOtherControversy = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem postDeathNewChallengeBar_blocked (notChallengedWhileBothAlive : Bool) (spouseDied : Bool) :
    postDeathNewChallengeBar notChallengedWhileBothAlive spouseDied true = false := by
  cases notChallengedWhileBothAlive <;> cases spouseDied <;> decide

/-- §3: c.1518 applicable, not automatic termination. -/
def pendingDeathProcedure (spouseDied : Bool) (casePending : Bool) : Bool :=
  (spouseDied && casePending)

/-- Sufficient local test: fixing casePending = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pendingDeathProcedure_blocked (spouseDied : Bool) :
    pendingDeathProcedure spouseDied false = false := by
  cases spouseDied <;> decide

end CanonLaw.BookVII.Canon1674
