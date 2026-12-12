import Std

namespace CanonLaw.BookVII.Canon1598

/- Canon 1598: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: exceptional nondisclosure preserving defense. -/
def restrictedActDisclosureGate (publicGoodCase : Bool) (mostGraveDanger : Bool) (defenseRightIntact : Bool) : Bool :=
  (publicGoodCase && mostGraveDanger && defenseRightIntact)

/-- Sufficient local test: fixing defenseRightIntact = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem restrictedActDisclosureGate_blocked (publicGoodCase : Bool) (mostGraveDanger : Bool) :
    restrictedActDisclosureGate publicGoodCase mostGraveDanger false = false := by
  cases publicGoodCase <;> cases mostGraveDanger <;> decide

/-- p2: May propose additional proof; republication if judge finds necessary. -/
def supplementalProofProposalRight (proofsToComplete : Bool) (party : Bool) : Bool :=
  (proofsToComplete && party)

/-- Sufficient local test: fixing party = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem supplementalProofProposalRight_blocked (proofsToComplete : Bool) :
    supplementalProofProposalRight proofsToComplete false = false := by
  cases proofsToComplete <;> decide

/-- Ordinary disclosure under nullity sanction; limited exception by decree. -/
def actDisclosureDuty (proofsCollected : Bool) (unknownAct : Bool) (publicGoodCase : Bool) (mostGraveDanger : Bool) (defenseRightIntact : Bool) (judicialRestriction : Bool) : Bool :=
  (proofsCollected && unknownAct && (!(publicGoodCase && mostGraveDanger && defenseRightIntact && judicialRestriction)))

/-- Sufficient local test: fixing unknownAct = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem actDisclosureDuty_blocked (proofsCollected : Bool) (publicGoodCase : Bool) (mostGraveDanger : Bool) (defenseRightIntact : Bool) (judicialRestriction : Bool) :
    actDisclosureDuty proofsCollected false publicGoodCase mostGraveDanger defenseRightIntact judicialRestriction = false := by
  cases proofsCollected <;> cases publicGoodCase <;> cases mostGraveDanger <;> cases defenseRightIntact <;> cases judicialRestriction <;> decide

/-- Sufficient local test: fixing proofsCollected = true, unknownAct = true, judicialRestriction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem actDisclosureDuty_sufficient (publicGoodCase : Bool) (mostGraveDanger : Bool) (defenseRightIntact : Bool) :
    actDisclosureDuty true true publicGoodCase mostGraveDanger defenseRightIntact false = true := by
  cases publicGoodCase <;> cases mostGraveDanger <;> cases defenseRightIntact <;> decide

/-- Copy discretionary, restricted-act exception remains. -/
def advocateCopyPermission (advocateRequestsCopy : Bool) : Bool :=
  advocateRequestsCopy

end CanonLaw.BookVII.Canon1598
