import Std

namespace CanonLaw.BookII.Canon501

/- Canon 501: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: consultors substitute. -/
def councilCeases (presbyteralCouncil : Bool) (seeVacant : Bool) : Bool :=
  (presbyteralCouncil && seeVacant)

/-- Sufficient local test: fixing seeVacant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem councilCeases_blocked (presbyteralCouncil : Bool) :
    councilCeases presbyteralCouncil false = false := by
  cases presbyteralCouncil <;> decide

/-- [p1] Renew whole or part within five years under statutes. -/
def presbyteralCouncilRenewalDeadline (yearsSinceRenewal : Nat) : Bool :=
  (decide (yearsSinceRenewal ≥ 5))

/-- [p2] One-year deadline after possession; consultors act during vacancy. -/
def presbyteralCouncilReconstitutionDuty (newBishopPossessed : Bool) (yearElapsed : Bool) : Bool :=
  (newBishopPossessed && yearElapsed)

/-- Sufficient local test: fixing yearElapsed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presbyteralCouncilReconstitutionDuty_blocked (newBishopPossessed : Bool) :
    presbyteralCouncilReconstitutionDuty newBishopPossessed false = false := by
  cases newBishopPossessed <;> decide

/-- [p3] Dissolution after appropriate consultation; reconstitute within year. -/
def presbyteralCouncilDissolutionGate (diocesanBishop : Bool) (failsFunction : Bool) (graveAbuse : Bool) (competentOtherBishopConsulted : Bool) : Bool :=
  (diocesanBishop && (failsFunction || graveAbuse) && competentOtherBishopConsulted)

/-- Sufficient local test: fixing competentOtherBishopConsulted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presbyteralCouncilDissolutionGate_blocked (diocesanBishop : Bool) (failsFunction : Bool) (graveAbuse : Bool) :
    presbyteralCouncilDissolutionGate diocesanBishop failsFunction graveAbuse false = false := by
  cases diocesanBishop <;> cases failsFunction <;> cases graveAbuse <;> decide

/-- Sufficient local test: fixing diocesanBishop = true, graveAbuse = true, competentOtherBishopConsulted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presbyteralCouncilDissolutionGate_sufficient (failsFunction : Bool) :
    presbyteralCouncilDissolutionGate true failsFunction true true = true := by
  cases failsFunction <;> decide

end CanonLaw.BookII.Canon501
