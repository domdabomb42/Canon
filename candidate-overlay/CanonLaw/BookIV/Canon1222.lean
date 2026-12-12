import Std

namespace CanonLaw.BookIV.Canon1222

/- Canon 1222: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: diocesan bishop relegation route, distinct from irreparable church. -/
def graveCauseRelegationGate (graveCause : Bool) (presbyteralCouncilHeard : Bool) (rightsHoldersConsent : Bool) (noHarmToSouls : Bool) (notSordidUse : Bool) : Bool :=
  (graveCause && presbyteralCouncilHeard && rightsHoldersConsent && noHarmToSouls && notSordidUse)

/-- Sufficient local test: fixing notSordidUse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem graveCauseRelegationGate_blocked (graveCause : Bool) (presbyteralCouncilHeard : Bool) (rightsHoldersConsent : Bool) (noHarmToSouls : Bool) :
    graveCauseRelegationGate graveCause presbyteralCouncilHeard rightsHoldersConsent noHarmToSouls false = false := by
  cases graveCause <;> cases presbyteralCouncilHeard <;> cases rightsHoldersConsent <;> cases noHarmToSouls <;> decide

/-- p1: Distinct irreparable-building route. -/
def irreparableChurchRelegationGate (diocesanBishop : Bool) (cannotUseForWorship : Bool) (cannotRepair : Bool) (nonSordidUse : Bool) : Bool :=
  (diocesanBishop && cannotUseForWorship && cannotRepair && nonSordidUse)

/-- Sufficient local test: fixing nonSordidUse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem irreparableChurchRelegationGate_blocked (diocesanBishop : Bool) (cannotUseForWorship : Bool) (cannotRepair : Bool) :
    irreparableChurchRelegationGate diocesanBishop cannotUseForWorship cannotRepair false = false := by
  cases diocesanBishop <;> cases cannotUseForWorship <;> cases cannotRepair <;> decide

end CanonLaw.BookIV.Canon1222
