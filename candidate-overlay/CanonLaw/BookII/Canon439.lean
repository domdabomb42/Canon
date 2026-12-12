import Std

namespace CanonLaw.BookII.Canon439

/- Canon 439: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: assembly gate. -/
def plenaryCouncilGate (conferenceJudgesUsefulOrNecessary : Bool) (apostolicApproval : Bool) : Bool :=
  (conferenceJudgesUsefulOrNecessary && apostolicApproval)

/-- Sufficient local test: fixing apostolicApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem plenaryCouncilGate_blocked (conferenceJudgesUsefulOrNecessary : Bool) :
    plenaryCouncilGate conferenceJudgesUsefulOrNecessary false = false := by
  cases conferenceJudgesUsefulOrNecessary <;> decide

/-- [p2] Special provincial council route. -/
def nationalProvinceCouncilApprovalGate (provinceCoincidesNation : Bool) (conferenceJudgesNecessaryOrUseful : Bool) (apostolicApproval : Bool) : Bool :=
  (provinceCoincidesNation && conferenceJudgesNecessaryOrUseful && apostolicApproval)

/-- Sufficient local test: fixing apostolicApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nationalProvinceCouncilApprovalGate_blocked (provinceCoincidesNation : Bool) (conferenceJudgesNecessaryOrUseful : Bool) :
    nationalProvinceCouncilApprovalGate provinceCoincidesNation conferenceJudgesNecessaryOrUseful false = false := by
  cases provinceCoincidesNation <;> cases conferenceJudgesNecessaryOrUseful <;> decide

end CanonLaw.BookII.Canon439
