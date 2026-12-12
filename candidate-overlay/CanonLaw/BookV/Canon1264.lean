import Std

namespace CanonLaw.BookV.Canon1264

/- Canon 1264: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Competence for fees and offerings unless law otherwise. -/
def sacramentalOfferingNormCompetence (provincialBishopsMeeting : Bool) (noOtherLawProvision : Bool) : Bool :=
  (provincialBishopsMeeting && noOtherLawProvision)

/-- Sufficient local test: fixing noOtherLawProvision = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sacramentalOfferingNormCompetence_blocked (provincialBishopsMeeting : Bool) :
    sacramentalOfferingNormCompetence provincialBishopsMeeting false = false := by
  cases provincialBishopsMeeting <;> decide

/-- Item 1: fee-setting route with Apostolic approval. -/
def executiveFeeCompetence (provincialBishopsMeeting : Bool) (noOtherLaw : Bool) (apostolicApproval : Bool) : Bool :=
  (provincialBishopsMeeting && noOtherLaw && apostolicApproval)

/-- Sufficient local test: fixing apostolicApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executiveFeeCompetence_blocked (provincialBishopsMeeting : Bool) (noOtherLaw : Bool) :
    executiveFeeCompetence provincialBishopsMeeting noOtherLaw false = false := by
  cases provincialBishopsMeeting <;> cases noOtherLaw <;> decide

/-- Item 2: offering limit; distinct from approval for executive fees. -/
def sacramentalOfferingLimitCompetence (provincialBishopsMeeting : Bool) (noOtherLaw : Bool) : Bool :=
  (provincialBishopsMeeting && noOtherLaw)

/-- Sufficient local test: fixing noOtherLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sacramentalOfferingLimitCompetence_blocked (provincialBishopsMeeting : Bool) :
    sacramentalOfferingLimitCompetence provincialBishopsMeeting false = false := by
  cases provincialBishopsMeeting <;> decide

end CanonLaw.BookV.Canon1264
