import Std

namespace CanonLaw.BookIII.Canon790

/- Canon 790: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann781-792_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: diocesan norms. -/
def missionNormsBind (missionaryOrAssistant : Bool) (withinMissionJurisdiction : Bool) : Bool :=
  (missionaryOrAssistant && withinMissionJurisdiction)

/-- Sufficient local test: fixing withinMissionJurisdiction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionNormsBind_blocked (missionaryOrAssistant : Bool) :
    missionNormsBind missionaryOrAssistant false = false := by
  cases missionaryOrAssistant <;> decide

/-- [p1] Domain of special missionary governance. -/
def missionBishopCompetence (diocesanBishop : Bool) (missionTerritory : Bool) : Bool :=
  (diocesanBishop && missionTerritory)

/-- Sufficient local test: fixing missionTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionBishopCompetence_blocked (diocesanBishop : Bool) :
    missionBishopCompetence diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p1i1] Promote and coordinate missionary initiatives. -/
def missionCoordinationDuty (diocesanBishop : Bool) (missionTerritory : Bool) : Bool :=
  (diocesanBishop && missionTerritory)

/-- Sufficient local test: fixing missionTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionCoordinationDuty_blocked (diocesanBishop : Bool) :
    missionCoordinationDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p1i2] Make suitable agreements with institute moderators and foster relations. -/
def missionAgreementDuty (diocesanBishop : Bool) (missionTerritory : Bool) (dedicatedInstitute : Bool) : Bool :=
  (diocesanBishop && missionTerritory && dedicatedInstitute)

/-- Sufficient local test: fixing dedicatedInstitute = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionAgreementDuty_blocked (diocesanBishop : Bool) (missionTerritory : Bool) :
    missionAgreementDuty diocesanBishop missionTerritory false = false := by
  cases diocesanBishop <;> cases missionTerritory <;> decide

end CanonLaw.BookIII.Canon790
