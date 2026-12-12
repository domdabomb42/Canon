import Std

namespace CanonLaw.BookVII.Canon1413

/- Canon 1413: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 1: forum by administration location. -/
def administrationForumTitle (administrationCase : Bool) (administrationConductedInTerritory : Bool) : Bool :=
  (administrationCase && administrationConductedInTerritory)

/-- Sufficient local test: fixing administrationConductedInTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administrationForumTitle_blocked (administrationCase : Bool) :
    administrationForumTitle administrationCase false = false := by
  cases administrationCase <;> decide

/-- n.2: mere execution returns to ordinary competence rules. -/
def inheritanceForumTitle (inheritanceOrPiousLegacy : Bool) (lastQualifiedResidenceInTerritory : Bool) (mereExecutionOfLegacy : Bool) : Bool :=
  (inheritanceOrPiousLegacy && lastQualifiedResidenceInTerritory && (!mereExecutionOfLegacy))

/-- Sufficient local test: fixing mereExecutionOfLegacy = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem inheritanceForumTitle_blocked (inheritanceOrPiousLegacy : Bool) (lastQualifiedResidenceInTerritory : Bool) :
    inheritanceForumTitle inheritanceOrPiousLegacy lastQualifiedResidenceInTerritory true = false := by
  cases inheritanceOrPiousLegacy <;> cases lastQualifiedResidenceInTerritory <;> decide

end CanonLaw.BookVII.Canon1413
