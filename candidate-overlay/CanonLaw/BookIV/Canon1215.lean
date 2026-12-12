import Std

namespace CanonLaw.BookIV.Canon1215

/- Canon 1215: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: church construction prerequisite. -/
def constructionPermissionGate (expressWrittenBishopConsent : Bool) : Bool :=
  expressWrittenBishopConsent

/-- p2: Necessary consultation and judgment prerequisites. -/
def churchConstructionConsentGate (bishop : Bool) (heardCouncil : Bool) (heardNeighborRectors : Bool) (judgesGoodOfSouls : Bool) (meansAvailable : Bool) : Bool :=
  (bishop && heardCouncil && heardNeighborRectors && judgesGoodOfSouls && meansAvailable)

/-- Sufficient local test: fixing meansAvailable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem churchConstructionConsentGate_blocked (bishop : Bool) (heardCouncil : Bool) (heardNeighborRectors : Bool) (judgesGoodOfSouls : Bool) :
    churchConstructionConsentGate bishop heardCouncil heardNeighborRectors judgesGoodOfSouls false = false := by
  cases bishop <;> cases heardCouncil <;> cases heardNeighborRectors <;> cases judgesGoodOfSouls <;> decide

/-- p3: House permission alone insufficient. -/
def religiousChurchAdditionalPermissionDuty (religiousInstitute : Bool) (establishingChurch : Bool) (priorHouseConsent : Bool) : Bool :=
  (religiousInstitute && establishingChurch && priorHouseConsent)

/-- Sufficient local test: fixing priorHouseConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousChurchAdditionalPermissionDuty_blocked (religiousInstitute : Bool) (establishingChurch : Bool) :
    religiousChurchAdditionalPermissionDuty religiousInstitute establishingChurch false = false := by
  cases religiousInstitute <;> cases establishingChurch <;> decide

end CanonLaw.BookIV.Canon1215
