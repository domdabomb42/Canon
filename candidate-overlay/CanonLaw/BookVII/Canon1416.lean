import Std

namespace CanonLaw.BookVII.Canon1416

/- Canon 1416: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Signatura resolves such conflicts. -/
def signaturaCompetenceConflict (competenceConflict : Bool) (noCommonAppellateTribunal : Bool) : Bool :=
  (competenceConflict && noCommonAppellateTribunal)

/-- Sufficient local test: fixing noCommonAppellateTribunal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem signaturaCompetenceConflict_blocked (competenceConflict : Bool) :
    signaturaCompetenceConflict competenceConflict false = false := by
  cases competenceConflict <;> decide

/-- Common appellate tribunal resolves conflict. -/
def commonAppellateForumConflict (competenceConflict : Bool) (commonAppellateTribunal : Bool) : Bool :=
  (competenceConflict && commonAppellateTribunal)

/-- Sufficient local test: fixing commonAppellateTribunal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem commonAppellateForumConflict_blocked (competenceConflict : Bool) :
    commonAppellateForumConflict competenceConflict false = false := by
  cases competenceConflict <;> decide

end CanonLaw.BookVII.Canon1416
