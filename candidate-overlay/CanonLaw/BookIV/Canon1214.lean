import Std

namespace CanonLaw.BookIV.Canon1214

/- Canon 1214: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Church classification. -/
def churchClassification (sacredBuilding : Bool) (worshipDesignated : Bool) (faithfulEntryRight : Bool) : Bool :=
  (sacredBuilding && worshipDesignated && faithfulEntryRight)

/-- Sufficient local test: fixing faithfulEntryRight = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem churchClassification_blocked (sacredBuilding : Bool) (worshipDesignated : Bool) :
    churchClassification sacredBuilding worshipDesignated false = false := by
  cases sacredBuilding <;> cases worshipDesignated <;> decide

end CanonLaw.BookIV.Canon1214
