import Std

namespace CanonLaw.BookIV.Canon1239

/- Canon 1239: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: Mass prohibited on such altar. -/
def massOnAltarBar (bodyBuriedBeneathAltar : Bool) : Bool :=
  bodyBuriedBeneathAltar

/-- p1: All altars reserved to worship. -/
def altarProfaneUseProhibition (altar : Bool) (profaneUse : Bool) : Bool :=
  (altar && profaneUse)

/-- Sufficient local test: fixing profaneUse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem altarProfaneUseProhibition_blocked (altar : Bool) :
    altarProfaneUseProhibition altar false = false := by
  cases altar <;> decide

end CanonLaw.BookIV.Canon1239
