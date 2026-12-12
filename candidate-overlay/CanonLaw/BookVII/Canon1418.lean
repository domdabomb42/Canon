import Std

namespace CanonLaw.BookVII.Canon1418

/- Canon 1418: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Intertribunal assistance. -/
def tribunalAssistanceEntitlement (tribunal : Bool) (needsOtherTribunalForInstructionOrActs : Bool) : Bool :=
  (tribunal && needsOtherTribunalForInstructionOrActs)

/-- Sufficient local test: fixing needsOtherTribunalForInstructionOrActs = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem tribunalAssistanceEntitlement_blocked (tribunal : Bool) :
    tribunalAssistanceEntitlement tribunal false = false := by
  cases tribunal <;> decide

end CanonLaw.BookVII.Canon1418
