import Std

namespace CanonLaw.BookVII.Canon1702

/- Canon 1702: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Each spouse must be heard. -/
def spouseHearingDuty (nonconsummationInstruction : Bool) : Bool :=
  nonconsummationInstruction

/-- Evidence rules apply as far as compatible with nature. -/
def compatibleEvidenceRulesDuty (nonconsummationInstruction : Bool) (ordinaryOrNullityEvidenceRule : Bool) (compatiblePossible : Bool) : Bool :=
  (nonconsummationInstruction && ordinaryOrNullityEvidenceRule && compatiblePossible)

/-- Sufficient local test: fixing compatiblePossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem compatibleEvidenceRulesDuty_blocked (nonconsummationInstruction : Bool) (ordinaryOrNullityEvidenceRule : Bool) :
    compatibleEvidenceRulesDuty nonconsummationInstruction ordinaryOrNullityEvidenceRule false = false := by
  cases nonconsummationInstruction <;> cases ordinaryOrNullityEvidenceRule <;> decide

end CanonLaw.BookVII.Canon1702
