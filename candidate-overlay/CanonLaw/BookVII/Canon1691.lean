import Std

namespace CanonLaw.BookVII.Canon1691

/- Canon 1691: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: not the ordinary oral contentious process. -/
def oralProcessExcluded (marriageNullityCase : Bool) : Bool :=
  marriageNullityCase

/-- §1: remind parties of possible mutual and child-related obligations. -/
def sentenceObligationsAdmonitionDuty (marriageNullitySentence : Bool) : Bool :=
  marriageNullitySentence

/-- §3: general procedural law supplementary, not overriding special law. -/
def generalProcedureSupplement (marriageNullityCase : Bool) (generalNorm : Bool) (natureDoesNotPrevent : Bool) (specialNormsRespected : Bool) : Bool :=
  (marriageNullityCase && generalNorm && natureDoesNotPrevent && specialNormsRespected)

/-- Sufficient local test: fixing specialNormsRespected = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem generalProcedureSupplement_blocked (marriageNullityCase : Bool) (generalNorm : Bool) (natureDoesNotPrevent : Bool) :
    generalProcedureSupplement marriageNullityCase generalNorm natureDoesNotPrevent false = false := by
  cases marriageNullityCase <;> cases generalNorm <;> cases natureDoesNotPrevent <;> decide

end CanonLaw.BookVII.Canon1691
