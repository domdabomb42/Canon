import Std

namespace CanonLaw.BookVII.Canon1557

/- Canon 1557: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Appear or explain absence. -/
def witnessAppearanceDuty (properlyCited : Bool) : Bool :=
  properlyCited

/-- Alternative obligations, not automatic sanction. -/
def citedWitnessResponseCompliance (properlyCited : Bool) (appears : Bool) (informsJudgeReasonForAbsence : Bool) : Bool :=
  ((!properlyCited) || appears || informsJudgeReasonForAbsence)

/-- Sufficient local test: fixing informsJudgeReasonForAbsence = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem citedWitnessResponseCompliance_sufficient (properlyCited : Bool) (appears : Bool) :
    citedWitnessResponseCompliance properlyCited appears true = true := by
  cases properlyCited <;> cases appears <;> decide

end CanonLaw.BookVII.Canon1557
