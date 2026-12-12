import Std

namespace CanonLaw.BookI.Canon83

/- Canon 83: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: subject to c.142 §2; externally classified exception, not general validity. -/
def termCessation (timeExpired : Bool) (casesCompleted : Bool) (exception142 : Bool) : Bool :=
  ((timeExpired || casesCompleted) && (!exception142))

/-- Sufficient local test: fixing exception142 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem termCessation_blocked (timeExpired : Bool) (casesCompleted : Bool) :
    termCessation timeExpired casesCompleted true = false := by
  cases timeExpired <;> cases casesCompleted <;> decide

/-- Sufficient local test: fixing casesCompleted = true, exception142 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem termCessation_sufficient (timeExpired : Bool) :
    termCessation timeExpired true false = true := by
  cases timeExpired <;> decide

/-- §2: changed circumstances and competent determination. -/
def changedCircumstanceCessation (competentJudgment : Bool) (changedCircumstances : Bool) (harmfulOrIllicit : Bool) : Bool :=
  (competentJudgment && changedCircumstances && harmfulOrIllicit)

/-- Sufficient local test: fixing harmfulOrIllicit = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem changedCircumstanceCessation_blocked (competentJudgment : Bool) (changedCircumstances : Bool) :
    changedCircumstanceCessation competentJudgment changedCircumstances false = false := by
  cases competentJudgment <;> cases changedCircumstances <;> decide

end CanonLaw.BookI.Canon83
