import Std

namespace CanonLaw.BookVII.Canon1717

/- Canon 1717: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1717-1731_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary investigates facts and imputability. -/
def investigationDuty (apparentlyCredibleDelictReport : Bool) (inquiryEntirelySuperfluous : Bool) : Bool :=
  (apparentlyCredibleDelictReport && (!inquiryEntirelySuperfluous))

/-- Sufficient local test: fixing inquiryEntirelySuperfluous = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem investigationDuty_blocked (apparentlyCredibleDelictReport : Bool) :
    investigationDuty apparentlyCredibleDelictReport true = false := by
  cases apparentlyCredibleDelictReport <;> decide

/-- §3: investigator cannot judge same case. -/
def investigatorJudgeBar (investigatedSameMatter : Bool) (laterJudicialProcess : Bool) : Bool :=
  (investigatedSameMatter && laterJudicialProcess)

/-- Sufficient local test: fixing laterJudicialProcess = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem investigatorJudgeBar_blocked (investigatedSameMatter : Bool) :
    investigatorJudgeBar investigatedSameMatter false = false := by
  cases investigatedSameMatter <;> decide

/-- p2: Protect good name. -/
def investigationReputationProtection (preliminaryInvestigation : Bool) : Bool :=
  preliminaryInvestigation

/-- p3: Auditor powers and duties; later judge prohibition separate. -/
def investigatorAuditorPowers (preliminaryInvestigator : Bool) : Bool :=
  preliminaryInvestigator

end CanonLaw.BookVII.Canon1717
