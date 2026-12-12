import Std

namespace CanonLaw.BookVII.Canon1561

/- Canon 1561: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Examiner assisted by notary. -/
def notaryAssistanceDuty (witnessExamination : Bool) : Bool :=
  witnessExamination

/-- Questioning by judge, delegate or auditor. -/
def examinerRoleGate (judge : Bool) (delegate : Bool) (auditor : Bool) : Bool :=
  (judge || delegate || auditor)

/-- Sufficient local test: fixing auditor = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem examinerRoleGate_sufficient (judge : Bool) (delegate : Bool) :
    examinerRoleGate judge delegate true = true := by
  cases judge <;> cases delegate <;> decide

/-- Parties/officials submit questions through examiner, not direct questioning. -/
def questionsThroughExaminerDuty (additionalQuestion : Bool) (noDifferentParticularLaw : Bool) : Bool :=
  (additionalQuestion && noDifferentParticularLaw)

/-- Sufficient local test: fixing noDifferentParticularLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem questionsThroughExaminerDuty_blocked (additionalQuestion : Bool) :
    questionsThroughExaminerDuty additionalQuestion false = false := by
  cases additionalQuestion <;> decide

end CanonLaw.BookVII.Canon1561
