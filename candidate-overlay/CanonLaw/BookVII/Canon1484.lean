import Std

namespace CanonLaw.BookVII.Canon1484

/- Canon 1484: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: conditional admission; deadline for authentic mandate remains. -/
def emergencyMandateAdmissionGate (rightExtinctionRisk : Bool) (guaranteeIfRequired : Bool) : Bool :=
  (rightExtinctionRisk && guaranteeIfRequired)

/-- Sufficient local test: fixing guaranteeIfRequired = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem emergencyMandateAdmissionGate_blocked (rightExtinctionRisk : Bool) :
    emergencyMandateAdmissionGate rightExtinctionRisk false = false := by
  cases rightExtinctionRisk <;> decide

/-- p1: Ordinary rule subject to emergency route. -/
def authenticMandatePresentationDuty (procuratorOrAdvocate : Bool) (beforeTakingFunction : Bool) : Bool :=
  (procuratorOrAdvocate && beforeTakingFunction)

/-- Sufficient local test: fixing beforeTakingFunction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem authenticMandatePresentationDuty_blocked (procuratorOrAdvocate : Bool) :
    authenticMandatePresentationDuty procuratorOrAdvocate false = false := by
  cases procuratorOrAdvocate <;> decide

/-- No force of act if authentic mandate not duly presented in time. -/
def lateMandateActNoForce (procuratorAdmittedBeforeMandate : Bool) (authenticMandateWithinPeremptoryTime : Bool) : Bool :=
  (procuratorAdmittedBeforeMandate && (!authenticMandateWithinPeremptoryTime))

/-- Sufficient local test: fixing authenticMandateWithinPeremptoryTime = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lateMandateActNoForce_blocked (procuratorAdmittedBeforeMandate : Bool) :
    lateMandateActNoForce procuratorAdmittedBeforeMandate true = false := by
  cases procuratorAdmittedBeforeMandate <;> decide

end CanonLaw.BookVII.Canon1484
