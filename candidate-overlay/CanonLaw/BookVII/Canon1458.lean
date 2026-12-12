import Std

namespace CanonLaw.BookVII.Canon1458

/- Canon 1458: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Exception to chronological order. -/
def expeditedPriorityGate (caseNeedsSpeedierTreatment : Bool) (specialReasonedDecree : Bool) : Bool :=
  (caseNeedsSpeedierTreatment && specialReasonedDecree)

/-- Sufficient local test: fixing specialReasonedDecree = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expeditedPriorityGate_blocked (caseNeedsSpeedierTreatment : Bool) :
    expeditedPriorityGate caseNeedsSpeedierTreatment false = false := by
  cases caseNeedsSpeedierTreatment <;> decide

/-- Default order of presentation and registration. -/
def defaultRegistrationOrderDuty (noExpeditedDecree : Bool) : Bool :=
  noExpeditedDecree

end CanonLaw.BookVII.Canon1458
