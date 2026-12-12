import Std

namespace CanonLaw.BookI.Canon54

/- Canon 54: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: trigger of decree effect; separate enforcement rule. -/
def effectiveTrigger (executorAppointed : Bool) (executed : Bool) (issuerNotified : Bool) : Bool :=
  ((executorAppointed && executed) || ((!executorAppointed) && issuerNotified))

/-- Sufficient local test: fixing executed = false, issuerNotified = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem effectiveTrigger_blocked (executorAppointed : Bool) :
    effectiveTrigger executorAppointed false false = false := by
  cases executorAppointed <;> decide

/-- Sufficient local test: fixing executed = true, issuerNotified = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem effectiveTrigger_sufficient (executorAppointed : Bool) :
    effectiveTrigger executorAppointed true true = true := by
  cases executorAppointed <;> decide

/-- §2: notice gate, with cc.55–56 separately modeled. -/
def enforcementNoticeGate (legitimateDocumentNotification : Bool) : Bool :=
  legitimateDocumentNotification

end CanonLaw.BookI.Canon54
