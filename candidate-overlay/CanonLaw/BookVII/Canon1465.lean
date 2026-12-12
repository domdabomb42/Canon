import Std

namespace CanonLaw.BookVII.Canon1465

/- Canon 1465: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: valid shortening only by agreement; statutory periods separate. -/
def judicialDeadlineShorteningGate (partiesAgree : Bool) : Bool :=
  partiesAgree

/-- p1: No extension; shortening subject to party request. -/
def statutoryTimeExtensionBar (extinguishingStatutoryLimit : Bool) : Bool :=
  extinguishingStatutoryLimit

/-- p1: Validity defect in shortening. -/
def statutoryTimeShorteningInvalidity (extinguishingStatutoryLimit : Bool) (partiesRequest : Bool) : Bool :=
  (extinguishingStatutoryLimit && (!partiesRequest))

/-- Sufficient local test: fixing partiesRequest = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem statutoryTimeShorteningInvalidity_blocked (extinguishingStatutoryLimit : Bool) :
    statutoryTimeShorteningInvalidity extinguishingStatutoryLimit true = false := by
  cases extinguishingStatutoryLimit <;> decide

/-- p2: Extension conditions. -/
def judicialConventionalTimeExtensionGate (judicialOrAgreedLimit : Bool) (notExpired : Bool) (justCause : Bool) (partiesHeardOrRequest : Bool) : Bool :=
  (judicialOrAgreedLimit && notExpired && justCause && partiesHeardOrRequest)

/-- Sufficient local test: fixing partiesHeardOrRequest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judicialConventionalTimeExtensionGate_blocked (judicialOrAgreedLimit : Bool) (notExpired : Bool) (justCause : Bool) :
    judicialConventionalTimeExtensionGate judicialOrAgreedLimit notExpired justCause false = false := by
  cases judicialOrAgreedLimit <;> cases notExpired <;> cases justCause <;> decide

/-- p3: Avoid excessive prolongation. -/
def undueExtensionDelayDuty (judge : Bool) (extendsLimit : Bool) : Bool :=
  (judge && extendsLimit)

/-- Sufficient local test: fixing extendsLimit = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem undueExtensionDelayDuty_blocked (judge : Bool) :
    undueExtensionDelayDuty judge false = false := by
  cases judge <;> decide

end CanonLaw.BookVII.Canon1465
