import Std

namespace CanonLaw.BookIV.Canon1071

/- Canon 1071: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: listed special cases require permission absent necessity. -/
def specialAssistanceGate (listedCase : Bool) (necessity : Bool) (ordinaryPermission : Bool) : Bool :=
  ((!listedCase) || necessity || ordinaryPermission)

/-- Sufficient local test: fixing ordinaryPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specialAssistanceGate_sufficient (listedCase : Bool) (necessity : Bool) :
    specialAssistanceGate listedCase necessity true = true := by
  cases listedCase <;> cases necessity <;> decide

/-- p1i1: Local ordinary permission required. -/
def transientMarriageSpecialPermission (transientMarriage : Bool) (necessity : Bool) : Bool :=
  (transientMarriage && (!necessity))

/-- Sufficient local test: fixing necessity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transientMarriageSpecialPermission_blocked (transientMarriage : Bool) :
    transientMarriageSpecialPermission transientMarriage true = false := by
  cases transientMarriage <;> decide

/-- p1i2: Local ordinary permission required. -/
def civilMarriageRecognitionSpecialPermission (civilLawRecognitionOrCelebrationImpossible : Bool) (necessity : Bool) : Bool :=
  (civilLawRecognitionOrCelebrationImpossible && (!necessity))

/-- Sufficient local test: fixing necessity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilMarriageRecognitionSpecialPermission_blocked (civilLawRecognitionOrCelebrationImpossible : Bool) :
    civilMarriageRecognitionSpecialPermission civilLawRecognitionOrCelebrationImpossible true = false := by
  cases civilLawRecognitionOrCelebrationImpossible <;> decide

/-- p1i3: Local ordinary permission required. -/
def priorUnionObligationsSpecialPermission (naturalObligationsFromPriorUnion : Bool) (necessity : Bool) : Bool :=
  (naturalObligationsFromPriorUnion && (!necessity))

/-- Sufficient local test: fixing necessity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priorUnionObligationsSpecialPermission_blocked (naturalObligationsFromPriorUnion : Bool) :
    priorUnionObligationsSpecialPermission naturalObligationsFromPriorUnion true = false := by
  cases naturalObligationsFromPriorUnion <;> decide

/-- p1i4: Local ordinary permission required. -/
def notoriousRejectionSpecialPermission (notoriouslyRejectedFaith : Bool) (necessity : Bool) : Bool :=
  (notoriouslyRejectedFaith && (!necessity))

/-- Sufficient local test: fixing necessity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem notoriousRejectionSpecialPermission_blocked (notoriouslyRejectedFaith : Bool) :
    notoriousRejectionSpecialPermission notoriouslyRejectedFaith true = false := by
  cases notoriouslyRejectedFaith <;> decide

/-- p1i5: Local ordinary permission required. -/
def censuredMarriageSpecialPermission (underCensure : Bool) (necessity : Bool) : Bool :=
  (underCensure && (!necessity))

/-- Sufficient local test: fixing necessity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem censuredMarriageSpecialPermission_blocked (underCensure : Bool) :
    censuredMarriageSpecialPermission underCensure true = false := by
  cases underCensure <;> decide

/-- p1i6: Local ordinary permission required. -/
def minorMarriageSpecialPermission (minor : Bool) (parentsUnawareOrReasonablyOpposed : Bool) (necessity : Bool) : Bool :=
  (minor && parentsUnawareOrReasonablyOpposed && (!necessity))

/-- Sufficient local test: fixing necessity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem minorMarriageSpecialPermission_blocked (minor : Bool) (parentsUnawareOrReasonablyOpposed : Bool) :
    minorMarriageSpecialPermission minor parentsUnawareOrReasonablyOpposed true = false := by
  cases minor <;> cases parentsUnawareOrReasonablyOpposed <;> decide

/-- p1i7: Local ordinary permission required. -/
def proxyMarriageSpecialPermission (proxyMarriage : Bool) (necessity : Bool) : Bool :=
  (proxyMarriage && (!necessity))

/-- Sufficient local test: fixing necessity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proxyMarriageSpecialPermission_blocked (proxyMarriage : Bool) :
    proxyMarriageSpecialPermission proxyMarriage true = false := by
  cases proxyMarriage <;> decide

/-- p2: No permission unless adapted mixed-marriage conditions fulfilled. -/
def notoriousRejectionPermissionBar (notoriouslyRejectedFaith : Bool) (adapted1125Observed : Bool) : Bool :=
  (notoriouslyRejectedFaith && (!adapted1125Observed))

/-- Sufficient local test: fixing adapted1125Observed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem notoriousRejectionPermissionBar_blocked (notoriouslyRejectedFaith : Bool) :
    notoriousRejectionPermissionBar notoriouslyRejectedFaith true = false := by
  cases notoriouslyRejectedFaith <;> decide

end CanonLaw.BookIV.Canon1071
