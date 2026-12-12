import Std

namespace CanonLaw.BookVII.Canon1744

/- Canon 1744: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: two alternate routes; prerequisite process supplied. -/
def removalAfterInvitationGate (secondInvitationReceived : Bool) (noResponse : Bool) (noImpediment : Bool) (refusalWithoutReasons : Bool) : Bool :=
  ((secondInvitationReceived && noResponse && noImpediment) || refusalWithoutReasons)

/-- Sufficient local test: fixing noImpediment = false, refusalWithoutReasons = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem removalAfterInvitationGate_blocked (secondInvitationReceived : Bool) (noResponse : Bool) :
    removalAfterInvitationGate secondInvitationReceived noResponse false false = false := by
  cases secondInvitationReceived <;> cases noResponse <;> decide

/-- Sufficient local test: fixing refusalWithoutReasons = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem removalAfterInvitationGate_sufficient (secondInvitationReceived : Bool) (noResponse : Bool) (noImpediment : Bool) :
    removalAfterInvitationGate secondInvitationReceived noResponse noImpediment true = true := by
  cases secondInvitationReceived <;> cases noResponse <;> cases noImpediment <;> decide

/-- §1: repeat invitation and extend useful response period. -/
def repeatInvitationDuty (firstReplyPeriodElapsed : Bool) (noResponse : Bool) : Bool :=
  (firstReplyPeriodElapsed && noResponse)

/-- Sufficient local test: fixing noResponse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem repeatInvitationDuty_blocked (firstReplyPeriodElapsed : Bool) :
    repeatInvitationDuty firstReplyPeriodElapsed false = false := by
  cases firstReplyPeriodElapsed <;> decide

end CanonLaw.BookVII.Canon1744
