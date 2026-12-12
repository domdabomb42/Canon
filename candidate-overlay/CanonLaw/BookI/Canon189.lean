import Std

namespace CanonLaw.BookI.Canon189

/- Canon 189: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: validity form gate. -/
def resignationFormGate (competentRecipient : Bool) (written : Bool) (oralTwoWitnesses : Bool) : Bool :=
  (competentRecipient && (written || oralTwoWitnesses))

/-- Sufficient local test: fixing competentRecipient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem resignationFormGate_blocked (written : Bool) (oralTwoWitnesses : Bool) :
    resignationFormGate false written oralTwoWitnesses = false := by
  cases written <;> cases oralTwoWitnesses <;> decide

/-- Sufficient local test: fixing competentRecipient = true, oralTwoWitnesses = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem resignationFormGate_sufficient (written : Bool) :
    resignationFormGate true written true = true := by
  cases written <;> decide

/-- §3: lacks effect after deadline. -/
def acceptanceTimeout (requiresAcceptance : Bool) (deadlineElapsed : Bool) (acceptedWithinThreeMonths : Bool) : Bool :=
  (requiresAcceptance && deadlineElapsed && (!acceptedWithinThreeMonths))

/-- Sufficient local test: fixing acceptedWithinThreeMonths = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem acceptanceTimeout_blocked (requiresAcceptance : Bool) (deadlineElapsed : Bool) :
    acceptanceTimeout requiresAcceptance deadlineElapsed true = false := by
  cases requiresAcceptance <;> cases deadlineElapsed <;> decide

/-- §4: may revoke resignation only before effectiveness. -/
def revocationPermitted (effective : Bool) : Bool :=
  (!effective)

/-- §2: authority must not accept resignation lacking just/proportionate cause. -/
def acceptanceBarNoCause (resignationRequiresAcceptance : Bool) (justProportionateCause : Bool) : Bool :=
  (resignationRequiresAcceptance && (!justProportionateCause))

/-- Sufficient local test: fixing justProportionateCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem acceptanceBarNoCause_blocked (resignationRequiresAcceptance : Bool) :
    acceptanceBarNoCause resignationRequiresAcceptance true = false := by
  cases resignationRequiresAcceptance <;> decide

/-- §3: effectiveness on communication when acceptance not required. -/
def noAcceptanceEffective (acceptanceNotRequired : Bool) (lawfulCommunication : Bool) : Bool :=
  (acceptanceNotRequired && lawfulCommunication)

/-- Sufficient local test: fixing lawfulCommunication = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem noAcceptanceEffective_blocked (acceptanceNotRequired : Bool) :
    noAcceptanceEffective acceptanceNotRequired false = false := by
  cases acceptanceNotRequired <;> decide

/-- §4: not revocation of effective resignation, reacquisition via another title possible. -/
def reacquisitionOtherTitle (resignationEffective : Bool) (independentOtherTitle : Bool) : Bool :=
  (resignationEffective && independentOtherTitle)

/-- Sufficient local test: fixing independentOtherTitle = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reacquisitionOtherTitle_blocked (resignationEffective : Bool) :
    reacquisitionOtherTitle resignationEffective false = false := by
  cases resignationEffective <;> decide

end CanonLaw.BookI.Canon189
