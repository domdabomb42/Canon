import Std

namespace CanonLaw.BookI.Canon179

/- Canon 179: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: loss for missing confirmation request deadline, exception proved impediment. -/
def rightsLostByDelay (confirmationRequired : Bool) (deadlineElapsed : Bool) (soughtConfirmation : Bool) (justImpedimentProved : Bool) : Bool :=
  (confirmationRequired && deadlineElapsed && (!soughtConfirmation) && (!justImpedimentProved))

/-- Sufficient local test: fixing justImpedimentProved = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rightsLostByDelay_blocked (confirmationRequired : Bool) (deadlineElapsed : Bool) (soughtConfirmation : Bool) :
    rightsLostByDelay confirmationRequired deadlineElapsed soughtConfirmation true = false := by
  cases confirmationRequired <;> cases deadlineElapsed <;> cases soughtConfirmation <;> decide

/-- §2: competent authority may not deny confirmation. -/
def confirmationCannotDeny (suitable : Bool) (lawfulElection : Bool) : Bool :=
  (suitable && lawfulElection)

/-- Sufficient local test: fixing lawfulElection = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem confirmationCannotDeny_blocked (suitable : Bool) :
    confirmationCannotDeny suitable false = false := by
  cases suitable <;> decide

/-- §4: administration acts before notice null. -/
def preConfirmationActsNull (confirmationRequired : Bool) (notNotified : Bool) (administrationAct : Bool) : Bool :=
  (confirmationRequired && notNotified && administrationAct)

/-- Sufficient local test: fixing administrationAct = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preConfirmationActsNull_blocked (confirmationRequired : Bool) (notNotified : Bool) :
    preConfirmationActsNull confirmationRequired notNotified false = false := by
  cases confirmationRequired <;> cases notNotified <;> decide

/-- §3: confirmation must be written. -/
def confirmationWritingDuty (confirmationGiven : Bool) : Bool :=
  confirmationGiven

/-- §4: spiritual/temporal administration prohibited, acts null under separate rule. -/
def preConfirmationAdministrationBar (confirmationRequired : Bool) (notNotified : Bool) : Bool :=
  (confirmationRequired && notNotified)

/-- Sufficient local test: fixing notNotified = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preConfirmationAdministrationBar_blocked (confirmationRequired : Bool) :
    preConfirmationAdministrationBar confirmationRequired false = false := by
  cases confirmationRequired <;> decide

/-- §5: full office upon notice unless other law provides. -/
def officeOnConfirmationNotice (confirmationNotified : Bool) (contraryLaw : Bool) : Bool :=
  (confirmationNotified && (!contraryLaw))

/-- Sufficient local test: fixing contraryLaw = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officeOnConfirmationNotice_blocked (confirmationNotified : Bool) :
    officeOnConfirmationNotice confirmationNotified true = false := by
  cases confirmationNotified <;> decide

end CanonLaw.BookI.Canon179
