import Std

namespace CanonLaw.BookI.Canon182

/- Canon 182: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: late transmission null; separate loss of electors' right and exceptions. -/
def latePostulationNull (deadlineElapsed : Bool) (notSent : Bool) : Bool :=
  (deadlineElapsed && notSent)

/-- Sufficient local test: fixing notSent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem latePostulationNull_blocked (deadlineElapsed : Bool) :
    latePostulationNull deadlineElapsed false = false := by
  cases deadlineElapsed <;> decide

/-- §2: exception to group deprivation, not automatic validation of late postulation. -/
def electorsLoseRight (lateTransmission : Bool) (justImpediment : Bool) (maliceOrNegligence : Bool) : Bool :=
  (lateTransmission && (!justImpediment) && (!maliceOrNegligence))

/-- Sufficient local test: fixing maliceOrNegligence = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem electorsLoseRight_blocked (lateTransmission : Bool) (justImpediment : Bool) :
    electorsLoseRight lateTransmission justImpediment true = false := by
  cases lateTransmission <;> cases justImpediment <;> decide

/-- §1: correct recipient, confirmation authority seeks higher dispensation if necessary. -/
def postulationRecipientGate (confirmationRequired : Bool) (confirmationAuthority : Bool) (competentDispensationAuthority : Bool) : Bool :=
  ((confirmationRequired && confirmationAuthority) || ((!confirmationRequired) && competentDispensationAuthority))

/-- Sufficient local test: fixing confirmationAuthority = false, competentDispensationAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem postulationRecipientGate_blocked (confirmationRequired : Bool) :
    postulationRecipientGate confirmationRequired false false = false := by
  cases confirmationRequired <;> decide

/-- Sufficient local test: fixing confirmationAuthority = true, competentDispensationAuthority = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem postulationRecipientGate_sufficient (confirmationRequired : Bool) :
    postulationRecipientGate confirmationRequired true true = true := by
  cases confirmationRequired <;> decide

/-- §1: petition higher authority if confirmation authority cannot dispense. -/
def higherDispensationPetitionDuty (confirmationAuthority : Bool) (lacksDispensationPower : Bool) : Bool :=
  (confirmationAuthority && lacksDispensationPower)

/-- Sufficient local test: fixing lacksDispensationPower = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem higherDispensationPetitionDuty_blocked (confirmationAuthority : Bool) :
    higherDispensationPetitionDuty confirmationAuthority false = false := by
  cases confirmationAuthority <;> decide

/-- §3: no right acquired from mere postulation, authority not obliged to admit. -/
def postulatedNoRight (postulationMade : Bool) : Bool :=
  postulationMade

/-- §4: electors cannot revoke submitted postulation without authority consent. -/
def revocationBar (sentToCompetentAuthority : Bool) (authorityConsent : Bool) : Bool :=
  (sentToCompetentAuthority && (!authorityConsent))

/-- Sufficient local test: fixing authorityConsent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem revocationBar_blocked (sentToCompetentAuthority : Bool) :
    revocationBar sentToCompetentAuthority true = false := by
  cases sentToCompetentAuthority <;> decide

/-- §1: timely transmission measured in useful days; recipient and authority separate. -/
def transmissionDeadlineGate (sentWithinEightUsefulDays : Bool) : Bool :=
  sentWithinEightUsefulDays

/-- §2: nullity when timely dispatch failed, including a dispatch after the deadline; separate exception to deprivation of electoral right. -/
def untimelyTransmissionNull (postulation : Bool) (deadlineElapsed : Bool) (sentWithinPrescribedTime : Bool) : Bool :=
  (postulation && deadlineElapsed && (!sentWithinPrescribedTime))

/-- Sufficient local test: fixing sentWithinPrescribedTime = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem untimelyTransmissionNull_blocked (postulation : Bool) (deadlineElapsed : Bool) :
    untimelyTransmissionNull postulation deadlineElapsed true = false := by
  cases postulation <;> cases deadlineElapsed <;> decide

end CanonLaw.BookI.Canon182
