import Std

namespace CanonLaw.BookIV.Canon955

/- Canon 955: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: record accepted and transferred obligations. -/
def transferRecordDuty (massObligationsTransferred : Bool) : Bool :=
  massObligationsTransferred

/-- p1: Default transfer entire offering; personal excess exception. -/
def wholeOfferingTransferDuty (entrustMass : Bool) (receivedOffering : Bool) (excessPersonallyIntended : Bool) : Bool :=
  (entrustMass && receivedOffering && (!excessPersonallyIntended))

/-- Sufficient local test: fixing excessPersonallyIntended = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem wholeOfferingTransferDuty_blocked (entrustMass : Bool) (receivedOffering : Bool) :
    wholeOfferingTransferDuty entrustMass receivedOffering true = false := by
  cases entrustMass <;> cases receivedOffering <;> decide

/-- p1: Continuing oversight until acceptance and receipt known. -/
def entrustingPriestOversightDuty (entrustMass : Bool) (acceptanceAndReceiptKnown : Bool) : Bool :=
  (entrustMass && (!acceptanceAndReceiptKnown))

/-- Sufficient local test: fixing acceptanceAndReceiptKnown = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem entrustingPriestOversightDuty_blocked (entrustMass : Bool) :
    entrustingPriestOversightDuty entrustMass true = false := by
  cases entrustMass <;> decide

/-- p2: Default time trigger. -/
def transferredMassClockStarts (receivingCelebrantReceives : Bool) (obligationOtherStartEvident : Bool) : Bool :=
  (receivingCelebrantReceives && (!obligationOtherStartEvident))

/-- Sufficient local test: fixing obligationOtherStartEvident = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transferredMassClockStarts_blocked (receivingCelebrantReceives : Bool) :
    transferredMassClockStarts receivingCelebrantReceives true = false := by
  cases receivingCelebrantReceives <;> decide

/-- p3: Record incoming and transferred Masses and offerings promptly. -/
def entrustedMassRegisterDuty (entrustsMasses : Bool) : Bool :=
  entrustsMasses

/-- p4: Record acceptance and satisfaction. -/
def celebrantMassRegisterDuty (priest : Bool) (acceptedMass : Bool) : Bool :=
  (priest && acceptedMass)

/-- Sufficient local test: fixing acceptedMass = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem celebrantMassRegisterDuty_blocked (priest : Bool) :
    celebrantMassRegisterDuty priest false = false := by
  cases priest <;> decide

end CanonLaw.BookIV.Canon955
