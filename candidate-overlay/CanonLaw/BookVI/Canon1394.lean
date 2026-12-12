import Std

namespace CanonLaw.BookVI.Canon1394

/- Canon 1394: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: automatic suspension ground, office and membership consequences separate. -/
def clericAttemptedMarriageSuspensionGround (cleric : Bool) (attemptedMarriageEvenCivil : Bool) : Bool :=
  (cleric && attemptedMarriageEvenCivil)

/-- Sufficient local test: fixing attemptedMarriageEvenCivil = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericAttemptedMarriageSuspensionGround_blocked (cleric : Bool) :
    clericAttemptedMarriageSuspensionGround cleric false = false := by
  cases cleric <;> decide

/-- Progressive deprivation or dismissal; distinct from automatic suspension. -/
def marriageAttemptEscalationDuty (cleric : Bool) (marriageAttempt : Bool) (warned : Bool) (notReformedOrContinuedScandal : Bool) : Bool :=
  (cleric && marriageAttempt && warned && notReformedOrContinuedScandal)

/-- Sufficient local test: fixing notReformedOrContinuedScandal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageAttemptEscalationDuty_blocked (cleric : Bool) (marriageAttempt : Bool) (warned : Bool) :
    marriageAttemptEscalationDuty cleric marriageAttempt warned false = false := by
  cases cleric <;> cases marriageAttempt <;> cases warned <;> decide

/-- Automatic interdict ground; c.694 effect independent. -/
def nonClericalReligiousMarriageInterdictGround (nonClericalReligious : Bool) (perpetualVows : Bool) (marriageAttempt : Bool) : Bool :=
  (nonClericalReligious && perpetualVows && marriageAttempt)

/-- Sufficient local test: fixing marriageAttempt = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonClericalReligiousMarriageInterdictGround_blocked (nonClericalReligious : Bool) (perpetualVows : Bool) :
    nonClericalReligiousMarriageInterdictGround nonClericalReligious perpetualVows false = false := by
  cases nonClericalReligious <;> cases perpetualVows <;> decide

end CanonLaw.BookVI.Canon1394
