import Std

namespace CanonLaw.BookV.Canon1303

/- Canon 1303: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 item 2: classification. -/
def nonAutonomousFoundationClass (goodsGivenPublicPerson : Bool) (longTermSpecifiedObligation : Bool) (fromAnnualRevenue : Bool) : Bool :=
  (goodsGivenPublicPerson && longTermSpecifiedObligation && fromAnnualRevenue)

/-- Sufficient local test: fixing fromAnnualRevenue = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonAutonomousFoundationClass_blocked (goodsGivenPublicPerson : Bool) (longTermSpecifiedObligation : Bool) :
    nonAutonomousFoundationClass goodsGivenPublicPerson longTermSpecifiedObligation false = false := by
  cases goodsGivenPublicPerson <;> cases longTermSpecifiedObligation <;> decide

/-- §1 n.1: autonomous foundation. -/
def autonomousFoundationClass (aggregateOfThings : Bool) (purposeUnder114p2 : Bool) (competentErectionAsJuridicPerson : Bool) : Bool :=
  (aggregateOfThings && purposeUnder114p2 && competentErectionAsJuridicPerson)

/-- Sufficient local test: fixing competentErectionAsJuridicPerson = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem autonomousFoundationClass_blocked (aggregateOfThings : Bool) (purposeUnder114p2 : Bool) :
    autonomousFoundationClass aggregateOfThings purposeUnder114p2 false = false := by
  cases aggregateOfThings <;> cases purposeUnder114p2 <;> decide

/-- §2: default transfer to c.1274 §1 institute. -/
def nonAutonomousToClergyInstitute (nonAutonomousFoundation : Bool) (subjectToDiocesanBishop : Bool) (termCompleted : Bool) (contraryFounderIntentExpressed : Bool) : Bool :=
  (nonAutonomousFoundation && subjectToDiocesanBishop && termCompleted && (!contraryFounderIntentExpressed))

/-- Sufficient local test: fixing contraryFounderIntentExpressed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonAutonomousToClergyInstitute_blocked (nonAutonomousFoundation : Bool) (subjectToDiocesanBishop : Bool) (termCompleted : Bool) :
    nonAutonomousToClergyInstitute nonAutonomousFoundation subjectToDiocesanBishop termCompleted true = false := by
  cases nonAutonomousFoundation <;> cases subjectToDiocesanBishop <;> cases termCompleted <;> decide

/-- §2: otherwise accrues to juridic person; founder contrary intent scope separately reviewed. -/
def nonAutonomousToJuridicPerson (nonAutonomousFoundation : Bool) (notSubjectToDiocesanBishop : Bool) (termCompleted : Bool) : Bool :=
  (nonAutonomousFoundation && notSubjectToDiocesanBishop && termCompleted)

/-- Sufficient local test: fixing termCompleted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonAutonomousToJuridicPerson_blocked (nonAutonomousFoundation : Bool) (notSubjectToDiocesanBishop : Bool) :
    nonAutonomousToJuridicPerson nonAutonomousFoundation notSubjectToDiocesanBishop false = false := by
  cases nonAutonomousFoundation <;> cases notSubjectToDiocesanBishop <;> decide

end CanonLaw.BookV.Canon1303
