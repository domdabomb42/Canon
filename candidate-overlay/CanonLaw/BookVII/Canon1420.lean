import Std

namespace CanonLaw.BookVII.Canon1420

/- Canon 1420: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: appointment criteria. -/
def judicialVicarQualificationGate (priest : Bool) (goodReputation : Bool) (canonLawDegree : Bool) (age : Nat) : Bool :=
  (priest && goodReputation && canonLawDegree && (decide (age ≥ 30)))

/-- §1: judicial vicar with ordinary judicial power. -/
def judicialVicarAppointmentDuty (diocesanBishop : Bool) : Bool :=
  diocesanBishop

/-- §1: distinction from vicar general subject to exception. -/
def distinctVicarDuty (smallDiocese : Bool) (fewCases : Bool) : Bool :=
  (!(smallDiocese || fewCases))

/-- Sufficient local test: fixing fewCases = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem distinctVicarDuty_blocked (smallDiocese : Bool) :
    distinctVicarDuty smallDiocese true = false := by
  cases smallDiocese <;> decide

/-- §2: unity of tribunal does not eliminate reservation. -/
def reservedBishopCaseBar (judicialVicar : Bool) (bishopReservedCase : Bool) : Bool :=
  (judicialVicar && bishopReservedCase)

/-- Sufficient local test: fixing bishopReservedCase = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reservedBishopCaseBar_blocked (judicialVicar : Bool) :
    reservedBishopCaseBar judicialVicar false = false := by
  cases judicialVicar <;> decide

/-- §3: optional adjutant vicars; competent appointment and qualifications separately required. -/
def assistantVicarAppointmentGate (judicialVicar : Bool) (assistantAppointmentProposed : Bool) : Bool :=
  (judicialVicar && assistantAppointmentProposed)

/-- Sufficient local test: fixing assistantAppointmentProposed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem assistantVicarAppointmentGate_blocked (judicialVicar : Bool) :
    assistantVicarAppointmentGate judicialVicar false = false := by
  cases judicialVicar <;> decide

/-- §5: continues in function and cannot be removed by administrator. -/
def vacancyVicarProtection (judicialOrAdjutantVicar : Bool) (seeVacant : Bool) : Bool :=
  (judicialOrAdjutantVicar && seeVacant)

/-- Sufficient local test: fixing seeVacant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vacancyVicarProtection_blocked (judicialOrAdjutantVicar : Bool) :
    vacancyVicarProtection judicialOrAdjutantVicar false = false := by
  cases judicialOrAdjutantVicar <;> decide

/-- §5: confirmation requirement upon succession. -/
def newBishopConfirmationRequired (judicialOrAdjutantVicar : Bool) (newBishopArrived : Bool) : Bool :=
  (judicialOrAdjutantVicar && newBishopArrived)

/-- Sufficient local test: fixing newBishopArrived = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem newBishopConfirmationRequired_blocked (judicialOrAdjutantVicar : Bool) :
    newBishopConfirmationRequired judicialOrAdjutantVicar false = false := by
  cases judicialOrAdjutantVicar <;> decide

end CanonLaw.BookVII.Canon1420
