import Std

namespace CanonLaw.BookII.Canon382

/- Canon 382: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: distinguishes old offices from new office. -/
def exerciseNewOfficeProhibited (promotedBishop : Bool) (newOffice : Bool) (notYetPossessed : Bool) : Bool :=
  (promotedBishop && newOffice && notYetPossessed)

/-- Sufficient local test: fixing notYetPossessed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exerciseNewOfficeProhibited_blocked (promotedBishop : Bool) (newOffice : Bool) :
    exerciseNewOfficeProhibited promotedBishop newOffice false = false := by
  cases promotedBishop <;> cases newOffice <;> decide

/-- §2: elapsed months supplied; exact deadline boundary separately adjudicated. -/
def possessionOverdue (promotedBishop : Bool) (months : Nat) (alreadyConsecrated : Bool) (legitimateImpediment : Bool) (possessed : Bool) : Bool :=
  (promotedBishop && (!legitimateImpediment) && (!possessed) && ((alreadyConsecrated && (decide (months > 2))) || ((!alreadyConsecrated) && (decide (months > 4)))))

/-- [p1] Preexisting office exception; not exercise of newly entrusted episcopal office. -/
def previousOfficeExercisePreserved (promotedBishop : Bool) (priorOfficeSameDiocese : Bool) (canon409p2Observed : Bool) : Bool :=
  (promotedBishop && priorOfficeSameDiocese && canon409p2Observed)

/-- Sufficient local test: fixing canon409p2Observed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem previousOfficeExercisePreserved_blocked (promotedBishop : Bool) (priorOfficeSameDiocese : Bool) :
    previousOfficeExercisePreserved promotedBishop priorOfficeSameDiocese false = false := by
  cases promotedBishop <;> cases priorOfficeSameDiocese <;> decide

/-- [p3] Ordinary canonical possession route; presentation by proxy permitted. -/
def establishedDiocesePossessionGate (apostolicLetterShown : Bool) (consultors : Bool) (chancellorPresent : Bool) (eventRecorded : Bool) : Bool :=
  (apostolicLetterShown && consultors && chancellorPresent && eventRecorded)

/-- Sufficient local test: fixing eventRecorded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem establishedDiocesePossessionGate_blocked (apostolicLetterShown : Bool) (consultors : Bool) (chancellorPresent : Bool) :
    establishedDiocesePossessionGate apostolicLetterShown consultors chancellorPresent false = false := by
  cases apostolicLetterShown <;> cases consultors <;> cases chancellorPresent <;> decide

/-- [p3] Special newly erected diocese route. -/
def newDiocesePossessionGate (newDiocese : Bool) (letterCommunicated : Bool) (cathedralClergyAndPeople : Bool) (seniorPresbyterRecords : Bool) : Bool :=
  (newDiocese && letterCommunicated && cathedralClergyAndPeople && seniorPresbyterRecords)

/-- Sufficient local test: fixing seniorPresbyterRecords = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem newDiocesePossessionGate_blocked (newDiocese : Bool) (letterCommunicated : Bool) (cathedralClergyAndPeople : Bool) :
    newDiocesePossessionGate newDiocese letterCommunicated cathedralClergyAndPeople false = false := by
  cases newDiocese <;> cases letterCommunicated <;> cases cathedralClergyAndPeople <;> decide

/-- [p4] Liturgical act recommended, not validity condition. -/
def liturgicalPossessionRecommended (canonicalPossession : Bool) : Bool :=
  canonicalPossession

end CanonLaw.BookII.Canon382
