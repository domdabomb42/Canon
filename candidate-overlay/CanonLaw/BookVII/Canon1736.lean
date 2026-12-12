import Std

namespace CanonLaw.BookVII.Canon1736

/- Canon 1736: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: suspension ceases by law. -/
def interimSuspensionEnds (interimSuspension : Bool) (recourseNotFiledWithinLimit : Bool) : Bool :=
  (interimSuspension && recourseNotFiledWithinLimit)

/-- Sufficient local test: fixing recourseNotFiledWithinLimit = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interimSuspensionEnds_blocked (interimSuspension : Bool) :
    interimSuspensionEnds interimSuspension false = false := by
  cases interimSuspension <;> decide

/-- §1: petition shares suspensive effect where law so provides. -/
def petitionSuspendsByLaw (priorPetitionUnder1734 : Bool) (recourseSuspendsByLaw : Bool) : Bool :=
  (priorPetitionUnder1734 && recourseSuspendsByLaw)

/-- Sufficient local test: fixing recourseSuspendsByLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem petitionSuspendsByLaw_blocked (priorPetitionUnder1734 : Bool) :
    petitionSuspendsByLaw priorPetitionUnder1734 false = false := by
  cases priorPetitionUnder1734 <;> decide

/-- §2: right to seek, not grant of interim relief. -/
def superiorInterimSuspensionRequestGate (priorPetitionReceived : Bool) (noSuspensionByAuthor : Bool) (elapsedTenDays : Bool) (notAutomaticSuspension : Bool) : Bool :=
  (priorPetitionReceived && noSuspensionByAuthor && elapsedTenDays && notAutomaticSuspension)

/-- Sufficient local test: fixing notAutomaticSuspension = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem superiorInterimSuspensionRequestGate_blocked (priorPetitionReceived : Bool) (noSuspensionByAuthor : Bool) (elapsedTenDays : Bool) :
    superiorInterimSuspensionRequestGate priorPetitionReceived noSuspensionByAuthor elapsedTenDays false = false := by
  cases priorPetitionReceived <;> cases noSuspensionByAuthor <;> cases elapsedTenDays <;> decide

/-- §2: discretionary grant with safeguards. -/
def interimSuspensionGrantGate (superiorCompetent : Bool) (graveCause : Bool) (noHarmToSalvationOfSouls : Bool) : Bool :=
  (superiorCompetent && graveCause && noHarmToSalvationOfSouls)

/-- Sufficient local test: fixing noHarmToSalvationOfSouls = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interimSuspensionGrantGate_blocked (superiorCompetent : Bool) (graveCause : Bool) :
    interimSuspensionGrantGate superiorCompetent graveCause false = false := by
  cases superiorCompetent <;> cases graveCause <;> decide

/-- §3: decide whether to confirm or revoke. -/
def interimSuspensionReviewDuty (suspensionUnderParagraph2 : Bool) (recourseProposed : Bool) : Bool :=
  (suspensionUnderParagraph2 && recourseProposed)

/-- Sufficient local test: fixing recourseProposed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interimSuspensionReviewDuty_blocked (suspensionUnderParagraph2 : Bool) :
    interimSuspensionReviewDuty suspensionUnderParagraph2 false = false := by
  cases suspensionUnderParagraph2 <;> decide

/-- §4: lapse by operation of law. -/
def interimSuspensionLapse (interimSuspensionUnder1Or2 : Bool) (deadlinePassed : Bool) (noTimelyRecourse : Bool) : Bool :=
  (interimSuspensionUnder1Or2 && deadlinePassed && noTimelyRecourse)

/-- Sufficient local test: fixing noTimelyRecourse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interimSuspensionLapse_blocked (interimSuspensionUnder1Or2 : Bool) (deadlinePassed : Bool) :
    interimSuspensionLapse interimSuspensionUnder1Or2 deadlinePassed false = false := by
  cases interimSuspensionUnder1Or2 <;> cases deadlinePassed <;> decide

end CanonLaw.BookVII.Canon1736
