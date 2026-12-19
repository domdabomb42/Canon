import Std

namespace CanonLaw.BookVII.Canon1677

/- Canon 1677: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: qualified participants' inspection right. -/
def inspectionRight (bondDefender : Bool) (representative : Bool) (involvedPromoter : Bool) : Bool :=
  (bondDefender || representative || involvedPromoter)

/- Sufficient local test: fixing involvedPromoter = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem inspectionRight_sufficient (bondDefender : Bool) (representative : Bool) :
    inspectionRight bondDefender representative true = true := by
  cases bondDefender <;> cases representative <;> decide

/-- p1i1: Examination presence right subject to 1559. -/
def officialExaminationPresenceRight (bondDefenderOrPartyRepresentativeOrInvolvedPromoter : Bool) (restriction1559 : Bool) : Bool :=
  (bondDefenderOrPartyRepresentativeOrInvolvedPromoter && (!restriction1559))

/- Sufficient local test: fixing restriction1559 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officialExaminationPresenceRight_blocked (bondDefenderOrPartyRepresentativeOrInvolvedPromoter : Bool) :
    officialExaminationPresenceRight bondDefenderOrPartyRepresentativeOrInvolvedPromoter true = false := by
  cases bondDefenderOrPartyRepresentativeOrInvolvedPromoter <;> decide

/-- p1i2: Acts even unpublished and party documents. -/
def officialActsInspectionRight (bondDefenderOrPartyRepresentativeOrInvolvedPromoter : Bool) : Bool :=
  bondDefenderOrPartyRepresentativeOrInvolvedPromoter

/-- p2: Parties cannot attend specified examination. -/
def partiesExaminationPresenceBar (party : Bool) (examination1677p1i1 : Bool) : Bool :=
  (party && examination1677p1i1)

/- Sufficient local test: fixing examination1677p1i1 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem partiesExaminationPresenceBar_blocked (party : Bool) :
    partiesExaminationPresenceBar party false = false := by
  cases party <;> decide

/-- 2015 attendance at parties/witnesses/experts examinations. -/
def marriageExaminationAttendanceRight (bondDefender : Bool) (representative : Bool) (involvedPromoter : Bool) (permittedUnder1559 : Bool) : Bool :=
  ((bondDefender || representative || involvedPromoter) && permittedUnder1559)

/- Sufficient local test: fixing permittedUnder1559 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageExaminationAttendanceRight_blocked (bondDefender : Bool) (representative : Bool) (involvedPromoter : Bool) :
    marriageExaminationAttendanceRight bondDefender representative involvedPromoter false = false := by
  cases bondDefender <;> cases representative <;> cases involvedPromoter <;> decide

/- Sufficient local test: fixing involvedPromoter = true, permittedUnder1559 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageExaminationAttendanceRight_sufficient (bondDefender : Bool) (representative : Bool) :
    marriageExaminationAttendanceRight bondDefender representative true true = true := by
  cases bondDefender <;> cases representative <;> decide

/-- 2015 access to acts even unpublished and submitted documents. -/
def marriageUnpublishedActsInspectionRight (bondDefender : Bool) (representative : Bool) (involvedPromoter : Bool) : Bool :=
  (bondDefender || representative || involvedPromoter)

/- Sufficient local test: fixing involvedPromoter = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageUnpublishedActsInspectionRight_sufficient (bondDefender : Bool) (representative : Bool) :
    marriageUnpublishedActsInspectionRight bondDefender representative true = true := by
  cases bondDefender <;> cases representative <;> decide

/-- Original 1983 §3: a doubt formula states the nullity question and its ground(s). -/
structure OriginalDoubtFormulaByCanon1677 where
  asksWhetherNullityIsEstablished : Bool
  identifiesGroundOrGroundsOfChallenge : Bool

def OriginalDoubtFormulaCompleteByCanon1677p3 (c : OriginalDoubtFormulaByCanon1677) : Prop :=
  c.asksWhetherNullityIsEstablished = true /\
    c.identifiesGroundOrGroundsOfChallenge = true

theorem canon1677p3_1983_doubt_formula_requires_question_and_challenged_ground
    (c : OriginalDoubtFormulaByCanon1677) :
    OriginalDoubtFormulaCompleteByCanon1677p3 c ↔
      (c.asksWhetherNullityIsEstablished = true /\
       c.identifiesGroundOrGroundsOfChallenge = true) := by
  rfl

/-- Original 1983 §4: the instruction decree follows the ten-day/no-objection gate. -/
structure OriginalInstructionOrderByCanon1677 where
  tenDaysAfterCitationNotificationElapsed : Bool
  eitherPartyRequestedIssueSession : Bool
  instructionOrderedByNewDecree : Bool

def OriginalCanon1677p4OrderGate (c : OriginalInstructionOrderByCanon1677) : Prop :=
  c.tenDaysAfterCitationNotificationElapsed = true /\
    c.eitherPartyRequestedIssueSession = false /\
    c.instructionOrderedByNewDecree = true

theorem canon1677p4_1983_instruction_order_gate_is_ten_days_and_no_session_request
    (c : OriginalInstructionOrderByCanon1677) :
    OriginalCanon1677p4OrderGate c ↔
      (c.tenDaysAfterCitationNotificationElapsed = true /\
       c.eitherPartyRequestedIssueSession = false /\
       c.instructionOrderedByNewDecree = true) := by
  rfl

end CanonLaw.BookVII.Canon1677
