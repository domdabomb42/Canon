import Std

namespace CanonLaw.BookVII.Canon1609

/- Canon 1609: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: may demand transmission of dissent. -/
def dissentTransmissionRight (collegiateJudgeDissents : Bool) (appealMade : Bool) : Bool :=
  (collegiateJudgeDissents && appealMade)

/-- Sufficient local test: fixing appealMade = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dissentTransmissionRight_blocked (collegiateJudgeDissents : Bool) :
    dissentTransmissionRight collegiateJudgeDissents false = false := by
  cases collegiateJudgeDissents <;> decide

/-- p1: Set date and time; normally tribunal office. -/
def collegiateDeliberationSchedulingDuty (collegiateTribunal : Bool) (president : Bool) : Bool :=
  (collegiateTribunal && president)

/-- Sufficient local test: fixing president = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem collegiateDeliberationSchedulingDuty_blocked (collegiateTribunal : Bool) :
    collegiateDeliberationSchedulingDuty collegiateTribunal false = false := by
  cases collegiateTribunal <;> decide

/-- p2: Written law/fact reasons included in secret acts. -/
def judgeWrittenSecretConclusionsDuty (collegiateTribunal : Bool) (judge : Bool) : Bool :=
  (collegiateTribunal && judge)

/-- Sufficient local test: fixing judge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judgeWrittenSecretConclusionsDuty_blocked (collegiateTribunal : Bool) :
    judgeWrittenSecretConclusionsDuty collegiateTribunal false = false := by
  cases collegiateTribunal <;> decide

/-- p3: Relator first then precedence; president leads discussion. -/
def relatorFirstDeliberationDuty (collegiateDeliberation : Bool) : Bool :=
  collegiateDeliberation

/-- p4: May change conclusion. -/
def conclusionWithdrawalPermission (judge : Bool) (deliberation : Bool) : Bool :=
  (judge && deliberation)

/-- Sufficient local test: fixing deliberation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conclusionWithdrawalPermission_blocked (judge : Bool) :
    conclusionWithdrawalPermission judge false = false := by
  cases judge <;> decide

/-- p5: Week maximum subject to further instruction exception. -/
def decisionDeferralGate (firstDiscussionNoDecision : Bool) (days : Nat) (instructionMustComplete : Bool) : Bool :=
  (firstDiscussionNoDecision && ((decide (days ≤ 7)) || instructionMustComplete))

end CanonLaw.BookVII.Canon1609
