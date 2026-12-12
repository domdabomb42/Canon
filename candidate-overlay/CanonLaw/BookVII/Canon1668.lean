import Std

namespace CanonLaw.BookVII.Canon1668

/- Canon 1668: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: decision may defer up to fifth useful day. -/
def decisionDeferralGate (difficultyOrJustCause : Bool) (usefulDays : Nat) : Bool :=
  (difficultyOrJustCause && (decide (usefulDays ≤ 5)))

/-- p1: Immediate private decision and dispositive reading, subject to paragraph 2. -/
def oralImmediateDecisionDuty (hearingCompleted : Bool) (instructionNeedsSupplement : Bool) (otherImpediment : Bool) : Bool :=
  (hearingCompleted && (!(instructionNeedsSupplement || otherImpediment)))

/-- Sufficient local test: fixing otherImpediment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oralImmediateDecisionDuty_blocked (hearingCompleted : Bool) (instructionNeedsSupplement : Bool) :
    oralImmediateDecisionDuty hearingCompleted instructionNeedsSupplement true = false := by
  cases hearingCompleted <;> cases instructionNeedsSupplement <;> decide

/-- p3: Ordinary fifteen day communication norm, not validity boundary. -/
def oralFullSentenceCommunicationNorm (oralSentence : Bool) (days : Nat) : Bool :=
  (oralSentence && (decide (days ≤ 15)))

end CanonLaw.BookVII.Canon1668
