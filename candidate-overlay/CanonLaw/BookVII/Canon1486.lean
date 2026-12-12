import Std

namespace CanonLaw.BookVII.Canon1486

/- Canon 1486: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: effective removal notice. -/
def removalEffectGate (representativeInformed : Bool) (issueJoined : Bool) (judgeAndOtherPartyInformed : Bool) : Bool :=
  (representativeInformed && ((!issueJoined) || judgeAndOtherPartyInformed))

/-- Sufficient local test: fixing representativeInformed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem removalEffectGate_blocked (issueJoined : Bool) (judgeAndOtherPartyInformed : Bool) :
    removalEffectGate false issueJoined judgeAndOtherPartyInformed = false := by
  cases issueJoined <;> cases judgeAndOtherPartyInformed <;> decide

/-- Sufficient local test: fixing representativeInformed = true, judgeAndOtherPartyInformed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem removalEffectGate_sufficient (issueJoined : Bool) :
    removalEffectGate true issueJoined true = true := by
  cases issueJoined <;> decide

/-- p2: Continuing right and duty. -/
def procuratorAppealDutyAfterSentence (definitiveSentence : Bool) (principalRefusesAppeal : Bool) : Bool :=
  (definitiveSentence && (!principalRefusesAppeal))

/-- Sufficient local test: fixing principalRefusesAppeal = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem procuratorAppealDutyAfterSentence_blocked (definitiveSentence : Bool) :
    procuratorAppealDutyAfterSentence definitiveSentence true = false := by
  cases definitiveSentence <;> decide

end CanonLaw.BookVII.Canon1486
