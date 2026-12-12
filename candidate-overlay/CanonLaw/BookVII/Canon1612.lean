import Std

namespace CanonLaw.BookVII.Canon1612

/- Canon 1612: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: signature requirements. -/
def sentenceSignatureGate (judgeOrAllCollegeJudgesSigned : Bool) (notarySigned : Bool) : Bool :=
  (judgeOrAllCollegeJudgesSigned && notarySigned)

/-- Sufficient local test: fixing notarySigned = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sentenceSignatureGate_blocked (judgeOrAllCollegeJudgesSigned : Bool) :
    sentenceSignatureGate judgeOrAllCollegeJudgesSigned false = false := by
  cases judgeOrAllCollegeJudgesSigned <;> decide

/-- p1: Identifications as applicable, not universal requirement that every role exists. -/
def sentenceParticipantsIdentificationGate (invocation : Bool) (judgeOrTribunal : Bool) (parties : Bool) (procurators : Bool) (involvedOfficialsIdentified : Bool) : Bool :=
  (invocation && judgeOrTribunal && parties && procurators && involvedOfficialsIdentified)

/-- Sufficient local test: fixing involvedOfficialsIdentified = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sentenceParticipantsIdentificationGate_blocked (invocation : Bool) (judgeOrTribunal : Bool) (parties : Bool) (procurators : Bool) :
    sentenceParticipantsIdentificationGate invocation judgeOrTribunal parties procurators false = false := by
  cases invocation <;> cases judgeOrTribunal <;> cases parties <;> cases procurators <;> decide

/-- p2: Recital content. -/
def sentenceFactsAndDoubtsGate (factsBrieflyRelated : Bool) (partyConclusions : Bool) (formulaDoubts : Bool) : Bool :=
  (factsBrieflyRelated && partyConclusions && formulaDoubts)

/-- Sufficient local test: fixing formulaDoubts = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sentenceFactsAndDoubtsGate_blocked (factsBrieflyRelated : Bool) (partyConclusions : Bool) :
    sentenceFactsAndDoubtsGate factsBrieflyRelated partyConclusions false = false := by
  cases factsBrieflyRelated <;> cases partyConclusions <;> decide

/-- p3: Order of sections. -/
def sentenceReasonsBeforeDispositiveGate (reasonsBeforeDispositive : Bool) : Bool :=
  reasonsBeforeDispositive

/-- Required final contents; do not equate every omission with irremediable nullity. -/
def sentenceClosingContentsGate (date : Bool) (place : Bool) (judgeOrAllJudgesSigned : Bool) (notarySigned : Bool) : Bool :=
  (date && place && judgeOrAllJudgesSigned && notarySigned)

/-- Sufficient local test: fixing notarySigned = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sentenceClosingContentsGate_blocked (date : Bool) (place : Bool) (judgeOrAllJudgesSigned : Bool) :
    sentenceClosingContentsGate date place judgeOrAllJudgesSigned false = false := by
  cases date <;> cases place <;> cases judgeOrAllJudgesSigned <;> decide

end CanonLaw.BookVII.Canon1612
