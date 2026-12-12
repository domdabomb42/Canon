import Std

namespace CanonLaw.BookI.Canon171

/- Canon 171: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1–2: disqualified person's vote null, not necessarily whole election. -/
def voteNullity (incapableHumanAct : Bool) (noActiveVoice : Bool) (qualifyingExcommunication : Bool) (notoriousDefection : Bool) : Bool :=
  (incapableHumanAct || noActiveVoice || qualifyingExcommunication || notoriousDefection)

/-- Sufficient local test: fixing notoriousDefection = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem voteNullity_sufficient (incapableHumanAct : Bool) (noActiveVoice : Bool) (qualifyingExcommunication : Bool) :
    voteNullity incapableHumanAct noActiveVoice qualifyingExcommunication true = true := by
  cases incapableHumanAct <;> cases noActiveVoice <;> cases qualifyingExcommunication <;> decide

/-- §2: decisive invalid vote defeats election. -/
def electionFailureFromVote (disqualifiedVote : Bool) (decisiveForRequiredTotal : Bool) : Bool :=
  (disqualifiedVote && decisiveForRequiredTotal)

/-- Sufficient local test: fixing decisiveForRequiredTotal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem electionFailureFromVote_blocked (disqualifiedVote : Bool) :
    electionFailureFromVote disqualifiedVote false = false := by
  cases disqualifiedVote <;> decide

/-- §1 n.1: vote disqualification, not automatic election nullity. -/
def incapableHumanActBar (incapableHumanAct : Bool) : Bool :=
  incapableHumanAct

/-- §1 n.2: vote disqualification. -/
def noActiveVoiceBar (lacksActiveVoice : Bool) : Bool :=
  lacksActiveVoice

/-- §1 n.3: precise penal status, not any allegation or undeclared penalty. -/
def declaredOrImposedExcommunicationBar (excommunicated : Bool) (imposedOrDeclaredBySentenceOrDecree : Bool) : Bool :=
  (excommunicated && imposedOrDeclaredBySentenceOrDecree)

/-- Sufficient local test: fixing imposedOrDeclaredBySentenceOrDecree = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem declaredOrImposedExcommunicationBar_blocked (excommunicated : Bool) :
    declaredOrImposedExcommunicationBar excommunicated false = false := by
  cases excommunicated <;> decide

/-- §1 n.4: vote disqualification. -/
def notoriousDefectionBar (notoriousDefectionCommunion : Bool) : Bool :=
  notoriousDefectionCommunion

end CanonLaw.BookI.Canon171
