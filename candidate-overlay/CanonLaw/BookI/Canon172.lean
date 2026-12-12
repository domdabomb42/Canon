import Std

namespace CanonLaw.BookI.Canon172

/- Canon 172: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: required vote characteristics; other disqualifications separate. -/
def voteValidityGate (free : Bool) (secret : Bool) (certain : Bool) (absolute : Bool) (determined : Bool) : Bool :=
  (free && secret && certain && absolute && determined)

/-- Sufficient local test: fixing determined = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem voteValidityGate_blocked (free : Bool) (secret : Bool) (certain : Bool) (absolute : Bool) :
    voteValidityGate free secret certain absolute false = false := by
  cases free <;> cases secret <;> cases certain <;> cases absolute <;> decide

/-- §1 n.1: coercion toward certain candidate(s), invalid vote. -/
def coercedVoteInvalidity (directOrIndirect : Bool) (graveFearOrMalice : Bool) (coercedChoice : Bool) : Bool :=
  (directOrIndirect && graveFearOrMalice && coercedChoice)

/-- Sufficient local test: fixing coercedChoice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem coercedVoteInvalidity_blocked (directOrIndirect : Bool) (graveFearOrMalice : Bool) :
    coercedVoteInvalidity directOrIndirect graveFearOrMalice false = false := by
  cases directOrIndirect <;> cases graveFearOrMalice <;> decide

/-- §2: condition treated as not attached. -/
def voteConditionDisregarded (conditionAttachedBeforeElection : Bool) : Bool :=
  conditionAttachedBeforeElection

end CanonLaw.BookI.Canon172
