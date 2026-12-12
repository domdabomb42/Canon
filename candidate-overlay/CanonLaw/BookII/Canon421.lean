import Std

namespace CanonLaw.BookII.Canon421

/- Canon 421: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: eight-day default; deadline computation external. -/
def metropolitanDesignationGate (seeVacant : Bool) (electionDeadlinePassed : Bool) (legitimateElection : Bool) (metropolitanSeeVacant : Bool) : Bool :=
  (seeVacant && electionDeadlinePassed && (!legitimateElection) && (!metropolitanSeeVacant))

/-- Sufficient local test: fixing metropolitanSeeVacant = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem metropolitanDesignationGate_blocked (seeVacant : Bool) (electionDeadlinePassed : Bool) (legitimateElection : Bool) :
    metropolitanDesignationGate seeVacant electionDeadlinePassed legitimateElection true = false := by
  cases seeVacant <;> cases electionDeadlinePassed <;> cases legitimateElection <;> decide

/-- [p1] Eight days from receipt, not from death; lawful election required. -/
def administratorElectionDeadlineDuty (consultors : Bool) (receivedVacancyNotice : Bool) (noSpecial502Provision : Bool) : Bool :=
  (consultors && receivedVacancyNotice && noSpecial502Provision)

/-- Sufficient local test: fixing noSpecial502Provision = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorElectionDeadlineDuty_blocked (consultors : Bool) (receivedVacancyNotice : Bool) :
    administratorElectionDeadlineDuty consultors receivedVacancyNotice false = false := by
  cases consultors <;> cases receivedVacancyNotice <;> decide

/-- [p2] Fallback if metropolitan church vacant. -/
def seniorSuffraganDesignationGate (noTimelyLegitimateElection : Bool) (metropolitanSeeVacant : Bool) (seniorSuffraganByPromotion : Bool) : Bool :=
  (noTimelyLegitimateElection && metropolitanSeeVacant && seniorSuffraganByPromotion)

/-- Sufficient local test: fixing seniorSuffraganByPromotion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem seniorSuffraganDesignationGate_blocked (noTimelyLegitimateElection : Bool) (metropolitanSeeVacant : Bool) :
    seniorSuffraganDesignationGate noTimelyLegitimateElection metropolitanSeeVacant false = false := by
  cases noTimelyLegitimateElection <;> cases metropolitanSeeVacant <;> decide

end CanonLaw.BookII.Canon421
