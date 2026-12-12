import Std

namespace CanonLaw.BookII.Canon455

/- Canon 455: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: competence and two-thirds of eligible voters. -/
def decreeVotingGate (universalLawAuthorization : Bool) (specialMandate : Bool) (affirmative : Nat) (eligible : Nat) : Bool :=
  ((universalLawAuthorization || specialMandate) && (decide (eligible > 0)) && (decide (affirmative ≤ eligible)) && (decide ((3 * affirmative) ≥ (2 * eligible))))

/-- §§2–3: binding force distinct from enactment. -/
def bindingDecreeGate (validlyEnacted : Bool) (apostolicReview : Bool) (legitimatelyPromulgated : Bool) (effectiveTimeReached : Bool) : Bool :=
  (validlyEnacted && apostolicReview && legitimatelyPromulgated && effectiveTimeReached)

/-- Sufficient local test: fixing effectiveTimeReached = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bindingDecreeGate_blocked (validlyEnacted : Bool) (apostolicReview : Bool) (legitimatelyPromulgated : Bool) :
    bindingDecreeGate validlyEnacted apostolicReview legitimatelyPromulgated false = false := by
  cases validlyEnacted <;> cases apostolicReview <;> cases legitimatelyPromulgated <;> decide

/-- [p1] Either source of competence; distinct from vote validity. -/
def conferenceGeneralDecreeCompetence (universalLawPrescribes : Bool) (specialApostolicMandate : Bool) : Bool :=
  (universalLawPrescribes || specialApostolicMandate)

/-- Sufficient local test: fixing specialApostolicMandate = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conferenceGeneralDecreeCompetence_sufficient (universalLawPrescribes : Bool) :
    conferenceGeneralDecreeCompetence universalLawPrescribes true = true := by
  cases universalLawPrescribes <;> decide

/-- [p3] Conference determines mode and effective time. -/
def conferencePromulgationModeCompetence (conferenceGeneralDecree : Bool) : Bool :=
  conferenceGeneralDecree

/-- [p4] Unanimous consent required to act in name of all; individual competence intact. -/
def conferenceActionForAllGate (noGeneralDecreeCompetence : Bool) (allBishopsConsent : Bool) : Bool :=
  (noGeneralDecreeCompetence && allBishopsConsent)

/-- Sufficient local test: fixing allBishopsConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conferenceActionForAllGate_blocked (noGeneralDecreeCompetence : Bool) :
    conferenceActionForAllGate noGeneralDecreeCompetence false = false := by
  cases noGeneralDecreeCompetence <;> decide

end CanonLaw.BookII.Canon455
