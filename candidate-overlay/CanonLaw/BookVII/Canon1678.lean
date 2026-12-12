import Std

namespace CanonLaw.BookVII.Canon1678

/- Canon 1678: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: expert evidence requirement subject to futility exception. -/
def expertDuty (impotenceOrPsychicConsentDefect : Bool) (expertiseClearlyUseless : Bool) : Bool :=
  (impotenceOrPsychicConsentDefect && (!expertiseClearlyUseless))

/-- Sufficient local test: fixing expertiseClearlyUseless = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expertDuty_blocked (impotenceOrPsychicConsentDefect : Bool) :
    expertDuty impotenceOrPsychicConsentDefect true = false := by
  cases impotenceOrPsychicConsentDefect <;> decide

/-- §4: preliminary conditions for alternative dispensation route; not actual dispensation. -/
def nonconsummationReferralGate (veryProbableDoubt : Bool) (spousesHeard : Bool) (petitionFromSpouse : Bool) : Bool :=
  (veryProbableDoubt && spousesHeard && petitionFromSpouse)

/-- Sufficient local test: fixing petitionFromSpouse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonconsummationReferralGate_blocked (veryProbableDoubt : Bool) (spousesHeard : Bool) :
    nonconsummationReferralGate veryProbableDoubt spousesHeard false = false := by
  cases veryProbableDoubt <;> cases spousesHeard <;> decide

/-- §1: possible full proof, not mechanical truth; credibility evidence optional. -/
def partyDeclarationsFullProofGate (judgeConsideredAllIndicia : Bool) (contraryWeakeningElements : Bool) : Bool :=
  (judgeConsideredAllIndicia && (!contraryWeakeningElements))

/-- Sufficient local test: fixing contraryWeakeningElements = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem partyDeclarationsFullProofGate_blocked (judgeConsideredAllIndicia : Bool) :
    partyDeclarationsFullProofGate judgeConsideredAllIndicia true = false := by
  cases judgeConsideredAllIndicia <;> decide

/-- §2: one witness can have full evidentiary force in specified circumstances. -/
def singleWitnessFullProofGate (qualifiedOfficialWitness : Bool) (circumstancesSupport : Bool) : Bool :=
  (qualifiedOfficialWitness || circumstancesSupport)

/-- Sufficient local test: fixing circumstancesSupport = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem singleWitnessFullProofGate_sufficient (qualifiedOfficialWitness : Bool) :
    singleWitnessFullProofGate qualifiedOfficialWitness true = true := by
  cases qualifiedOfficialWitness <;> decide

/-- §3: exception to expert requirement; other cases under c.1574. -/
def marriageExpertDuty (impotenceOrPsychicConsentGround : Bool) (expertClearlyUseless : Bool) : Bool :=
  (impotenceOrPsychicConsentGround && (!expertClearlyUseless))

/-- Sufficient local test: fixing expertClearlyUseless = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageExpertDuty_blocked (impotenceOrPsychicConsentGround : Bool) :
    marriageExpertDuty impotenceOrPsychicConsentGround true = false := by
  cases impotenceOrPsychicConsentGround <;> decide

/-- §4: possible suspension and instruction for Apostolic referral; not grant of dissolution. -/
def superRatoReferralRoute (veryProbableNonconsummationDoubt : Bool) (bothPartiesHeard : Bool) (spousePetition : Bool) : Bool :=
  (veryProbableNonconsummationDoubt && bothPartiesHeard && spousePetition)

/-- Sufficient local test: fixing spousePetition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem superRatoReferralRoute_blocked (veryProbableNonconsummationDoubt : Bool) (bothPartiesHeard : Bool) :
    superRatoReferralRoute veryProbableNonconsummationDoubt bothPartiesHeard false = false := by
  cases veryProbableNonconsummationDoubt <;> cases bothPartiesHeard <;> decide

end CanonLaw.BookVII.Canon1678
