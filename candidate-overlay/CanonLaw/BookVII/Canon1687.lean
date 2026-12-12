import Std

namespace CanonLaw.BookVII.Canon1687

/- Canon 1687: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: affirmative judgment route; otherwise refer to ordinary process. -/
def bishopNullityDecisionGate (bishopDecides : Bool) (instructorAndAssessorConsulted : Bool) (observationsConsidered : Bool) (moralCertainty : Bool) : Bool :=
  (bishopDecides && instructorAndAssessorConsulted && observationsConsidered && moralCertainty)

/-- Sufficient local test: fixing moralCertainty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopNullityDecisionGate_blocked (bishopDecides : Bool) (instructorAndAssessorConsulted : Bool) (observationsConsidered : Bool) :
    bishopNullityDecisionGate bishopDecides instructorAndAssessorConsulted observationsConsidered false = false := by
  cases bishopDecides <;> cases instructorAndAssessorConsulted <;> cases observationsConsidered <;> decide

/-- §1: lack of moral certainty requires ordinary process. -/
def ordinaryReferralDuty (brieferProcess : Bool) (moralCertainty : Bool) : Bool :=
  (brieferProcess && (!moralCertainty))

/-- Sufficient local test: fixing moralCertainty = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryReferralDuty_blocked (brieferProcess : Bool) :
    ordinaryReferralDuty brieferProcess true = false := by
  cases brieferProcess <;> decide

/-- §1: affirmative sentence route with procedural safeguards. -/
def brieferSentenceGate (diocesanBishop : Bool) (actsReceived : Bool) (instructorAndAssessorConsulted : Bool) (defenderObservationsConsidered : Bool) (partyBriefsIfAnyConsidered : Bool) (moralCertaintyNullity : Bool) : Bool :=
  (diocesanBishop && actsReceived && instructorAndAssessorConsulted && defenderObservationsConsidered && partyBriefsIfAnyConsidered && moralCertaintyNullity)

/-- Sufficient local test: fixing moralCertaintyNullity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem brieferSentenceGate_blocked (diocesanBishop : Bool) (actsReceived : Bool) (instructorAndAssessorConsulted : Bool) (defenderObservationsConsidered : Bool) (partyBriefsIfAnyConsidered : Bool) :
    brieferSentenceGate diocesanBishop actsReceived instructorAndAssessorConsulted defenderObservationsConsidered partyBriefsIfAnyConsidered false = false := by
  cases diocesanBishop <;> cases actsReceived <;> cases instructorAndAssessorConsulted <;> cases defenderObservationsConsidered <;> cases partyBriefsIfAnyConsidered <;> decide

/-- §2: reasons and full sentence communicated promptly. -/
def sentenceCommunicationDuty (brieferSentenceIssued : Bool) : Bool :=
  brieferSentenceIssued

/-- §4: initial rejection by decree. -/
def manifestDilatoryAppealRejection (competentAppellateAuthority : Bool) (appealClearlyDilatory : Bool) : Bool :=
  (competentAppellateAuthority && appealClearlyDilatory)

/-- Sufficient local test: fixing appealClearlyDilatory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem manifestDilatoryAppealRejection_blocked (competentAppellateAuthority : Bool) :
    manifestDilatoryAppealRejection competentAppellateAuthority false = false := by
  cases competentAppellateAuthority <;> decide

/-- §4: ordinary second-instance route. -/
def admittedAppealOrdinaryRoute (brieferProcessAppeal : Bool) (admitted : Bool) : Bool :=
  (brieferProcessAppeal && admitted)

/-- Sufficient local test: fixing admitted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem admittedAppealOrdinaryRoute_blocked (brieferProcessAppeal : Bool) :
    admittedAppealOrdinaryRoute brieferProcessAppeal false = false := by
  cases brieferProcessAppeal <;> decide

/-- p3: Special appellate destination; Rota route to be evaluated separately. -/
def metropolitanRenderedAppealSeniorSuffragan (metropolitanRenderedSentence : Bool) (seniorSuffraganForum : Bool) : Bool :=
  (metropolitanRenderedSentence && seniorSuffraganForum)

/-- Sufficient local test: fixing seniorSuffraganForum = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem metropolitanRenderedAppealSeniorSuffragan_blocked (metropolitanRenderedSentence : Bool) :
    metropolitanRenderedAppealSeniorSuffragan metropolitanRenderedSentence false = false := by
  cases metropolitanRenderedSentence <;> decide

/-- p3: Special local appellate forum. -/
def otherIndependentBishopAppealForum (bishopNoSuperiorBelowPope : Bool) (stablySelectedBishopForum : Bool) : Bool :=
  (bishopNoSuperiorBelowPope && stablySelectedBishopForum)

/-- Sufficient local test: fixing stablySelectedBishopForum = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherIndependentBishopAppealForum_blocked (bishopNoSuperiorBelowPope : Bool) :
    otherIndependentBishopAppealForum bishopNoSuperiorBelowPope false = false := by
  cases bishopNoSuperiorBelowPope <;> decide

end CanonLaw.BookVII.Canon1687
