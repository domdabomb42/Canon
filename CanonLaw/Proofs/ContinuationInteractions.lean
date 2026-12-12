import CanonLaw.BookI.Canon97
import CanonLaw.BookIV.Canon842
import CanonLaw.BookIV.Canon889
import CanonLaw.BookIV.Canon966
import CanonLaw.BookIV.Canon976
import CanonLaw.BookIV.Canon977
import CanonLaw.BookIV.Canon1085
import CanonLaw.BookIV.Canon1116
import CanonLaw.BookIV.Canon1141
import CanonLaw.BookV.Canon1277
import CanonLaw.BookV.Canon1281
import CanonLaw.BookV.Canon1292
import CanonLaw.BookVI.Canon1321
import CanonLaw.BookVI.Canon1323
import CanonLaw.BookVI.Canon1324
import CanonLaw.BookVII.Canon1598
import CanonLaw.BookVII.Canon1620
import CanonLaw.BookVII.Canon1641
import CanonLaw.BookVII.Canon1643
import CanonLaw.BookVII.Canon1679
import CanonLaw.BookVII.Canon1682
import CanonLaw.BookVII.Canon1683
import CanonLaw.BookVII.Canon1687
import CanonLaw.BookVII.Canon1712
import CanonLaw.BookVII.Canon1720
import CanonLaw.BookVII.Canon1734
import CanonLaw.BookVII.Canon1737
import CanonLaw.BookVII.Canon1747
import CanonLaw.BookVII.Canon1752

namespace CanonLaw.ContinuationInteractions
open CanonLaw.BookI CanonLaw.BookIV CanonLaw.BookV CanonLaw.BookVI CanonLaw.BookVII

/-- Confirmation capacity implies the common baptism gate, not conversely. -/
theorem confirmation_implies_baptism (baptized notConfirmed : Bool)
    (h : Canon889.recipientCapacity baptized notConfirmed = true) :
    Canon842.otherSacramentValidityGate baptized = true := by
  cases baptized <;> cases notConfirmed <;> simp_all [Canon889.recipientCapacity, Canon842.otherSacramentValidityGate]

theorem baptism_not_confirmation_capacity :
    Canon842.otherSacramentValidityGate true = true ∧
    Canon889.recipientCapacity true false = false := by decide

/-- Death-danger faculty supplies the ordinary faculty gate even if no ordinary
    faculty exists. The accomplice-specific invalidity ground is also absent. -/
theorem death_danger_faculty (ordinaryFaculty accomplice : Bool) :
    Canon966.absolutionMinisterValidityGate true
      (ordinaryFaculty || Canon976.deathAbsolutionFaculty true true) = true ∧
    Canon977.accompliceInvalidity accomplice false = false := by
  cases ordinaryFaculty <;> cases accomplice <;> decide

/-- The extraordinary form does not remove an independent prior-bond impediment. -/
theorem extraordinary_form_not_bond_dispensation :
    Canon1116.witnessOnlyException true true true false 2 = true ∧
    Canon1085.priorBondInvalidity true = true ∧
    Canon1141.humanDissolutionBar true true true = true := by decide

/-- The three requirements concern different legal predicates, not interchangeable permissions. -/
theorem administration_consent_not_alienation_permission :
    Canon1277.extraordinaryAdministrationConsentGate true true = true ∧
    Canon1281.extraordinaryActInvalidity true true = true ∧
    Canon1292.holySeeAlienationPermissionRequired true false false = true := by decide

/-- Candidate automatic sanction screen; not a judgment of guilt or punishment.
    All inputs refer to one offence and offender; other exceptions supplied. -/
def automaticSanctionScreen (age : Nat)
    (offenceGround externalViolation graveImputability culpableOrMalicious
     otherExemption otherMitigation : Bool) : Bool :=
  offenceGround && Canon1321.punishmentNecessaryGate externalViolation graveImputability culpableOrMalicious &&
  !(Canon1323.ageExemption age || otherExemption) &&
  !(Canon1324.automaticPenaltyExcluded (Canon1324.minorMitigation age || otherMitigation))

theorem other_mitigation_blocks_automatic (age : Nat)
    (offence externalViolation imputability culpability exemption : Bool) :
    automaticSanctionScreen age offence externalViolation imputability culpability exemption true = false := by
  simp [automaticSanctionScreen, Canon1324.automaticPenaltyExcluded]

/-- Concrete boundary cases demonstrate exemption versus mitigation. -/
theorem minor_penal_boundary :
    Canon1323.ageExemption 15 = true ∧
    Canon1323.ageExemption 16 = false ∧
    Canon1324.minorMitigation 16 = true ∧
    Canon1324.minorMitigation 17 = true ∧
    Canon97.major 18 = true ∧
    automaticSanctionScreen 15 true true true true false false = false ∧
    automaticSanctionScreen 17 true true true true false false = false ∧
    automaticSanctionScreen 18 true true true true false false = true := by decide

/-- Judicial restriction on access cannot excuse denial of the defense right. -/
theorem defense_denial_not_disclosure_exception (publicGood graveDanger : Bool) :
    Canon1598.restrictedActDisclosureGate publicGood graveDanger false = false ∧
    Canon1620.defenseDenialIrremediableNullity true = true := by
  cases publicGood <;> cases graveDanger <;> decide

/-- Executory marriage judgment and non-finality of status cases can coexist.
    No second ordination-nullity judgment follows from a marriage judgment. -/
theorem marriage_executory_not_res_judicata :
    Canon1679.firstNullitySentenceExecutiveGate true true true = true ∧
    Canon1682.priorBondProceduralBarLifted true false = true ∧
    Canon1643.statusCaseFinalityBar true = true ∧
    Canon1641.concordantSentenceFinalityGround true true true true false = false ∧
    Canon1712.clericalStateLoss false = false := by decide

/-- Admission to the briefer process does not itself establish moral certainty. -/
theorem briefer_track_not_affirmative_sentence :
    Canon1683.brieferProcessGate true false true true = true ∧
    Canon1687.bishopNullityDecisionGate true true true false = false ∧
    Canon1687.ordinaryReferralDuty true false = true := by decide

/-- Even a certainly established delict is not sufficient for an extrajudicial
    decree where neither the defense opportunity nor the statutory exception holds. -/
theorem extrajudicial_defense_required (assessors action reasons norms : Bool) :
    Canon1720.extrajudicialDecreeGate false false assessors true action reasons norms = false := by
  cases assessors <;> cases action <;> cases reasons <;> cases norms <;> decide

/-- Different clocks: a 12-useful-day interval fails the prior petition window
    but fits the recourse window. Their starting dates need not coincide. -/
theorem administrative_clock_distinction :
    Canon1734.priorPetitionTimeliness 10 = true ∧
    Canon1734.priorPetitionTimeliness 12 = false ∧
    Canon1737.recourseTimeliness 12 = true ∧
    Canon1737.recourseTimeliness 16 = false := by decide

/-- Canon 1752 applies c1747 to transfer proceedings. The supplied candidate
    review gate cannot approve an outcome known to violate c1747. -/
theorem transfer_equity_does_not_waive_1747 (equity souls : Bool) :
    Canon1747.replacementPastorBar true = true ∧
    Canon1752.transferReviewGate true false equity souls = false := by
  cases equity <;> cases souls <;> decide

end CanonLaw.ContinuationInteractions
