import CanonLaw.BookIV.Canon868
import CanonLaw.BookIV.Canon1108
import CanonLaw.BookIV.Canon1112
import CanonLaw.BookIV.Canon1127
import CanonLaw.BookVII.Canon1614
import CanonLaw.BookVII.Canon1620
import CanonLaw.BookVII.Canon1622
import CanonLaw.BookVII.Canon1683
import CanonLaw.BookVII.Canon1687

namespace CanonLaw.Review.BooksIVVII
open CanonLaw.BookIV CanonLaw.BookVII

/-- Local baptism decision, not a comprehensive validity judgment. The ordinary
    route and exceptional routes must not be confused with one another. -/
def infantRoute (consent hope danger christianParents request inaccessible : Bool) : Bool :=
  Canon868.ordinaryInfantBaptismLiceityConditions consent hope ||
  Canon868.deathException true danger ||
  Canon868.nonCatholicInfantExceptionalRoute christianParents request inaccessible

theorem emergencyBaptismRoute (consent hope christianParents request inaccessible : Bool) :
    infantRoute consent hope true christianParents request inaccessible = true := by
  cases consent <;> cases hope <;> cases christianParents <;> cases request <;> cases inaccessible <;> decide

theorem ordinaryDeferralDoesNotOverrideEmergency (hopeMissing special : Bool) :
    Canon868.infantDeferralSubjectToExceptions true hopeMissing true special = false := by
  cases hopeMissing <;> cases special <;> decide

theorem noRouteWithoutConsentDangerOrSpecialGrant (hope : Bool) :
    infantRoute false hope false false false false = false := by
  cases hope <;> decide

/-- Ordinary assisted form only; does not purport to decide exceptional form,
    the marriage bond, consent, or impediments. -/
def assistedFormGate (competent : Bool) (witnesses : Nat) (eastern priest : Bool) : Bool :=
  Canon1108.ordinaryFormGate competent witnesses &&
  !Canon1108.easternMarriageAssistantInvalidity eastern (!priest)

theorem easternNonPriestFailsAssistedForm (competent : Bool) (witnesses : Nat) :
    assistedFormGate competent witnesses true false = false := by
  simp [assistedFormGate, Canon1108.easternMarriageAssistantInvalidity, Canon1108.ordinaryFormGate]

theorem layDelegationDoesNotRemoveEasternRestriction :
    Canon1112.layAssistanceDelegationGate true true true true = true ∧
    assistedFormGate true 2 true false = false := by decide

theorem ordinaryTwoWitnessRoutePossible : assistedFormGate true 2 false false = true := by decide

/-- Independent legal defects. Publication is not modeled as a cure. -/
structure SentenceDefects where
  absoluteIncompetence : Bool
  defenseDenied : Bool
  missingReasons : Bool
  wrongNumberJudges : Bool
  deriving DecidableEq, Repr

def selectedIrremediableGrounds (d : SentenceDefects) : Bool :=
  Canon1620.absoluteIncompetenceIrremediableNullity d.absoluteIncompetence ||
  Canon1620.defenseDenialIrremediableNullity d.defenseDenied

def selectedRemediableGrounds (d : SentenceDefects) : Bool :=
  Canon1622.missingReasonsRemediableNullity d.missingReasons ||
  Canon1622.illegitimateJudgeNumberNullity d.wrongNumberJudges

theorem defenseDenialSurvivesPublication :
    Canon1614.sentenceForcePublicationGate true = true ∧
    selectedIrremediableGrounds ⟨false,true,false,false⟩ = true := by decide

theorem wrongNumberNotSameAsAbsoluteIncompetence :
    selectedRemediableGrounds ⟨false,false,false,true⟩ = true ∧
    selectedIrremediableGrounds ⟨false,false,false,true⟩ = false := by decide

theorem groundsCanCoexist :
    selectedRemediableGrounds ⟨false,true,true,false⟩ = true ∧
    selectedIrremediableGrounds ⟨false,true,true,false⟩ = true := by decide

theorem brieferEligibilityNotAffirmativeJudgment :
    Canon1683.brieferProcessGate true false true true = true ∧
    Canon1687.brieferSentenceGate true true true true true false = false ∧
    Canon1687.ordinaryReferralDuty true false = true := by decide
end CanonLaw.Review.BooksIVVII
