import CanonLaw.BookIV.Canon842
import CanonLaw.BookIV.Canon849
import CanonLaw.BookIV.Canon919
import CanonLaw.BookIV.Canon961
import CanonLaw.BookIV.Canon1091
import CanonLaw.BookIV.Canon1145
import CanonLaw.BookVII.Canon1433
import CanonLaw.BookVII.Canon1496
import CanonLaw.BookVII.Canon1548
import CanonLaw.BookVII.Canon1550
import CanonLaw.BookVII.Canon1608
import CanonLaw.BookVII.Canon1647

namespace CanonLaw.Review.BacklogIVVII
open CanonLaw.BookIV CanonLaw.BookVII

/-- Symbolic doctrinal consequences of valid baptism in c.849, not claims of
    independent theological proof. Actual sacramental validity is an input. -/
inductive BaptismEffect where
  | liberationFromSin | rebirth | configurationToChrist | incorporationInChurch | indelibleCharacter
  deriving DecidableEq, Repr

def baptismEffect (validBaptism : Bool) (_effect : BaptismEffect) : Bool := validBaptism

theorem validBaptismHasEveryListedEffect (e : BaptismEffect) : baptismEffect true e = true := rfl

theorem desireDoesNotEstablishActualBaptism :
    Canon849.baptismSalvificNecessityDescription false true = true ∧
    Canon842.otherSacramentValidityGate false = false := by decide

/-- c.899 describes the action, presence, offering and spiritual nourishment;
    this classification is conditional upon a celebration of the Eucharist. -/
inductive EucharisticDescription where
  | christAndChurchAction | substantialPresence | offeringToFather | spiritualFood
  deriving DecidableEq, Repr

def eucharisticDescription (celebration : Bool) (_d : EucharisticDescription) : Bool := celebration

theorem eucharisticOfferingIsAmongDescriptions :
    eucharisticDescription true .offeringToFather = true := rfl

/-- Confessional knowledge is incapable of serving as evidence even when a
    discretionary hearing could otherwise be permitted under c.1550 §1. -/
def witnessHearingGate (age : Nat) (limited expediencyDecree participant confessionalKnowledge : Bool) : Bool :=
  (!Canon1550.ordinaryWitnessExclusion age limited || expediencyDecree) &&
  !participant && !confessionalKnowledge

def responseDuty (legitimatelyQuestioned secrecy harm : Bool) : Bool :=
  legitimatelyQuestioned && !Canon1548.respondingWitnessExemption secrecy harm

theorem confessionalBarOverridesDecree : witnessHearingGate 10 false true false true = false := by decide

theorem ordinaryMinorMayBeHeardByDecree : witnessHearingGate 10 false true false false = true := by decide

theorem exemptionNotIncapacity : witnessHearingGate 30 false false false false = true ∧
    responseDuty true true false = false := by decide

theorem inabilityToRespondNotPermissionToLie : responseDuty true false false = true ∧
    responseDuty true true false = false := by decide

/-- §4 specifies the disposition when certainty about the claim is absent,
    rather than authorizing an affirmative finding without proof. -/
inductive CertaintyDisposition where
  | meritsAssessment | claimUnestablished | favorOfLaw
  deriving DecidableEq, Repr

def certaintyDisposition (certain favorOfLaw : Bool) : CertaintyDisposition :=
  if certain then .meritsAssessment else if favorOfLaw then .favorOfLaw else .claimUnestablished

theorem ordinaryUncertaintyDoesNotProveClaim : certaintyDisposition false false = .claimUnestablished := rfl

theorem favoredUncertaintyFollowsFavorOfLaw : certaintyDisposition false true = .favorOfLaw := rfl

theorem dispositionsAgreeWith1608 (favor : Bool) :
    (certaintyDisposition false favor = .favorOfLaw) ↔
    Canon1608.favorOfLawJudgmentDuty false favor = true := by cases favor <;> decide

theorem necessityDoesNotAriseFromCrowdAlone :
    Canon961.generalAbsolutionExceptionGate false false true true true true = false := by decide

theorem deathRouteDoesNotRequireCrowdDetermination :
    Canon961.generalAbsolutionExceptionGate true true false false false false = true := by decide

theorem directLineNoDispensationInput : Canon1091.directConsanguinityInvalidity true = true := by decide

theorem privateInterrogationCanBeValidWithoutLicitness :
    Canon1145.privateInterrogationValidityGate true = true ∧
    Canon1145.privateInterrogationLiceityGate true false = false := by decide

theorem cureRequiresMoreThanOpportunityWithoutInspection :
    Canon1433.uncitedOfficialActsNull true true false false true = true := by decide

theorem actualParticipationCuresCitationDefect :
    Canon1433.uncitedOfficialActsNull true true true false false = false := by decide

theorem securityExceptionBlocksSequestration :
    Canon1496.sequestrationWith1498Exception true true true true true = false := by decide

theorem restitutionNotAutomaticStayAfterExecutionBegins :
    Canon1647.restitutioInitialExecutionSuspension true true = false := by decide
end CanonLaw.Review.BacklogIVVII
