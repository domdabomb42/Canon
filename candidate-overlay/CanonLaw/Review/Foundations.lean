import CanonLaw.BookI.Canon4
import CanonLaw.BookI.Canon5
import CanonLaw.BookI.Canon8
import CanonLaw.BookI.Canon13
import CanonLaw.BookI.Canon14
import CanonLaw.BookI.Canon15
import CanonLaw.BookI.Canon16
import CanonLaw.BookI.Canon20
import CanonLaw.BookI.Canon21
import CanonLaw.BookI.Canon23
import CanonLaw.BookI.Canon24
import CanonLaw.BookI.Canon25
import CanonLaw.BookI.Canon26
import CanonLaw.BookI.Canon31
import CanonLaw.BookI.Canon33
import CanonLaw.BookI.Canon34
import CanonLaw.BookI.Canon38
import CanonLaw.BookI.Canon41
import CanonLaw.BookI.Canon42
import CanonLaw.BookI.Canon53
import CanonLaw.BookI.Canon54
import CanonLaw.BookI.Canon55
import CanonLaw.BookI.Canon56
import CanonLaw.BookI.Canon57
import CanonLaw.BookI.Canon63
import CanonLaw.BookI.Canon67
import CanonLaw.BookI.Canon76
import CanonLaw.BookI.Canon78
import CanonLaw.BookI.Canon82
import CanonLaw.BookI.Canon85
import CanonLaw.BookI.Canon86
import CanonLaw.BookI.Canon87
import CanonLaw.BookI.Canon90
import CanonLaw.BookI.Canon93
import CanonLaw.BookI.Canon97
import CanonLaw.BookI.Canon98
import CanonLaw.BookI.Canon99
import CanonLaw.BookI.Canon102
import CanonLaw.BookI.Canon106
import CanonLaw.BookI.Canon128
import CanonLaw.Core.LocalJudgments

namespace CanonLaw.Review.Foundations

open CanonLaw.BookI

/- Independently supplied legal outcomes. These are finite, provision-scoped
   models, not a global deontic logic. Every classification concerns the
   same subject, object, applicable edition, jurisdiction and moment. -/
inductive TransitionalCustomOutcome where
  | suppressedWithRevivalBar | suppressed | eligibleForTolerance
  | preservedBeyondLaw | governedByExpressProvision | undetermined
  deriving DecidableEq, Repr

/-- c.5: distinguish permission to tolerate from actual exercise of permission.
    `relation` is exclusive, so a single custom cannot be simultaneously
    contrary to law and praeter legem in the same classified respect. -/
inductive RelationToLaw where
  | contrary | beyond | accordingTo | unclassified
  deriving DecidableEq, Repr

structure CustomTransitionFacts where
  priorInForce : Bool
  relation : RelationToLaw
  reprobated : Bool
  expressOther : Bool
  centenary : Bool
  immemorial : Bool
  ordinaryJudgesCannotRemove : Bool
  deriving Repr

def customTransition (f : CustomTransitionFacts) : TransitionalCustomOutcome :=
  if !f.priorInForce then .undetermined else
    match f.relation with
    | .contrary =>
        if f.reprobated then .suppressedWithRevivalBar
        else if f.expressOther then .governedByExpressProvision
        else if (f.centenary || f.immemorial) && f.ordinaryJudgesCannotRemove then
          .eligibleForTolerance
        else .suppressed
    | .beyond => .preservedBeyondLaw
    | _ => .undetermined

/-- Absolute reprobation outranks both the age and discretion exceptions. -/
theorem rejected_old_custom_cannot_be_tolerated (f : CustomTransitionFacts) :
    customTransition {f with priorInForce := true, relation := .contrary,
      reprobated := true} = .suppressedWithRevivalBar := by
  rfl

theorem old_custom_age_alone_not_enough (f : CustomTransitionFacts) :
    customTransition {f with priorInForce := true, relation := .contrary,
      reprobated := false, expressOther := false,
      ordinaryJudgesCannotRemove := false} = .suppressed := by
  simp [customTransition]

/-- Outcome constraints for a separate post-transition state. Eligibility does
    not require tolerance, nor permit the absolutely suppressed custom to revive. -/
def customTransitionCompliant (outcome : TransitionalCustomOutcome)
    (inForce tolerated revived : Bool) : Prop :=
  match outcome with
  | .suppressedWithRevivalBar => inForce = false ∧ tolerated = false ∧ revived = false
  | .suppressed => inForce = false ∧ tolerated = false
  | .preservedBeyondLaw => inForce = true
  | _ => True

theorem eligible_does_not_compel_tolerance :
    customTransitionCompliant .eligibleForTolerance false false false ∧
    customTransitionCompliant .eligibleForTolerance false true false := by
  exact ⟨True.intro, True.intro⟩

theorem absolute_suppression_conflicts_with_revival (f : CustomTransitionFacts)
    (h : customTransitionCompliant
      (customTransition {f with priorInForce := true, relation := .contrary,
        reprobated := true}) false false true) : False := by
  simp [customTransition, customTransitionCompliant] at h

/-- cc.23–26: cumulative necessary gates, not a declaration of actual approval.
    The c.26 duration test is used only for contrary or beyond-law custom. -/
structure CustomFormationFacts where
  faithfulCommunity : Bool
  capable : Bool
  observedWithIntent : Bool
  approvalAccordingToLaw : Bool
  contraryDivine : Bool
  contraryOrBeyond : Bool
  reasonable : Bool
  rejected : Bool
  specialApproval : Bool
  legitimate : Bool
  continuous : Bool
  years : Nat
  futureProhibition : Bool
  centenary : Bool
  immemorial : Bool
  deriving Repr

def customFormationGate (f : CustomFormationFacts) : Bool :=
  Canon23.customForceGate f.faithfulCommunity f.approvalAccordingToLaw &&
  Canon25.observanceGate f.capable f.observedWithIntent &&
  !Canon24.customBlocked f.contraryDivine f.contraryOrBeyond f.reasonable f.rejected &&
  (!f.contraryOrBeyond || Canon26.durationGate f.specialApproval f.legitimate
    f.continuous f.years f.futureProhibition f.centenary f.immemorial)

theorem divine_conflict_not_cured_by_approval (f : CustomFormationFacts) :
    customFormationGate {f with contraryDivine := true,
      approvalAccordingToLaw := true, specialApproval := true} = false := by
  simp [customFormationGate, Canon24.customBlocked]

theorem reprobated_contrary_custom_not_cured_by_duration (f : CustomFormationFacts) :
    customFormationGate {f with contraryOrBeyond := true, rejected := true,
      years := 1000, centenary := true} = false := by
  simp [customFormationGate, Canon24.customBlocked]

theorem formation_requires_legal_intent (f : CustomFormationFacts) :
    customFormationGate {f with observedWithIntent := false} = false := by
  simp [customFormationGate, Canon25.observanceGate]

/-- cc.8 and 31 §2: an authorized executory decree does not automatically take
    effect. Timing is shared with the law's promulgation/vacatio regime. -/
def universalExecutoryForce (authorized publishedAAS prescribedAlternative
    alternativeFollowed immediate expressPeriod : Bool) (elapsed : Nat)
    (specialPeriodElapsed : Bool) : Bool :=
  authorized && Canon8.universalForce
    (Canon8.universalPromulgation publishedAAS prescribedAlternative alternativeFollowed)
    immediate expressPeriod elapsed specialPeriodElapsed

def particularExecutoryForce (authorized modePrescribed modeFollowed specialTerm : Bool)
    (elapsed : Nat) (specialTermElapsed : Bool) : Bool :=
  authorized && Canon8.particularForce
    (Canon8.particularPromulgation modePrescribed modeFollowed)
    specialTerm elapsed specialTermElapsed

theorem authorized_decree_before_default_vacatio :
    universalExecutoryForce true true false false false false 2 false = false ∧
    universalExecutoryForce true true false false false false 3 false = true ∧
    particularExecutoryForce true true true false 0 false = false ∧
    particularExecutoryForce true true true false 1 false = true := by decide

theorem immediate_force_still_requires_promulgation :
    universalExecutoryForce true false false false true false 0 false = false := by decide

theorem prescribed_alternate_mode_not_optional :
    universalExecutoryForce true true true false true false 3 true = false := by decide

/-- cc.14–15: legal doubt and ignorance are not interchangeable. Separate
    an absence of a presumption from an affirmative contrary fact. -/
inductive IgnorancePresumption where
  | ignorancePresumed | notPresumed | rebutted
  deriving DecidableEq, Repr

inductive IgnoranceObject where
  | law | penalty | ownFact | notoriousOtherFact | nonNotoriousOtherFact
  deriving DecidableEq, Repr

def ignorancePresumption (o : IgnoranceObject) (contraryProven : Bool) : IgnorancePresumption :=
  match o with
  | .nonNotoriousOtherFact => if contraryProven then .rebutted else .ignorancePresumed
  | _ => .notPresumed

theorem ignorance_of_law_is_not_presumed (b : Bool) :
    ignorancePresumption .law b = .notPresumed := rfl

theorem ignorance_of_nonnotorious_other_fact_rebuttable :
    ignorancePresumption .nonNotoriousOtherFact false = .ignorancePresumed ∧
    ignorancePresumption .nonNotoriousOtherFact true = .rebutted := by decide

/-- c.16: separate temporal effect from legislative force and particular effect. -/
inductive InterpretationKind where
  | declaratoryCertain | restricts | expands | explainsDoubt
  deriving DecidableEq, Repr

def interpretationRetroactive (authentic legislativeForm : Bool) (k : InterpretationKind) : Bool :=
  authentic && legislativeForm && (decide (k = .declaratoryCertain))

theorem innovative_interpretation_not_retroactive (a b : Bool) :
    interpretationRetroactive a b .restricts = false ∧
    interpretationRetroactive a b .expands = false ∧
    interpretationRetroactive a b .explainsDoubt = false := by
  cases a <;> cases b <;> decide

/-- cc.20–21: doubtful repeal is an evidentiary posture, not a proved
    survival of every earlier rule. Express special-law override is separate. -/
inductive RepealJudgment where
  | groundsEstablished | notPresumed | noGroundEstablished
  deriving DecidableEq, Repr

def repealJudgment (later explicit contrary reorders universalOverSpecial
    expressOverride doubt : Bool) : RepealJudgment :=
  if doubt then .notPresumed else
    if Canon20.repealGround later explicit contrary reorders universalOverSpecial expressOverride
    then .groundsEstablished else .noGroundEstablished

theorem universal_contrariety_does_not_override_special (r : Bool) :
    repealJudgment true false true r true false false = .noGroundEstablished := by
  cases r <;> decide

theorem doubt_is_not_positive_repeal (a b c d e f : Bool) :
    repealJudgment a b c d e f true = .notPresumed := rfl

/-- cc.53 and 67: opposite temporal tie-breakers for distinct instruments.
    Preconditions assume contrariety, same specificity, and a qualifying pair.
    An exception to earlier rescript priority does not by itself award priority
    to the later rescript. -/
inductive InstrumentPriority where
  | earlier | later | unresolved
  deriving DecidableEq, Repr

def equalSpecificityDecreePriority (differentTimes : Bool) : InstrumentPriority :=
  if differentTimes then .later else .unresolved

def equalSpecificityRescriptPriority (differentTimes expressMention culpableNonuse : Bool) : InstrumentPriority :=
  if differentTimes && !(expressMention || culpableNonuse) then .earlier else .unresolved

theorem decree_and_rescript_priority_not_interchangeable :
    equalSpecificityDecreePriority true ≠ equalSpecificityRescriptPriority true false false := by decide

theorem express_mention_defeats_default_rescript_priority :
    equalSpecificityRescriptPriority true true false = .unresolved := rfl

/-- c.57: recourse posture and continuing obligation can coexist. The
    independent status of the decree, not a fictitious denial, is recorded. -/
structure DecreeResponse where
  negativeForRecourse : Bool
  issueStillDue : Bool
  repairDue : Bool
  deriving DecidableEq, Repr

def responseAfterDeadline (duty deadlineElapsed actuallyIssued damageCaused canon128Ground : Bool) : DecreeResponse :=
  let presumed := duty && deadlineElapsed && !actuallyIssued
  ⟨presumed, duty && !actuallyIssued, presumed && damageCaused && canon128Ground⟩

theorem recourse_presumption_does_not_discharge_duty (damage ground : Bool) :
    (responseAfterDeadline true true false damage ground).negativeForRecourse = true ∧
    (responseAfterDeadline true true false damage ground).issueStillDue = true := by
  exact ⟨rfl, rfl⟩

theorem no_damage_no_repair_on_this_rule (ground : Bool) :
    (responseAfterDeadline true true false false ground).repairDue = false := by
  cases ground <;> decide

/-- cc.86, 87, 90: distinguish authority, dispensability, invalidity on the
    cause ground, and illicitness on that ground. A negative gate is not a
    general declaration that the dispensation is invalid. -/
structure DispensationAssessment where
  authorityAndObjectGate : Bool
  invalidOnCauseGround : Bool
  illicitOnCauseGround : Bool
  deriving DecidableEq, Repr

def assessDispensation (authority establishedMerelyEcclesiastical constitutive
    justReasonableCause sufficiencyDoubt legislatorOrSuperior : Bool) : DispensationAssessment :=
  ⟨authority && establishedMerelyEcclesiastical && !constitutive,
   Canon90.causeInvalid justReasonableCause sufficiencyDoubt legislatorOrSuperior,
   Canon90.causeIllicit justReasonableCause sufficiencyDoubt⟩

theorem no_authority_can_dispense_constitutive_rule_on_this_model (a b c d e : Bool) :
    (assessDispensation a b true c d e).authorityAndObjectGate = false := by
  cases a <;> cases b <;> decide

theorem illicit_not_necessarily_invalid_on_cause_ground :
    (assessDispensation true true false false false true).illicitOnCauseGround = true ∧
    (assessDispensation true true false false false true).invalidOnCauseGround = false := by decide

theorem cause_doubt_does_not_create_authority :
    (assessDispensation false true false false true false).authorityAndObjectGate = false ∧
    (assessDispensation false true false false true false).invalidOnCauseGround = false := by decide

/-- cc.97–99: age classification, legal assimilation and presumptions are
    independent; an adult habitually lacking reason is not literally an infant. -/
structure PersonalStatus where
  adult : Bool
  actualInfant : Bool
  deemedNonSelfResponsible : Bool
  assimilatedToInfant : Bool
  deriving DecidableEq, Repr

def statusOf (years : Nat) (habitualLackReason : Bool) : PersonalStatus :=
  ⟨decide (years ≥ 18), decide (years < 7),
   decide (years < 7) || habitualLackReason, habitualLackReason⟩

theorem adult_can_be_assimilated_without_becoming_infant :
    statusOf 30 true = ⟨true, false, true, true⟩ := by decide

/-- cc.102, 105–106: an independently acquired home can be lost on departure
    plus intent, but a guardian-derived home is not extinguished by this rule. -/
def ownHomeLoss (departed intentNotReturn guardianDerived : Bool) : Bool :=
  departed && intentNotReturn && !guardianDerived

theorem departure_alone_insufficient : ownHomeLoss true false false = false := by decide

theorem derivative_home_not_lost_by_own_intent : ownHomeLoss true true true = false := by decide

end CanonLaw.Review.Foundations
