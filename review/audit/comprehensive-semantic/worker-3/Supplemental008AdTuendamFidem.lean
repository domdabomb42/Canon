import CanonLaw.Stage4.PenalLaw

/-! Source-history remediation fixture. Proposed intermediate 1998 witness,
Ad Tuendam Fidem 4(A), AAS 90 (1998) p.460. This is not a primary assessment
of the candidate stable identity. -/
namespace ComprehensiveSemantic.Worker3.Intermediate1998
open CanonLaw.Stage4.PenalLaw CanonLaw.Ontology

def doctrineReview (category : Canon1365DoctrineCategory) (retract : Bool) : TeachingOffenseAssessmentByCanon1365 :=
  ⟨⟨"offender"⟩,⟨"doctrine offense"⟩,⟨"doctrine"⟩,category,
    fun o d => o.key = "offender" ∧ d.key = "doctrine offense",
    fun doctrine => doctrine.key = "doctrine",
    fun o d doctrine => o.key = "offender" ∧ d.key = "doctrine offense" ∧ doctrine.key = "doctrine",
    fun doctrine => doctrine.key = "doctrine",
    fun doctrine => doctrine.key = "doctrine",
    fun o d doctrine => o.key = "offender" ∧ d.key = "doctrine offense" ∧ doctrine.key = "doctrine",
    fun authority _ warning o d doctrine => authority = .ordinary ∧ warning.key = "warning" ∧ o.key = "offender" ∧ d.key = "doctrine offense" ∧ doctrine.key = "doctrine",
    fun o d doctrine warning => retract = true ∧ o.key = "offender" ∧ d.key = "doctrine offense" ∧ doctrine.key = "doctrine" ∧ warning.key = "warning",
    fun o d doctrine warning => o.key = "offender" ∧ d.key = "doctrine offense" ∧ doctrine.key = "doctrine" ∧ warning.key = "warning",
    fun _ _ => False⟩

def disobedienceReview : WarnedDisobedienceCaseByCanon1371 :=
  ⟨⟨"offender"⟩,⟨"doctrine offense"⟩,⟨"directive"⟩,.physical ⟨"issuer"⟩,.ordinary,.command,
    ⟨"warning"⟩,⟨10⟩,⟨11⟩,fun _ _ _ _ _ => True,fun _ _ _ => True,
    fun _ _ _ _ _ => True,fun _ _ _ _ _ => True,
    fun track _ _ _ => track = .amended1998⟩

def case1998 (category : Canon1365DoctrineCategory) (retract eligible imposed : Bool) : AdTuendamFidemDisobedienceCaseByCanon1371 :=
  ⟨⟨"offender"⟩,⟨"doctrine offense"⟩,fun o d => eligible = true ∧ o.key = "offender" ∧ d.key = "doctrine offense",
    fun o d p => imposed = true ∧ o.key = "offender" ∧ d.key = "doctrine offense" ∧ p.key = "just penalty",
    .unretractedCondemnedDoctrine,doctrineReview category retract,disobedienceReview⟩

theorem doctrineNoRetraction (category : Canon1365DoctrineCategory) :
    UnretractedAfterAdmonitionByCanon1365 (doctrineReview category false) :=
  ⟨.ordinary,.physical ⟨"ordinary"⟩,⟨"warning"⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩

example : AmendedJustPenaltyDutyByCanon1371 (case1998 .doctrineOfCanon750p2 false true false) :=
  canon1371i1_1998_unretracted_admonished_doctrine_requires_just_penalty _ rfl
    ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,doctrineNoRetraction _⟩ ⟨rfl,rfl,rfl⟩

example : AmendedJustPenaltyDutyByCanon1371 (case1998 .doctrineOfCanon752 false true false) :=
  canon1371i1_1998_unretracted_admonished_doctrine_requires_just_penalty _ rfl
    ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,doctrineNoRetraction _⟩ ⟨rfl,rfl,rfl⟩

example : AmendedJustPenaltyDutyByCanon1371 (case1998 .condemnedByRomanPontiffOrEcumenicalCouncil false true false) :=
  canon1371i1_1998_unretracted_admonished_doctrine_requires_just_penalty _ rfl
    ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,doctrineNoRetraction _⟩ ⟨rfl,rfl,rfl⟩

example : AmendedJustPenaltyDutyFulfilledByCanon1371 (case1998 .doctrineOfCanon750p2 false true true) :=
  ⟨canon1371i1_1998_unretracted_admonished_doctrine_requires_just_penalty _ rfl
    ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,doctrineNoRetraction _⟩ ⟨rfl,rfl,rfl⟩,
    ⟨⟨"just penalty"⟩,rfl,rfl,rfl,rfl⟩⟩

example : ¬ AmendedJustPenaltyDutyByCanon1371 (case1998 .doctrineOfCanon750p2 false false true) := by
  intro duty
  cases duty with
  | doctrine _ _ reviewed => exact Bool.noConfusion reviewed.1
  | disobedience _ _ reviewed => exact Bool.noConfusion reviewed.1

example : ¬ AmendedDoctrineOffenseByCanon1371i1 (case1998 .doctrineOfCanon750p2 true true false) := by
  intro h
  rcases h.2.2.2.2 with ⟨_,_,_,warning,_,noRetraction⟩
  exact noRetraction ⟨rfl,rfl,rfl,rfl,warning.2.1⟩

example : ¬ OriginalDoctrineOffenseByCanon1371i1
    ⟨(case1998 .doctrineOfCanon750p2 false true true).offender,
      (case1998 .doctrineOfCanon750p2 false true true).delict,fun _ _ => True,fun _ _ _ => False,
      .unretractedCondemnedDoctrine,doctrineReview .doctrineOfCanon750p2 false,disobedienceReview⟩ :=
  fun h => h.2.2.1 rfl

example : AmendedJustPenaltyDutyByCanon1371
    { case1998 .doctrineOfCanon750p2 false true false with kind := .persistentDisobedienceAfterWarning } :=
  canon1371i2_1998_persistent_disobedience_requires_just_penalty _ rfl
    ⟨rfl,rfl,⟨True.intro,True.intro,True.intro,True.intro,by decide⟩,rfl⟩ ⟨rfl,rfl,rfl⟩

end ComprehensiveSemantic.Worker3.Intermediate1998
