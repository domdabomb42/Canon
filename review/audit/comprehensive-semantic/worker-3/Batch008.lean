import CanonLaw.Stage4.PenalLaw

namespace ComprehensiveSemantic.Worker3
open CanonLaw.Stage4.PenalLaw

-- c.1371 original n2: actual same lawful directive, warning, later persistence and other-way disobedience.
def warned1371ForBatch008 (track : DisobedienceSourceTrackByCanon1371) (authorityKind : DisobedienceDirectiveAuthorityByCanon1371)
    (directiveKind : DisobedienceDirectiveKindByCanon1371) (persistenceTime : Nat) (lawful warned initial other : Bool) : WarnedDisobedienceCaseByCanon1371 :=
  ⟨⟨"offender"⟩,⟨"disobedience"⟩,⟨"directive"⟩,.physical ⟨"issuer"⟩,authorityKind,directiveKind,⟨"warning"⟩,⟨10⟩,⟨persistenceTime⟩,
    fun issuer role directive o kind => lawful = true ∧ issuer = .physical ⟨"issuer"⟩ ∧ role = authorityKind ∧
      directive.key = "directive" ∧ o.key = "offender" ∧ kind = directiveKind,
    fun o d directive => initial = true ∧ o.key = "offender" ∧ d.key = "disobedience" ∧ directive.key = "directive",
    fun o d directive warning time => warned = true ∧ o.key = "offender" ∧ d.key = "disobedience" ∧ directive.key = "directive" ∧
      warning.key = "warning" ∧ time.tick = 10,
    fun o d directive warning time => o.key = "offender" ∧ d.key = "disobedience" ∧ directive.key = "directive" ∧
      warning.key = "warning" ∧ time.tick = persistenceTime,
    fun source o d directive => other = true ∧ source = track ∧ o.key = "offender" ∧ d.key = "disobedience" ∧ directive.key = "directive"⟩

def original1371DisobedienceForBatch008 (review : WarnedDisobedienceCaseByCanon1371) : OriginalDisobedienceCaseByCanon1371 :=
  ⟨⟨"offender"⟩,⟨"disobedience"⟩,fun o d => o.key = "offender" ∧ d.key = "disobedience",
    fun _ _ _ => False,.persistentDisobedienceAfterWarning,
    ⟨⟨"offender"⟩,⟨"disobedience"⟩,⟨"doctrine"⟩,.doctrineOfCanon752,fun _ _ => False,fun _ => False,
     fun _ _ _ => False,fun _ => False,fun _ => False,fun _ _ _ => False,fun _ _ _ _ _ _ => False,
     fun _ _ _ _ => False,fun _ _ _ _ => False,fun _ _ => False⟩,review⟩

example : OriginalJustPenaltyDutyByCanon1371
    (original1371DisobedienceForBatch008 (warned1371ForBatch008 .original1983 .apostolicSee .command 11 true true true true)) :=
  canon1371i2_1983_persistent_disobedience_requires_just_penalty _ rfl
    ⟨rfl,rfl,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl⟩,by decide⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl⟩

example : OriginalJustPenaltyDutyByCanon1371
    (original1371DisobedienceForBatch008 (warned1371ForBatch008 .original1983 .superior .prohibition 11 true true true true)) :=
  canon1371i2_1983_persistent_disobedience_requires_just_penalty _ rfl
    ⟨rfl,rfl,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl⟩,by decide⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl⟩

example : ¬ OriginalWarnedDisobedienceByCanon1371i2
    (original1371DisobedienceForBatch008 (warned1371ForBatch008 .original1983 .ordinary .command 10 true true true true)) := by
  intro h
  have early : 10 < 10 := h.2.2.1.2.2.2.2
  omega

example : ¬ OriginalWarnedDisobedienceByCanon1371i2
    (original1371DisobedienceForBatch008 (warned1371ForBatch008 .original1983 .ordinary .command 11 false true true true)) :=
  fun h => Bool.noConfusion h.2.2.1.1.1

example : ¬ OriginalWarnedDisobedienceByCanon1371i2
    (original1371DisobedienceForBatch008 (warned1371ForBatch008 .original1983 .ordinary .command 11 true false true true)) :=
  fun h => Bool.noConfusion h.2.2.1.2.2.1.1

example : ¬ OriginalWarnedDisobedienceByCanon1371i2
    (original1371DisobedienceForBatch008 (warned1371ForBatch008 .original1983 .ordinary .command 11 true true false true)) :=
  fun h => Bool.noConfusion h.2.2.1.2.1.1

example : ¬ OriginalWarnedDisobedienceByCanon1371i2
    (original1371DisobedienceForBatch008 (warned1371ForBatch008 .original1983 .ordinary .command 11 true true true false)) :=
  fun h => Bool.noConfusion h.2.2.2.1

example : ¬ OriginalWarnedDisobedienceByCanon1371i2
    (original1371DisobedienceForBatch008
      { warned1371ForBatch008 .original1983 .ordinary .command 11 true true true true with warning := ⟨"other warning"⟩ }) := by
  intro h
  have wrong : ("other warning" : String) = "warning" := h.2.2.1.2.2.1.2.2.2.2.1
  contradiction

-- Revised c1371 p1: same directive, actual subsequent persistence; gravity-specific listed consequence.
def revised1371FactsForBatch008 (review : WarnedDisobedienceCaseByCanon1371) : EcclesialObligationOffensesByCanon1371 :=
  ⟨review,fun o d => o.key = "offender" ∧ d.key = "disobedience",⟨⟨"offender"⟩,⟨"breach"⟩,⟨"prior penalty"⟩,⟨"obligation"⟩,fun _ _ _ => False,fun _ _ _ _ => False,fun _ _ => False⟩,⟨⟨"offender"⟩,⟨"perjury"⟩,⟨"declaration"⟩,.physical ⟨"authority"⟩,.asserting,fun _ _ _ _ => False,fun _ _ _ => False,fun _ _ => False⟩,⟨⟨"offender"⟩,⟨"secret breach"⟩,⟨"information"⟩,fun _ _ => False,fun _ _ _ => False,False,fun _ => False,fun _ _ => False⟩,⟨⟨"offender"⟩,⟨"execution breach"⟩,⟨"decision"⟩,.executableSentence,fun _ _ => False,fun _ _ => False,fun _ _ _ => False,fun _ _ => False⟩,⟨⟨"offender"⟩,⟨"omission"⟩,⟨"underlying"⟩,⟨"information"⟩,⟨⟨⟨⟨"canonical law"⟩,1⟩,none,none⟩,"law"⟩,fun _ _ => False,fun _ _ _ _ => False,fun _ _ _ _ => False,fun _ _ => False,fun _ _ => False⟩⟩

def revised1371OffenseForBatch008 : EcclesialObligationOffensesByCanon1371 :=
  revised1371FactsForBatch008 (warned1371ForBatch008 .revised2021 .ordinary .command 11 true true true false)

theorem revised1371DutyForBatch008 : RevisedDisobediencePenaltyDutyByCanon1371p1 revised1371OffenseForBatch008 :=
  canon1371p1_2021_warned_disobedience_requires_gravity_appropriate_listed_penalty _
    ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl⟩,by decide⟩,⟨rfl,rfl⟩⟩

def revised1371CandidateForBatch008 (kind : RevisedDisobediencePenaltyKindByCanon1371p1) (appropriate imposed : Bool) :
    RevisedDisobediencePenaltyCandidateByCanon1371p1 :=
  ⟨revised1371OffenseForBatch008,⟨"penalty"⟩,kind,
    fun o d p _ => appropriate = true ∧ o.key = "offender" ∧ d.key = "disobedience" ∧ p.key = "penalty",
    fun o d p _ => imposed = true ∧ o.key = "offender" ∧ d.key = "disobedience" ∧ p.key = "penalty"⟩

example : RevisedDisobediencePenaltyCandidateAvailableByCanon1371p1
    (revised1371CandidateForBatch008 .censure true false) :=
  canon1371p1_2021_reviewed_listed_gravity_appropriate_candidate_is_available _
    revised1371DutyForBatch008 trivial ⟨rfl,rfl,rfl,rfl⟩

example : RevisedDisobediencePenaltyDutyFulfilledByCanon1371p1
    (revised1371CandidateForBatch008 .officeDeprivation true true) :=
  ⟨⟨revised1371DutyForBatch008,trivial,⟨rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl⟩⟩

example : RevisedDisobediencePenaltyCandidateAvailableByCanon1371p1
    (revised1371CandidateForBatch008 (.otherExpiatoryPenalty ⟨.ecclesiasticalFine,.fixedTerm⟩) true false) :=
  ⟨revised1371DutyForBatch008,by intro h; contradiction,⟨rfl,rfl,rfl,rfl⟩⟩

example : ¬ RevisedDisobediencePenaltyCandidateAvailableByCanon1371p1
    (revised1371CandidateForBatch008 (.otherExpiatoryPenalty ⟨.dismissFromClericalState,.perpetual⟩) true true) :=
  fun h => h.2.1 rfl

example : ¬ RevisedDisobediencePenaltyCandidateAvailableByCanon1371p1
    (revised1371CandidateForBatch008 .censure false true) :=
  fun h => Bool.noConfusion h.2.2.1

example : ¬ RevisedDisobediencePenaltyDutyFulfilledByCanon1371p1
    (revised1371CandidateForBatch008 .censure true false) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ RevisedDisobediencePenaltyDutyByCanon1371p1
    (revised1371FactsForBatch008 (warned1371ForBatch008 .revised2021 .ordinary .command 10 true true true false)) := by
  intro h
  have tooEarly : 10 < 10 := h.1.2.2.2.2
  omega

example : ¬ RevisedDisobediencePenaltyDutyByCanon1371p1
    (revised1371FactsForBatch008 { warned1371ForBatch008 .revised2021 .ordinary .command 11 true true true false
      with warning := ⟨"other warning"⟩ }) := by
  intro h
  have wrong : ("other warning" : String) = "warning" := h.1.2.2.1.2.2.2.2.1
  contradiction

-- Revised c1371 p2: penalty-created obligation and actual same-case breach;
-- response restricted to c1336 §§2-4, fulfillment requires actual imposition.
def revised1371p2ReviewForBatch008 (imposed violated eligible : Bool) : PenalObligationViolationCaseByCanon1371p2 :=
  ⟨⟨"offender"⟩,⟨"breach"⟩,⟨"prior penalty"⟩,⟨"obligation"⟩,
    fun o p b => imposed = true ∧ o.key = "offender" ∧ p.key = "prior penalty" ∧ b.key = "obligation",
    fun o d p b => violated = true ∧ o.key = "offender" ∧ d.key = "breach" ∧ p.key = "prior penalty" ∧ b.key = "obligation",
    fun o d => eligible = true ∧ o.key = "offender" ∧ d.key = "breach"⟩

def revised1371p2OffenseForBatch008 (review : PenalObligationViolationCaseByCanon1371p2) : EcclesialObligationOffensesByCanon1371 :=
  { revised1371OffenseForBatch008 with penalObligationReview := review }

theorem revised1371p2DutyForBatch008 : RevisedPenalObligationPenaltyDutyByCanon1371p2
    (revised1371p2OffenseForBatch008 (revised1371p2ReviewForBatch008 true true true)) :=
  canon1371p2_2021_penal_obligation_violation_requires_listed_penalty _
    ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

example : ¬ RevisedPenalObligationPenaltyDutyByCanon1371p2
    (revised1371p2OffenseForBatch008 (revised1371p2ReviewForBatch008 false true true)) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ RevisedPenalObligationPenaltyDutyByCanon1371p2
    (revised1371p2OffenseForBatch008 (revised1371p2ReviewForBatch008 true false true)) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ RevisedPenalObligationPenaltyDutyByCanon1371p2
    (revised1371p2OffenseForBatch008 { revised1371p2ReviewForBatch008 true true true with priorPenalty := ⟨"wrong penalty"⟩ }) := by
  intro h
  have wrong : ("wrong penalty" : String) = "prior penalty" := h.1.2.2.1
  contradiction

example : ¬ RevisedPenalObligationPenaltyDutyByCanon1371p2
    (revised1371p2OffenseForBatch008 (revised1371p2ReviewForBatch008 true true false)) :=
  fun h => Bool.noConfusion h.2.2.1

def revised1371p2CandidateForBatch008 (kind : ExpiatoryPenaltyKindByCanon1336) (reviewed imposed : Bool) :
    RevisedPenalObligationPenaltyCandidateByCanon1371p2 :=
  ⟨revised1371p2OffenseForBatch008 (revised1371p2ReviewForBatch008 true true true),
    ⟨"new penalty"⟩,⟨kind,.fixedTerm⟩,
    fun o d p descriptor => reviewed = true ∧ o.key = "offender" ∧ d.key = "breach" ∧ p.key = "new penalty" ∧ descriptor.kind = kind,
    fun o d p descriptor => imposed = true ∧ o.key = "offender" ∧ d.key = "breach" ∧ p.key = "new penalty" ∧ descriptor.kind = kind⟩

example : RevisedPenalObligationPenaltyDutyFulfilledByCanon1371p2
    (revised1371p2CandidateForBatch008 .depriveOfficeOrFunction true true) :=
  ⟨⟨revised1371p2DutyForBatch008,by intro h; contradiction,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : RevisedPenalObligationPenaltyCandidateAvailableByCanon1371p2
    (revised1371p2CandidateForBatch008 .prohibitResidence true false) :=
  ⟨revised1371p2DutyForBatch008,by intro h; contradiction,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ RevisedPenalObligationPenaltyCandidateAvailableByCanon1371p2
    (revised1371p2CandidateForBatch008 .dismissFromClericalState true true) :=
  fun h => h.2.1 rfl

example : ¬ RevisedPenalObligationPenaltyCandidateAvailableByCanon1371p2
    (revised1371p2CandidateForBatch008 .ecclesiasticalFine false true) :=
  fun h => Bool.noConfusion h.2.2.1

example : ¬ RevisedPenalObligationPenaltyDutyFulfilledByCanon1371p2
    (revised1371p2CandidateForBatch008 .ecclesiasticalFine true false) :=
  fun h => Bool.noConfusion h.2.1

-- Revised c1371 p3: perjury in the actual same assertion or promise before
-- ecclesiastical authority, with reviewed just penalty independent of imposition.
def revised1371p3ReviewForBatch008 (kind : PerjuryActKindByCanon1371p3) (beforeAuthority perjury eligible : Bool) : PerjuryCaseByCanon1371p3 :=
  ⟨⟨"offender"⟩,⟨"perjury"⟩,⟨"declaration"⟩,.physical ⟨"authority"⟩,kind,
    fun o a authority actKind => beforeAuthority = true ∧ o.key = "offender" ∧ a.key = "declaration" ∧
      authority = .physical ⟨"authority"⟩ ∧ actKind = kind,
    fun o d a => perjury = true ∧ o.key = "offender" ∧ d.key = "perjury" ∧ a.key = "declaration",
    fun o d => eligible = true ∧ o.key = "offender" ∧ d.key = "perjury"⟩

def revised1371p3OffenseForBatch008 (review : PerjuryCaseByCanon1371p3) : EcclesialObligationOffensesByCanon1371 :=
  { revised1371OffenseForBatch008 with perjuryReview := review }

theorem revised1371p3DutyForBatch008 (kind : PerjuryActKindByCanon1371p3) : RevisedPerjuryPenaltyDutyByCanon1371p3
    (revised1371p3OffenseForBatch008 (revised1371p3ReviewForBatch008 kind true true true)) :=
  canon1371p3_2021_perjury_in_assertion_or_promise_requires_just_penalty _
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

example : RevisedPerjuryPenaltyDutyByCanon1371p3
    (revised1371p3OffenseForBatch008 (revised1371p3ReviewForBatch008 .asserting true true true)) :=
  revised1371p3DutyForBatch008 .asserting

example : RevisedPerjuryPenaltyDutyByCanon1371p3
    (revised1371p3OffenseForBatch008 (revised1371p3ReviewForBatch008 .promising true true true)) :=
  revised1371p3DutyForBatch008 .promising

example : ¬ RevisedPerjuryPenaltyDutyByCanon1371p3
    (revised1371p3OffenseForBatch008 (revised1371p3ReviewForBatch008 .asserting false true true)) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ RevisedPerjuryPenaltyDutyByCanon1371p3
    (revised1371p3OffenseForBatch008 (revised1371p3ReviewForBatch008 .promising true false true)) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ RevisedPerjuryPenaltyDutyByCanon1371p3
    (revised1371p3OffenseForBatch008 { revised1371p3ReviewForBatch008 .asserting true true true
      with declarationAct := ⟨"another declaration"⟩ }) := by
  intro h
  have wrong : ("another declaration" : String) = "declaration" := h.2.1.2.2.2
  contradiction

def revised1371p3CandidateForBatch008 (just imposed : Bool) : RevisedPerjuryPenaltyCandidateByCanon1371p3 :=
  ⟨revised1371p3OffenseForBatch008 (revised1371p3ReviewForBatch008 .promising true true true),⟨"penalty"⟩,
    fun o d p => just = true ∧ o.key = "offender" ∧ d.key = "perjury" ∧ p.key = "penalty",
    fun o d p => imposed = true ∧ o.key = "offender" ∧ d.key = "perjury" ∧ p.key = "penalty"⟩

example : RevisedPerjuryPenaltyDutyFulfilledByCanon1371p3 (revised1371p3CandidateForBatch008 true true) :=
  ⟨revised1371p3DutyForBatch008 .promising,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

example : ¬ RevisedPerjuryPenaltyDutyFulfilledByCanon1371p3 (revised1371p3CandidateForBatch008 false true) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ RevisedPerjuryPenaltyDutyFulfilledByCanon1371p3 (revised1371p3CandidateForBatch008 true false) :=
  fun h => Bool.noConfusion h.2.2.1

-- Revised c1371 p4 & 2019 Instruction: source duty and actual violation of
-- same information; exclude listed-delict matter when Instruction applies.
def revised1371p4ReviewForBatch008 (duty breached classified excluded eligible : Bool) : PontificalSecretViolationCaseByCanon1371p4 :=
  ⟨⟨"offender"⟩,⟨"breach"⟩,⟨"information"⟩,
    fun o i => duty = true ∧ o.key = "offender" ∧ i.key = "information",
    fun o d i => breached = true ∧ o.key = "offender" ∧ d.key = "breach" ∧ i.key = "information",
    classified = true,fun i => excluded = true ∧ i.key = "information",
    fun o d => eligible = true ∧ o.key = "offender" ∧ d.key = "breach"⟩

def revised1371p4OffenseForBatch008 (review : PontificalSecretViolationCaseByCanon1371p4) : EcclesialObligationOffensesByCanon1371 :=
  { revised1371OffenseForBatch008 with pontificalSecretReview := review }

theorem revised1371p4DutyForBatch008 : RevisedPontificalSecretPenaltyDutyByCanon1371p4
    (revised1371p4OffenseForBatch008 (revised1371p4ReviewForBatch008 true true true false true)) :=
  canon1371p4_2021_violation_of_actual_pontifical_secret_requires_listed_penalty _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.2.1,⟨rfl,rfl,rfl⟩⟩

example : ¬ PontificalSecretViolationByCanon1371p4
    (revised1371p4OffenseForBatch008 (revised1371p4ReviewForBatch008 true true true true true)) :=
  canon1371p4_2019_instruction_excluded_information_has_no_source_trigger _ ⟨rfl,rfl,rfl⟩

example : ¬ PontificalSecretViolationByCanon1371p4
    (revised1371p4OffenseForBatch008 (revised1371p4ReviewForBatch008 false true true false true)) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ PontificalSecretViolationByCanon1371p4
    (revised1371p4OffenseForBatch008 { revised1371p4ReviewForBatch008 true true true false true with information := ⟨"other information"⟩ }) := by
  intro h
  have wrong : ("other information" : String) = "information" := h.1.2.2
  contradiction

def revised1371p4CandidateForBatch008 (kind : ExpiatoryPenaltyKindByCanon1336) (reviewed imposed : Bool) :
    RevisedPontificalSecretPenaltyCandidateByCanon1371p4 :=
  ⟨revised1371p4OffenseForBatch008 (revised1371p4ReviewForBatch008 true true true false true),
    ⟨"penalty"⟩,⟨kind,.fixedTerm⟩,
    fun o d p descriptor => reviewed = true ∧ o.key = "offender" ∧ d.key = "breach" ∧ p.key = "penalty" ∧ descriptor.kind = kind,
    fun o d p descriptor => imposed = true ∧ o.key = "offender" ∧ d.key = "breach" ∧ p.key = "penalty" ∧ descriptor.kind = kind⟩

example : RevisedPontificalSecretPenaltyDutyFulfilledByCanon1371p4
    (revised1371p4CandidateForBatch008 .ecclesiasticalFine true true) :=
  ⟨⟨revised1371p4DutyForBatch008,by intro h; contradiction,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ RevisedPontificalSecretPenaltyCandidateAvailableByCanon1371p4
    (revised1371p4CandidateForBatch008 .dismissFromClericalState true true) :=
  fun h => h.2.1 rfl

example : ¬ RevisedPontificalSecretPenaltyDutyFulfilledByCanon1371p4
    (revised1371p4CandidateForBatch008 .prohibitResidence true false) :=
  fun h => Bool.noConfusion h.2.1

-- Revised c1371 p5: Latin sentence or penal-decree executability routes,
-- same decision duty/breach, and censure as one just-penalty option.
def revised1371p5ReviewForBatch008 (kind : ExecutablePenalDecisionKindByCanon1371p5) (executable duty breached eligible : Bool) :
    ExecutionDutyViolationCaseByCanon1371p5 :=
  ⟨⟨"offender"⟩,⟨"execution breach"⟩,⟨"decision"⟩,kind,
    fun a k => executable = true ∧ a.key = "decision" ∧ k = kind,
    fun o a => duty = true ∧ o.key = "offender" ∧ a.key = "decision",
    fun o d a => breached = true ∧ o.key = "offender" ∧ d.key = "execution breach" ∧ a.key = "decision",
    fun o d => eligible = true ∧ o.key = "offender" ∧ d.key = "execution breach"⟩

def revised1371p5OffenseForBatch008 (review : ExecutionDutyViolationCaseByCanon1371p5) : EcclesialObligationOffensesByCanon1371 :=
  { revised1371OffenseForBatch008 with executionDutyReview := review }

theorem revised1371p5DutyForBatch008 (kind : ExecutablePenalDecisionKindByCanon1371p5) : NonexecutionPenaltyDutyByCanon1371p5
    (revised1371p5OffenseForBatch008 (revised1371p5ReviewForBatch008 kind true true true true)) :=
  canon1371p5_2021_breach_of_executable_sentence_or_penal_decree_requires_just_penalty _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

example : NonexecutionPenaltyDutyByCanon1371p5
    (revised1371p5OffenseForBatch008 (revised1371p5ReviewForBatch008 .executableSentence true true true true)) :=
  revised1371p5DutyForBatch008 .executableSentence

example : NonexecutionPenaltyDutyByCanon1371p5
    (revised1371p5OffenseForBatch008 (revised1371p5ReviewForBatch008 .executablePenalDecree true true true true)) :=
  revised1371p5DutyForBatch008 .executablePenalDecree

example : ¬ NonexecutionPenaltyDutyByCanon1371p5
    (revised1371p5OffenseForBatch008 (revised1371p5ReviewForBatch008 .executablePenalDecree false true true true)) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ NonexecutionPenaltyDutyByCanon1371p5
    (revised1371p5OffenseForBatch008 (revised1371p5ReviewForBatch008 .executableSentence true false true true)) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ NonexecutionPenaltyDutyByCanon1371p5
    (revised1371p5OffenseForBatch008 { revised1371p5ReviewForBatch008 .executablePenalDecree true true true true
      with decision := ⟨"other decision"⟩ }) := by
  intro h
  have wrong : ("other decision" : String) = "decision" := h.2.1.2.2
  contradiction

def revised1371p5CandidateForBatch008 (kind : NonexecutionPenaltyKindByCanon1371p5) (just imposed : Bool) :
    NonexecutionPenaltyCandidateByCanon1371p5 :=
  ⟨revised1371p5OffenseForBatch008 (revised1371p5ReviewForBatch008 .executablePenalDecree true true true true),
    ⟨"penalty"⟩,kind,fun o d p k => just = true ∧ o.key = "offender" ∧ d.key = "execution breach" ∧ p.key = "penalty" ∧ k = kind,
    fun o d p k => imposed = true ∧ o.key = "offender" ∧ d.key = "execution breach" ∧ p.key = "penalty" ∧ k = kind⟩

example : NonexecutionPenaltyDutyFulfilledByCanon1371p5 (revised1371p5CandidateForBatch008 .censure true true) :=
  ⟨revised1371p5DutyForBatch008 .executablePenalDecree,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : NonexecutionPenaltyDutyFulfilledByCanon1371p5 (revised1371p5CandidateForBatch008 .otherJustPenalty true true) :=
  ⟨revised1371p5DutyForBatch008 .executablePenalDecree,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ NonexecutionPenaltyDutyFulfilledByCanon1371p5 (revised1371p5CandidateForBatch008 .censure false true) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ NonexecutionPenaltyDutyFulfilledByCanon1371p5 (revised1371p5CandidateForBatch008 .censure true false) :=
  fun h => Bool.noConfusion h.2.2.1

-- Revised c1371 p6: actual information and same underlying delict,
-- operative canonical reporting duty and gravity-specific additional penalties.
def reporting1371LawForBatch008 : CanonLaw.Ontology.VersionId :=
  ⟨⟨⟨⟨"reporting law"⟩,1⟩,none,none⟩,"law"⟩

def revised1371p6ReviewForBatch008 (information duty neglected eligible : Bool) : ReportingFailureCaseByCanon1371p6 :=
  ⟨⟨"offender"⟩,⟨"omission"⟩,⟨"underlying"⟩,⟨"information"⟩,reporting1371LawForBatch008,
    fun i d => information = true ∧ i.key = "information" ∧ d.key = "underlying",
    fun l o i d => duty = true ∧ l = reporting1371LawForBatch008 ∧ o.key = "offender" ∧ i.key = "information" ∧ d.key = "underlying",
    fun o om i d => neglected = true ∧ o.key = "offender" ∧ om.key = "omission" ∧ i.key = "information" ∧ d.key = "underlying",
    fun o om => eligible = true ∧ o.key = "offender" ∧ om.key = "omission",
    fun o i => o.key = "offender" ∧ i.key = "information"⟩

def revised1371p6OffenseForBatch008 (review : ReportingFailureCaseByCanon1371p6) : EcclesialObligationOffensesByCanon1371 :=
  { revised1371OffenseForBatch008 with reportingFailureReview := review }

theorem revised1371p6DutyForBatch008 : RevisedReportingFailurePenaltyDutyByCanon1371p6
    (revised1371p6OffenseForBatch008 (revised1371p6ReviewForBatch008 true true true true)) :=
  canon1371p6_2021_negligent_failure_to_report_requires_listed_penalty _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩

example : ¬ FailureToReportTriggerByCanon1371p6
    (revised1371p6OffenseForBatch008 (revised1371p6ReviewForBatch008 true false true true)) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ FailureToReportTriggerByCanon1371p6
    (revised1371p6OffenseForBatch008 (revised1371p6ReviewForBatch008 true true false true)) :=
  fun h => Bool.noConfusion h.2.2.1.1

example : ¬ FailureToReportTriggerByCanon1371p6
    (revised1371p6OffenseForBatch008 { revised1371p6ReviewForBatch008 true true true true
      with underlyingDelict := ⟨"other delict"⟩ }) := by
  intro h
  have wrong : ("other delict" : String) = "underlying" := h.1.2.2
  contradiction

-- The Guide's external-forum qualification is an expressly supplied
-- reporting provenance, not inferred from receipt of information alone.
example : ¬ FailureToReportTriggerByCanon1371p6
    (revised1371p6OffenseForBatch008 { revised1371p6ReviewForBatch008 true true true true with
      reviewedExternalForumInformationForReportingDuty := fun _ _ => False }) :=
  fun h => h.2.2.2.2

def revised1371p6PenaltyForBatch008 (kind : ExpiatoryPenaltyKindByCanon1336)
    (primaryImposed additionalRequired additionalReviewed additionalImposed : Bool) :
    RevisedReportingFailurePenaltyCaseByCanon1371p6 :=
  ⟨revised1371p6OffenseForBatch008 (revised1371p6ReviewForBatch008 true true true true),
    ⟨"primary"⟩,⟨kind,.fixedTerm⟩,
    fun o d p descriptor => o.key = "offender" ∧ d.key = "omission" ∧ p.key = "primary" ∧ descriptor.kind = kind,
    fun o d p descriptor => primaryImposed = true ∧ o.key = "offender" ∧ d.key = "omission" ∧ p.key = "primary" ∧ descriptor.kind = kind,
    fun a => additionalRequired = true ∧ a.key = "additional",
    fun o d p additionalSet => additionalReviewed = true ∧ o.key = "offender" ∧ d.key = "omission" ∧ p.key = "primary" ∧
      additionalSet = (fun a => additionalRequired = true ∧ a.key = "additional"),
    fun o d a => additionalImposed = true ∧ o.key = "offender" ∧ d.key = "omission" ∧ a.key = "additional"⟩

example : RevisedReportingFailurePenaltyDutyFulfilledByCanon1371p6
    (revised1371p6PenaltyForBatch008 .ecclesiasticalFine true true true true) :=
  ⟨⟨revised1371p6DutyForBatch008,by intro h; contradiction,⟨rfl,rfl,rfl,rfl⟩⟩,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,
    fun additional required => ⟨fun same => by
      have wrong : ("primary" : String) = "additional" := (congrArg (fun a => a.key) same).symm.trans required.2
      contradiction,⟨rfl,rfl,rfl,required.2⟩⟩⟩

-- Empty required set is allowed only when positively reviewed.
example : RevisedReportingFailurePenaltyDutyFulfilledByCanon1371p6
    (revised1371p6PenaltyForBatch008 .ecclesiasticalFine true false true false) :=
  ⟨⟨revised1371p6DutyForBatch008,by intro h; contradiction,⟨rfl,rfl,rfl,rfl⟩⟩,
    ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,
    fun _ required => False.elim (Bool.noConfusion required.1)⟩

example : ¬ RevisedReportingFailurePenaltyDutyFulfilledByCanon1371p6
    (revised1371p6PenaltyForBatch008 .dismissFromClericalState true true true true) :=
  fun h => h.1.2.1 rfl

example : ¬ RevisedReportingFailurePenaltyDutyFulfilledByCanon1371p6
    (revised1371p6PenaltyForBatch008 .ecclesiasticalFine false true true true) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ RevisedReportingFailurePenaltyDutyFulfilledByCanon1371p6
    (revised1371p6PenaltyForBatch008 .ecclesiasticalFine true false false false) :=
  fun h => Bool.noConfusion h.2.2.1.1

example : ¬ RevisedReportingFailurePenaltyDutyFulfilledByCanon1371p6
    (revised1371p6PenaltyForBatch008 .ecclesiasticalFine true true true false) :=
  fun h => Bool.noConfusion (h.2.2.2 ⟨"additional"⟩ ⟨rfl,rfl⟩).2.1

-- Original c1372: historical identical wording to revised c1366. Actual
-- recourse against the same proved pontifical act to either named body.
def original1372ForBatch008 (destination : AppealDestinationByCanon1366) (imposed : Bool) :
    OriginalPontificalAppealByCanon1372 :=
  ⟨⟨"offender"⟩,⟨"recourse"⟩,⟨"papal act"⟩,destination,
    fun act => act.key = "papal act",
    fun o appeal act forum => o.key = "offender" ∧ appeal.key = "recourse" ∧ act.key = "papal act" ∧ forum = destination,
    fun o appeal => o.key = "offender" ∧ appeal.key = "recourse",
    fun o appeal penalty => imposed = true ∧ o.key = "offender" ∧ appeal.key = "recourse" ∧ penalty.key = "censure"⟩

example : OriginalCensureDutyByCanon1372 (original1372ForBatch008 .ecumenicalCouncil false) :=
  canon1372_1983_appeal_against_pontifical_act_requires_censure _
    ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩

example : OriginalCensureDutyFulfilledByCanon1372 (original1372ForBatch008 .collegeOfBishops true) :=
  ⟨⟨rfl,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨⟨"censure"⟩,rfl,rfl,rfl,rfl⟩⟩

example : ¬ OriginalCensureDutyByCanon1372
    { original1372ForBatch008 .ecumenicalCouncil false with challengedAct := ⟨"other act"⟩ } := by
  intro h
  have wrong : ("other act" : String) = "papal act" := h.1
  contradiction

example : ¬ OriginalCensureDutyByCanon1372
    { original1372ForBatch008 .ecumenicalCouncil true with destination := .collegeOfBishops } := by
  intro h
  have wrong : AppealDestinationByCanon1366.collegeOfBishops = .ecumenicalCouncil := h.2.1.2.2.2
  contradiction

example : ¬ OriginalCensureDutyFulfilledByCanon1372 (original1372ForBatch008 .collegeOfBishops false) := by
  intro h
  rcases h.2 with ⟨_,imposed⟩
  exact Bool.noConfusion imposed.1

-- Revised c1372 heading: penalty duty follows either listed source
-- class for the same alleged offender/delict, with actual imposition
-- distinct from selection of a permitted c1336 section 2--4 descriptor.
def revised1372MinistryReviewForBatch008 (ministry power lawfulSacred lawfulGoods blocked exercisedPower exercisedMinistry intimidation : Bool)
    (exerciseAt intimidationAt : Nat) : MinistryOrSacredUseCaseByCanon1372p1i1 :=
  ⟨⟨"activity"⟩,⟨"use"⟩,⟨"resource"⟩,⟨"target"⟩,⟨"prior exercise"⟩,⟨exerciseAt⟩,⟨intimidationAt⟩,
    fun o d event => ministry = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ event.key = "activity",
    fun o d event => power = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ event.key = "activity",
    fun u thing => lawfulSacred = true ∧ u.key = "use" ∧ thing.key = "resource",
    fun u thing => lawfulGoods = true ∧ u.key = "use" ∧ thing.key = "resource",
    fun o d u thing => blocked = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ u.key = "use" ∧ thing.key = "resource",
    fun target exercise t => exercisedPower = true ∧ target.key = "target" ∧ exercise.key = "prior exercise" ∧ t.tick = exerciseAt,
    fun target exercise t => exercisedMinistry = true ∧ target.key = "target" ∧ exercise.key = "prior exercise" ∧ t.tick = exerciseAt,
    fun o d target t => intimidation = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ target.key = "target" ∧ t.tick = intimidationAt⟩

def revised1372ElectionReviewForBatch008 (canonical hindered elector elected intimidated : Bool) :
    ElectionInterferenceCaseByCanon1372p1i2 :=
  ⟨⟨"election"⟩,⟨"participant"⟩,
    fun e => canonical = true ∧ e.key = "election",
    fun o d e => hindered = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ e.key = "election",
    fun p e => elector = true ∧ p.key = "participant" ∧ e.key = "election",
    fun p e => elected = true ∧ p.key = "participant" ∧ e.key = "election",
    fun o d e p => intimidated = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ e.key = "election" ∧ p.key = "participant"⟩

def revised1372FactsForBatch008 (ministry election eligible : Bool) : EcclesialLibertyInterferenceByCanon1372 :=
  ⟨⟨"offender"⟩,⟨"interference"⟩,
    revised1372MinistryReviewForBatch008 ministry false false false false false false false 10 11,
    revised1372ElectionReviewForBatch008 true election false false false,
    fun o d => eligible = true ∧ o.key = "offender" ∧ d.key = "interference"⟩

theorem revised1372MinistryDutyForBatch008 :
    RevisedLibertyInterferencePenaltyDutyByCanon1372 (revised1372FactsForBatch008 true false true) :=
  canon1372_2021_listed_interference_requires_penalty _
    (Or.inl (Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩))) ⟨rfl,rfl,rfl⟩

example : RevisedLibertyInterferencePenaltyDutyByCanon1372 (revised1372FactsForBatch008 false true true) :=
  canon1372_2021_listed_interference_requires_penalty _
    (Or.inr (Or.inl ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩)) ⟨rfl,rfl,rfl⟩

example : ¬ RevisedLibertyInterferencePenaltyDutyByCanon1372 (revised1372FactsForBatch008 true false false) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ RevisedLibertyInterferencePenaltyDutyByCanon1372 (revised1372FactsForBatch008 false false true) := by
  intro h
  rcases h.1 with ministry | election
  · rcases ministry with impeded | intimidated
    · rcases impeded with ministry | power | use
      · exact Bool.noConfusion ministry.1
      · exact Bool.noConfusion power.1
      · exact Bool.noConfusion use.2.1
    · exact Bool.noConfusion intimidated.2.1.1
  · rcases election with impeded | intimidated
    · exact Bool.noConfusion impeded.2.1
    · exact Bool.noConfusion intimidated.2.2.1

def revised1372PenaltyForBatch008 (kind : ExpiatoryPenaltyKindByCanon1336) (reviewed imposed : Bool) :
    EcclesialLibertyPenaltyByCanon1372 :=
  ⟨revised1372FactsForBatch008 true false true,⟨"penalty"⟩,⟨kind,.fixedTerm⟩,
    fun o d p descriptor => reviewed = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ p.key = "penalty" ∧ descriptor.kind = kind,
    fun o d p descriptor => imposed = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ p.key = "penalty" ∧ descriptor.kind = kind⟩

example : RevisedLibertyInterferencePenaltyDutyFulfilledByCanon1372
    (revised1372PenaltyForBatch008 .ecclesiasticalFine true true) :=
  ⟨⟨revised1372MinistryDutyForBatch008,by intro h; contradiction,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : PenaltyRouteByCanon1372 (revised1372PenaltyForBatch008 .prohibitGovernanceAct true false) :=
  ⟨revised1372MinistryDutyForBatch008,by intro h; contradiction,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ PenaltyRouteByCanon1372 (revised1372PenaltyForBatch008 .dismissFromClericalState true true) :=
  fun h => h.2.1 rfl

example : ¬ PenaltyRouteByCanon1372 (revised1372PenaltyForBatch008 .depriveOfficeOrFunction false true) :=
  fun h => Bool.noConfusion h.2.2.1

example : ¬ RevisedLibertyInterferencePenaltyDutyFulfilledByCanon1372
    (revised1372PenaltyForBatch008 .depriveOfficeOrFunction true false) :=
  fun h => Bool.noConfusion h.2.1

-- Revised c1372 n1: separate actual ministry/power impediments,
-- same lawful use of either resource class, or intimidation of the
-- person who already exercised ministry or power.
def revised1372MinistryFactsForBatch008 (review : MinistryOrSacredUseCaseByCanon1372p1i1) :
    EcclesialLibertyInterferenceByCanon1372 :=
  { revised1372FactsForBatch008 false false true with ministryOrUseReview := review }

example : MinistryOrSacredUseInterferenceByCanon1372p1i1
    (revised1372MinistryFactsForBatch008 (revised1372MinistryReviewForBatch008 true false false false false false false false 10 11)) :=
  Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩)

example : MinistryOrSacredUseInterferenceByCanon1372p1i1
    (revised1372MinistryFactsForBatch008 (revised1372MinistryReviewForBatch008 false true false false false false false false 10 11)) :=
  Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))

example : RevisedLibertyInterferencePenaltyDutyByCanon1372
    (revised1372MinistryFactsForBatch008 (revised1372MinistryReviewForBatch008 false false true false true false false false 10 11)) :=
  canon1372p1i1_2021_ministry_or_use_interference_requires_listed_penalty _
    (Or.inl (Or.inr (Or.inr ⟨Or.inl ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩))) ⟨rfl,rfl,rfl⟩

example : MinistryOrSacredUseInterferenceByCanon1372p1i1
    (revised1372MinistryFactsForBatch008 (revised1372MinistryReviewForBatch008 false false false true true false false false 10 11)) :=
  Or.inl (Or.inr (Or.inr ⟨Or.inr ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩))

example : MinistryOrSacredUseInterferenceByCanon1372p1i1
    (revised1372MinistryFactsForBatch008 (revised1372MinistryReviewForBatch008 false false false false false true false true 10 11)) :=
  Or.inr ⟨Or.inl ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,by decide⟩

example : MinistryOrSacredUseInterferenceByCanon1372p1i1
    (revised1372MinistryFactsForBatch008 (revised1372MinistryReviewForBatch008 false false false false false false true true 10 11)) :=
  Or.inr ⟨Or.inr ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,by decide⟩

example : ¬ MinistryPowerOrLawfulUseImpedimentByCanon1372p1i1
    (revised1372MinistryFactsForBatch008 (revised1372MinistryReviewForBatch008 false false false false true false false false 10 11)) := by
  intro h
  rcases h with ministry | power | use
  · exact Bool.noConfusion ministry.1
  · exact Bool.noConfusion power.1
  · exact use.1.elim (fun sacred => Bool.noConfusion sacred.1) (fun goods => Bool.noConfusion goods.1)

example : ¬ MinistryPowerOrLawfulUseImpedimentByCanon1372p1i1
    (revised1372MinistryFactsForBatch008 { revised1372MinistryReviewForBatch008 false false true false true false false false 10 11
      with sacredThingOrGoods := ⟨"different resource"⟩ }) := by
  intro h
  rcases h with ministry | power | use
  · exact Bool.noConfusion ministry.1
  · exact Bool.noConfusion power.1
  · have wrong : ("different resource" : String) = "resource" := use.2.2.2.2.2
    contradiction

example : ¬ SubsequentMinistryOrPowerIntimidationByCanon1372p1i1
    (revised1372MinistryFactsForBatch008 (revised1372MinistryReviewForBatch008 false false false false false false false true 10 11)) :=
  fun h => h.1.elim (fun power => Bool.noConfusion power.1) (fun ministry => Bool.noConfusion ministry.1)

example : ¬ SubsequentMinistryOrPowerIntimidationByCanon1372p1i1
    (revised1372MinistryFactsForBatch008 { revised1372MinistryReviewForBatch008 false false false false false true false true 10 11
      with intimidatedPerson := ⟨"different person"⟩ }) := by
  intro h
  have wrong : ("different person" : String) = "target" := h.2.1.2.2.2.1
  contradiction

example : ¬ SubsequentMinistryOrPowerIntimidationByCanon1372p1i1
    (revised1372MinistryFactsForBatch008 (revised1372MinistryReviewForBatch008 false false false false false true false true 10 10)) :=
  canon1372p1i1_intimidation_requires_subsequent_actual_exercise _ (by decide)

example : ¬ SubsequentMinistryOrPowerIntimidationByCanon1372p1i1
    (revised1372MinistryFactsForBatch008 (revised1372MinistryReviewForBatch008 false false false false false true false true 10 9)) :=
  canon1372p1i1_intimidation_requires_subsequent_actual_exercise _ (by decide)

-- Revised c1372 n2: the same canonical election, actual impediment or
-- actual elector/elected person intimidated. A declaration of invalidity
-- is not needed for this source-relative offense trigger.
def revised1372ElectionFactsForBatch008 (review : ElectionInterferenceCaseByCanon1372p1i2) :
    EcclesialLibertyInterferenceByCanon1372 :=
  { revised1372FactsForBatch008 false false true with electionReview := review }

example : RevisedLibertyInterferencePenaltyDutyByCanon1372
    (revised1372ElectionFactsForBatch008 (revised1372ElectionReviewForBatch008 true true false false false)) :=
  canon1372p1i2_2021_election_interference_requires_listed_penalty _
    (Or.inl ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩) ⟨rfl,rfl,rfl⟩

example : ElectionInterferenceByCanon1372p1i2
    (revised1372ElectionFactsForBatch008 (revised1372ElectionReviewForBatch008 true false true false true)) :=
  Or.inr ⟨⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : ElectionInterferenceByCanon1372p1i2
    (revised1372ElectionFactsForBatch008 (revised1372ElectionReviewForBatch008 true false false true true)) :=
  Or.inr ⟨⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ ElectionInterferenceByCanon1372p1i2
    (revised1372ElectionFactsForBatch008 (revised1372ElectionReviewForBatch008 false true true true true)) :=
  fun h => h.elim (fun impeded => Bool.noConfusion impeded.1.1)
    (fun intimidated => Bool.noConfusion intimidated.1.1)

example : ¬ ElectionParticipantIntimidationByCanon1372p1i2
    (revised1372ElectionFactsForBatch008 (revised1372ElectionReviewForBatch008 true false false false true)) :=
  fun h => h.2.1.elim (fun elector => Bool.noConfusion elector.1) (fun elected => Bool.noConfusion elected.1)

example : ¬ ElectionParticipantIntimidationByCanon1372p1i2
    (revised1372ElectionFactsForBatch008 { revised1372ElectionReviewForBatch008 true false true false true
      with intimidatedPerson := ⟨"different participant"⟩ }) := by
  intro h
  have wrong : ("different participant" : String) = "participant" := h.2.2.2.2.2.2
  contradiction

example : ¬ ElectionInterferenceByCanon1372p1i2
    (revised1372ElectionFactsForBatch008 { revised1372ElectionReviewForBatch008 true true true true true
      with election := ⟨"another election"⟩ }) := by
  intro h
  rcases h with impeded | intimidated
  · have wrong : ("another election" : String) = "election" := impeded.1.2
    contradiction
  · have wrong : ("another election" : String) = "election" := intimidated.1.2
    contradiction

-- Historical c1373: two conditionally reviewed audience-scope readings,
-- separate actual subject disobedience, and distinct penalty fulfillment.
def original1373FactsForBatch008 (scope : Option OriginalIncitementScopeByCanon1373)
    (pub among animosities hatred power ministry causal disobedience reviewed interdict other : Bool) :
    OriginalProvocationByCanon1373 where
  offender := ⟨"offender"⟩
  delict := ⟨"provocation"⟩
  target := .physical ⟨"ordinary"⟩
  audience := .juridic ⟨"audience"⟩
  provokingAct := ⟨"ecclesial-act"⟩
  reviewedScope := scope
  actualApostolicSee := fun t => t = .juridic ⟨"see"⟩
  actualOrdinary := fun t => t = .physical ⟨"ordinary"⟩
  audienceAreSubjectsOf := fun a t => among = true ∧ a = .juridic ⟨"audience"⟩ ∧ t = .physical ⟨"ordinary"⟩
  actualPublicIncitement := fun o d a => pub = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ a = .juridic ⟨"audience"⟩
  actuallyIncitesAnimosities := fun o d a t => animosities = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ a = .juridic ⟨"audience"⟩ ∧ t = .physical ⟨"ordinary"⟩
  actuallyIncitesHatred := fun o d a t => hatred = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ a = .juridic ⟨"audience"⟩ ∧ t = .physical ⟨"ordinary"⟩
  actualActOfEcclesiasticalPower := fun a => power = true ∧ a.key = "ecclesial-act"
  actualActOfEcclesiasticalMinistry := fun a => ministry = true ∧ a.key = "ecclesial-act"
  sameIncitementBecauseOfAct := fun o d t a => causal = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ t = .physical ⟨"ordinary"⟩ ∧ a.key = "ecclesial-act"
  actuallyProvokesSubjectDisobedience := fun o d a t => disobedience = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ a = .juridic ⟨"audience"⟩ ∧ t = .physical ⟨"ordinary"⟩
  reviewedGeneralPenaltyConditions := fun o d => reviewed = true ∧ o.key = "offender" ∧ d.key = "provocation"
  actualInterdictImposed := fun o d p => interdict = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ p.key = "penalty"
  actualOtherJustPenaltyImposed := fun o d p => other = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ p.key = "penalty"

-- Public hostility among subjects supports both reviewed alternatives.
example : OriginalInterdictOrJustPenaltyDutyByCanon1373
    (original1373FactsForBatch008 (some .publicAmongSubjects) true true true false true false true false true false false) := by
  simp [OriginalInterdictOrJustPenaltyDutyByCanon1373, OriginalHostilityIncitementByCanon1373,
    OriginalTargetByCanon1373, OriginalIncitementAudienceScopeByCanon1373, original1373FactsForBatch008]

-- Private hatred among subjects distinguishes the two readings.
example : OriginalHostilityIncitementByCanon1373
    (original1373FactsForBatch008 (some .publicOrAmongSubjects) false true false true false true true false true false false) := by
  simp [OriginalHostilityIncitementByCanon1373, OriginalTargetByCanon1373,
    OriginalIncitementAudienceScopeByCanon1373, original1373FactsForBatch008]

example : ¬ OriginalHostilityIncitementByCanon1373
    (original1373FactsForBatch008 (some .publicAmongSubjects) false true false true false true true false true false false) := by
  simp [OriginalHostilityIncitementByCanon1373, OriginalTargetByCanon1373,
    OriginalIncitementAudienceScopeByCanon1373, original1373FactsForBatch008]

-- Public hostility toward the Ordinary without a subject audience
-- independently distinguishes the alternatives.
example : OriginalHostilityIncitementByCanon1373
    (original1373FactsForBatch008 (some .publicOrAmongSubjects) true false true false true false true false true false false) := by
  simp [OriginalHostilityIncitementByCanon1373, OriginalTargetByCanon1373,
    OriginalIncitementAudienceScopeByCanon1373, original1373FactsForBatch008]

example : ¬ OriginalHostilityIncitementByCanon1373
    (original1373FactsForBatch008 (some .publicAmongSubjects) true false true false true false true false true false false) := by
  simp [OriginalHostilityIncitementByCanon1373, OriginalTargetByCanon1373,
    OriginalIncitementAudienceScopeByCanon1373, original1373FactsForBatch008]

example : ¬ OriginalHostilityIncitementByCanon1373
    (original1373FactsForBatch008 none true true true true true true true false true false false) :=
  canon1373_1983_unreviewed_scope_does_not_establish_hostility_route _ rfl

example : ¬ OriginalHostilityIncitementByCanon1373
    { original1373FactsForBatch008 (some .publicAmongSubjects) true true true true true true true false true false false
      with provokingAct := ⟨"unrelated-act"⟩ } := by
  simp [OriginalHostilityIncitementByCanon1373, OriginalTargetByCanon1373,
    OriginalIncitementAudienceScopeByCanon1373, original1373FactsForBatch008]

example : ¬ OriginalHostilityIncitementByCanon1373
    (original1373FactsForBatch008 (some .publicAmongSubjects) true true true false true false false false true false false) := by
  simp [OriginalHostilityIncitementByCanon1373, OriginalTargetByCanon1373,
    OriginalIncitementAudienceScopeByCanon1373, original1373FactsForBatch008]

-- The other statutory alternative remains available with no hostility,
-- no provoking act, no scope selection and no publicity.
example : OriginalInterdictOrJustPenaltyDutyByCanon1373
    (original1373FactsForBatch008 none false true false false false false false true true false false) := by
  simp [OriginalInterdictOrJustPenaltyDutyByCanon1373, OriginalSubjectDisobedienceProvocationByCanon1373,
    OriginalTargetByCanon1373, original1373FactsForBatch008]

example : ¬ OriginalInterdictOrJustPenaltyDutyByCanon1373
    (original1373FactsForBatch008 none false false false false false false false true true false false) := by
  simp [OriginalInterdictOrJustPenaltyDutyByCanon1373, OriginalHostilityIncitementByCanon1373,
    OriginalSubjectDisobedienceProvocationByCanon1373, OriginalTargetByCanon1373,
    OriginalIncitementAudienceScopeByCanon1373, original1373FactsForBatch008]

example : ¬ OriginalSubjectDisobedienceProvocationByCanon1373
    { original1373FactsForBatch008 none false true false false false false false true true false false
      with target := .physical ⟨"unrelated-authority"⟩ } := by
  simp [OriginalSubjectDisobedienceProvocationByCanon1373, OriginalTargetByCanon1373, original1373FactsForBatch008]

example : ¬ OriginalInterdictOrJustPenaltyDutyByCanon1373
    (original1373FactsForBatch008 none false true false false false false false true false true true) := by
  simp [OriginalInterdictOrJustPenaltyDutyByCanon1373, original1373FactsForBatch008]

-- Either actual source-listed penalty fulfills the obligation. Neither
-- actual imposition follows merely from establishment of the obligation.
example : OriginalInterdictOrJustPenaltyDutyFulfilledByCanon1373
    (original1373FactsForBatch008 none false true false false false false false true true true false) := by
  have duty : OriginalInterdictOrJustPenaltyDutyByCanon1373
      (original1373FactsForBatch008 none false true false false false false false true true true false) := by
    simp [OriginalInterdictOrJustPenaltyDutyByCanon1373, OriginalSubjectDisobedienceProvocationByCanon1373,
      OriginalTargetByCanon1373, original1373FactsForBatch008]
  exact ⟨duty, ⟨⟨"penalty"⟩, Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩⟩

example : OriginalInterdictOrJustPenaltyDutyFulfilledByCanon1373
    (original1373FactsForBatch008 none false true false false false false false true true false true) := by
  have duty : OriginalInterdictOrJustPenaltyDutyByCanon1373
      (original1373FactsForBatch008 none false true false false false false false true true false true) := by
    simp [OriginalInterdictOrJustPenaltyDutyByCanon1373, OriginalSubjectDisobedienceProvocationByCanon1373,
      OriginalTargetByCanon1373, original1373FactsForBatch008]
  exact ⟨duty, ⟨⟨"penalty"⟩, Or.inr ⟨rfl,rfl,rfl,rfl⟩⟩⟩

example : ¬ OriginalInterdictOrJustPenaltyDutyFulfilledByCanon1373
    (original1373FactsForBatch008 none false true false false false false false true true false false) := by
  simp [OriginalInterdictOrJustPenaltyDutyFulfilledByCanon1373, original1373FactsForBatch008]

-- Revised c1373: publicity and motive restrict the hostility route;
-- the distinct provocation of disobedience does not have those gates.
def revised1373FactsForBatch008 (pub animosities hatred office duty causal disobedience reviewed interdict other : Bool) :
    PublicIncitementByCanon1373 where
  offender := ⟨"offender"⟩
  delict := ⟨"provocation"⟩
  target := .physical ⟨"ordinary"⟩
  audience := .juridic ⟨"audience"⟩
  provokingAct := ⟨"ecclesial-act"⟩
  actualApostolicSee := fun t => t = .juridic ⟨"see"⟩
  actualOrdinary := fun t => t = .physical ⟨"ordinary"⟩
  actualPublicIncitement := fun o d a => pub = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ a = .juridic ⟨"audience"⟩
  actuallyIncitesAnimosities := fun o d a t => animosities = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ a = .juridic ⟨"audience"⟩ ∧ t = .physical ⟨"ordinary"⟩
  actuallyIncitesHatred := fun o d a t => hatred = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ a = .juridic ⟨"audience"⟩ ∧ t = .physical ⟨"ordinary"⟩
  actualActOfEcclesiasticalOffice := fun a => office = true ∧ a.key = "ecclesial-act"
  actualActOfEcclesiasticalDuty := fun a => duty = true ∧ a.key = "ecclesial-act"
  sameIncitementBecauseOfAct := fun o d t a => causal = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ t = .physical ⟨"ordinary"⟩ ∧ a.key = "ecclesial-act"
  actuallyProvokesDisobedience := fun o d a t => disobedience = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ a = .juridic ⟨"audience"⟩ ∧ t = .physical ⟨"ordinary"⟩
  reviewedGeneralPenaltyConditions := fun o d => reviewed = true ∧ o.key = "offender" ∧ d.key = "provocation"
  actualInterdictImposed := fun o d p => interdict = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ p.key = "penalty"
  actualOtherJustPenaltyImposed := fun o d p => other = true ∧ o.key = "offender" ∧ d.key = "provocation" ∧ p.key = "penalty"

example : RevisedInterdictOrJustPenaltyDutyByCanon1373
    (revised1373FactsForBatch008 true true false true false true false true false false) := by
  simp [RevisedInterdictOrJustPenaltyDutyByCanon1373, PenalTriggerByCanon1373,
    RevisedPublicHostilityIncitementByCanon1373, RevisedTargetByCanon1373, revised1373FactsForBatch008]

example : RevisedPublicHostilityIncitementByCanon1373
    (revised1373FactsForBatch008 true false true false true true false true false false) := by
  simp [RevisedPublicHostilityIncitementByCanon1373, RevisedTargetByCanon1373, revised1373FactsForBatch008]

example : ¬ RevisedPublicHostilityIncitementByCanon1373
    (revised1373FactsForBatch008 false true true true true true false true false false) :=
  canon1373_nonpublic_conduct_does_not_meet_public_incitement_trigger _ (by simp [revised1373FactsForBatch008])

example : ¬ RevisedPublicHostilityIncitementByCanon1373
    (revised1373FactsForBatch008 true true true false false true false true false false) := by
  simp [RevisedPublicHostilityIncitementByCanon1373, RevisedTargetByCanon1373, revised1373FactsForBatch008]

example : ¬ RevisedPublicHostilityIncitementByCanon1373
    (revised1373FactsForBatch008 true true true true false false false true false false) := by
  simp [RevisedPublicHostilityIncitementByCanon1373, RevisedTargetByCanon1373, revised1373FactsForBatch008]

example : ¬ RevisedPublicHostilityIncitementByCanon1373
    { revised1373FactsForBatch008 true true true true true true false true false false with
      provokingAct := ⟨"unrelated-act"⟩ } := by
  simp [RevisedPublicHostilityIncitementByCanon1373, RevisedTargetByCanon1373, revised1373FactsForBatch008]

-- Private actual provocation without an office/duty motive remains the
-- second route. The first route may fail; it is not required for the second.
example : RevisedInterdictOrJustPenaltyDutyByCanon1373
    (revised1373FactsForBatch008 false false false false false false true true false false) := by
  simp [RevisedInterdictOrJustPenaltyDutyByCanon1373, PenalTriggerByCanon1373,
    RevisedDisobedienceProvocationByCanon1373, RevisedTargetByCanon1373, revised1373FactsForBatch008]

example : ¬ PenalTriggerByCanon1373
    { revised1373FactsForBatch008 true true true true true true true true false false with
      target := .physical ⟨"unrelated-authority"⟩ } := by
  simp [PenalTriggerByCanon1373, RevisedPublicHostilityIncitementByCanon1373,
    RevisedDisobedienceProvocationByCanon1373, RevisedTargetByCanon1373, revised1373FactsForBatch008]

example : ¬ RevisedDisobedienceProvocationByCanon1373
    { revised1373FactsForBatch008 false false false false false false true true false false with
      audience := .juridic ⟨"unrelated-audience"⟩ } := by
  simp [RevisedDisobedienceProvocationByCanon1373, RevisedTargetByCanon1373, revised1373FactsForBatch008]

example : ¬ PenalTriggerByCanon1373
    (revised1373FactsForBatch008 true false false true true true false true false false) := by
  simp [PenalTriggerByCanon1373, RevisedPublicHostilityIncitementByCanon1373,
    RevisedDisobedienceProvocationByCanon1373, RevisedTargetByCanon1373, revised1373FactsForBatch008]

example : ¬ RevisedInterdictOrJustPenaltyDutyByCanon1373
    (revised1373FactsForBatch008 false false false false false false true false true true) := by
  simp [RevisedInterdictOrJustPenaltyDutyByCanon1373, revised1373FactsForBatch008]

example : RevisedInterdictOrJustPenaltyDutyFulfilledByCanon1373
    (revised1373FactsForBatch008 false false false false false false true true true false) := by
  have duty : RevisedInterdictOrJustPenaltyDutyByCanon1373
      (revised1373FactsForBatch008 false false false false false false true true true false) := by
    simp [RevisedInterdictOrJustPenaltyDutyByCanon1373, PenalTriggerByCanon1373,
      RevisedDisobedienceProvocationByCanon1373, RevisedTargetByCanon1373, revised1373FactsForBatch008]
  exact ⟨duty, ⟨⟨"penalty"⟩, Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩⟩

example : RevisedInterdictOrJustPenaltyDutyFulfilledByCanon1373
    (revised1373FactsForBatch008 false false false false false false true true false true) := by
  have duty : RevisedInterdictOrJustPenaltyDutyByCanon1373
      (revised1373FactsForBatch008 false false false false false false true true false true) := by
    simp [RevisedInterdictOrJustPenaltyDutyByCanon1373, PenalTriggerByCanon1373,
      RevisedDisobedienceProvocationByCanon1373, RevisedTargetByCanon1373, revised1373FactsForBatch008]
  exact ⟨duty, ⟨⟨"penalty"⟩, Or.inr ⟨rfl,rfl,rfl,rfl⟩⟩⟩

example : ¬ RevisedInterdictOrJustPenaltyDutyFulfilledByCanon1373
    (revised1373FactsForBatch008 false false false false false false true true false false) := by
  simp [RevisedInterdictOrJustPenaltyDutyFulfilledByCanon1373, revised1373FactsForBatch008]

-- Historical c1374: the plot and joining/promotion/direction must
-- concern the same association and conduct. Promotion requires interdict.
def original1374FactsForBatch008 (plot join promote direct reviewed justPenalty interdict : Bool) :
    OriginalAntiChurchAssociationByCanon1374 where
  offender := ⟨"offender"⟩
  delict := ⟨"conduct"⟩
  association := ⟨"association"⟩
  actualAssociationPlotsAgainstChurch := fun a d => plot = true ∧ a.key = "association" ∧ d.key = "conduct"
  actuallyJoinsAssociation := fun o d a => join = true ∧ o.key = "offender" ∧ d.key = "conduct" ∧ a.key = "association"
  actuallyPromotesAssociation := fun o d a => promote = true ∧ o.key = "offender" ∧ d.key = "conduct" ∧ a.key = "association"
  actuallyDirectsAssociation := fun o d a => direct = true ∧ o.key = "offender" ∧ d.key = "conduct" ∧ a.key = "association"
  reviewedGeneralPenaltyConditions := fun o d => reviewed = true ∧ o.key = "offender" ∧ d.key = "conduct"
  actualJustPenaltyImposed := fun o d p => justPenalty = true ∧ o.key = "offender" ∧ d.key = "conduct" ∧ p.key = "penalty"
  actualInterdictImposed := fun o d p => interdict = true ∧ o.key = "offender" ∧ d.key = "conduct" ∧ p.key = "penalty"

example : OriginalAssociationPenaltyByCanon1374
    (original1374FactsForBatch008 true true false false true false false) .memberJustPenalty := by
  simp [OriginalAssociationPenaltyByCanon1374, OriginalAssociationMembershipOffenseByCanon1374, original1374FactsForBatch008]

example : OriginalAssociationPenaltyByCanon1374
    (original1374FactsForBatch008 true false true false true false false) .promoterInterdict := by
  simp [OriginalAssociationPenaltyByCanon1374, OriginalAssociationPromotionOrDirectionOffenseByCanon1374, original1374FactsForBatch008]

example : OriginalAssociationPenaltyByCanon1374
    (original1374FactsForBatch008 true false false true true false false) .promoterInterdict := by
  simp [OriginalAssociationPenaltyByCanon1374, OriginalAssociationPromotionOrDirectionOffenseByCanon1374, original1374FactsForBatch008]

example (kind : OriginalAssociationPenaltyKindByCanon1374) : ¬ OriginalAssociationPenaltyByCanon1374
    (original1374FactsForBatch008 false true true true true true true) kind := by
  cases kind <;> simp [OriginalAssociationPenaltyByCanon1374, OriginalAssociationMembershipOffenseByCanon1374,
    OriginalAssociationPromotionOrDirectionOffenseByCanon1374, original1374FactsForBatch008]

example (kind : OriginalAssociationPenaltyKindByCanon1374) : ¬ OriginalAssociationPenaltyByCanon1374
    ({ original1374FactsForBatch008 true true true true true true true with association := ⟨"other-association"⟩ }) kind := by
  cases kind <;> simp [OriginalAssociationPenaltyByCanon1374, OriginalAssociationMembershipOffenseByCanon1374,
    OriginalAssociationPromotionOrDirectionOffenseByCanon1374, original1374FactsForBatch008]

example (kind : OriginalAssociationPenaltyKindByCanon1374) : ¬ OriginalAssociationPenaltyByCanon1374
    (original1374FactsForBatch008 true false false false true false false) kind := by
  cases kind <;> simp [OriginalAssociationPenaltyByCanon1374, OriginalAssociationMembershipOffenseByCanon1374,
    OriginalAssociationPromotionOrDirectionOffenseByCanon1374, original1374FactsForBatch008]

example (kind : OriginalAssociationPenaltyKindByCanon1374) : ¬ OriginalAssociationPenaltyByCanon1374
    (original1374FactsForBatch008 true true true true false false false) kind := by
  simp [OriginalAssociationPenaltyByCanon1374, original1374FactsForBatch008]

example : ¬ OriginalAssociationPenaltyDutiesFulfilledByCanon1374
    (original1374FactsForBatch008 true true true false true true false) := by
  intro h
  have duty : OriginalAssociationPenaltyByCanon1374
      (original1374FactsForBatch008 true true true false true true false) .promoterInterdict := by
    simp [OriginalAssociationPenaltyByCanon1374, OriginalAssociationPromotionOrDirectionOffenseByCanon1374, original1374FactsForBatch008]
  obtain ⟨penalty, imposed⟩ := h.2.2 duty
  exact Bool.noConfusion imposed.1

-- A single actual interdict may also be reviewed as a just penalty.
example : OriginalAssociationPenaltyDutiesFulfilledByCanon1374
    (original1374FactsForBatch008 true true true true true true true) := by
  refine ⟨⟨.promoterInterdict, ?_⟩, ?_, ?_⟩
  · simp [OriginalAssociationPenaltyByCanon1374, OriginalAssociationPromotionOrDirectionOffenseByCanon1374, original1374FactsForBatch008]
  · intro _
    exact ⟨⟨"penalty"⟩,rfl,rfl,rfl,rfl⟩
  · intro _
    exact ⟨⟨"penalty"⟩,rfl,rfl,rfl,rfl⟩

example : OriginalAssociationPenaltyDutiesFulfilledByCanon1374
    (original1374FactsForBatch008 true true false false true true false) := by
  refine ⟨⟨.memberJustPenalty, ?_⟩, ?_, ?_⟩
  · simp [OriginalAssociationPenaltyByCanon1374, OriginalAssociationMembershipOffenseByCanon1374, original1374FactsForBatch008]
  · intro _
    exact ⟨⟨"penalty"⟩,rfl,rfl,rfl,rfl⟩
  · intro duty
    have noRoute : ¬ OriginalAssociationPenaltyByCanon1374
        (original1374FactsForBatch008 true true false false true true false) .promoterInterdict := by
      simp [OriginalAssociationPenaltyByCanon1374, OriginalAssociationPromotionOrDirectionOffenseByCanon1374, original1374FactsForBatch008]
    exact False.elim (noRoute duty)

example : ¬ OriginalAssociationPenaltyDutiesFulfilledByCanon1374
    (original1374FactsForBatch008 true false false false true true true) := by
  intro h
  obtain ⟨kind, duty⟩ := h.1
  cases kind <;> simp [OriginalAssociationPenaltyByCanon1374, OriginalAssociationMembershipOffenseByCanon1374,
    OriginalAssociationPromotionOrDirectionOffenseByCanon1374, original1374FactsForBatch008] at duty

-- Revised c1374: the unchanged Latin explicitly requires promotion
-- or direction, without treating every association office as direction.
def revised1374FactsForBatch008 (plot join promote direct reviewed justPenalty interdict : Bool) :
    AntiChurchAssociationByCanon1374 where
  offender := ⟨"offender"⟩
  delict := ⟨"conduct"⟩
  association := ⟨"association"⟩
  actualAssociationPlotsAgainstChurch := fun a d => plot = true ∧ a.key = "association" ∧ d.key = "conduct"
  actuallyJoinsAssociation := fun o d a => join = true ∧ o.key = "offender" ∧ d.key = "conduct" ∧ a.key = "association"
  actuallyPromotesAssociation := fun o d a => promote = true ∧ o.key = "offender" ∧ d.key = "conduct" ∧ a.key = "association"
  actuallyDirectsAssociation := fun o d a => direct = true ∧ o.key = "offender" ∧ d.key = "conduct" ∧ a.key = "association"
  reviewedGeneralPenaltyConditions := fun o d => reviewed = true ∧ o.key = "offender" ∧ d.key = "conduct"
  actualJustPenaltyImposed := fun o d p => justPenalty = true ∧ o.key = "offender" ∧ d.key = "conduct" ∧ p.key = "penalty"
  actualInterdictImposed := fun o d p => interdict = true ∧ o.key = "offender" ∧ d.key = "conduct" ∧ p.key = "penalty"

example : RevisedAssociationPenaltyByCanon1374
    (revised1374FactsForBatch008 true true false false true false false) .memberJustPenalty := by
  simp [RevisedAssociationPenaltyByCanon1374, RevisedAssociationMembershipOffenseByCanon1374, revised1374FactsForBatch008]

example : RevisedAssociationPenaltyByCanon1374
    (revised1374FactsForBatch008 true false true false true false false) .promoterInterdict := by
  simp [RevisedAssociationPenaltyByCanon1374, RevisedAssociationPromotionOrDirectionOffenseByCanon1374, revised1374FactsForBatch008]

example : RevisedAssociationPenaltyByCanon1374
    (revised1374FactsForBatch008 true false false true true false false) .promoterInterdict := by
  simp [RevisedAssociationPenaltyByCanon1374, RevisedAssociationPromotionOrDirectionOffenseByCanon1374, revised1374FactsForBatch008]

-- Membership or a hypothetical title alone does not establish promotion
-- or direction: independently require either actual source fact.
example : ¬ RevisedAssociationPenaltyByCanon1374
    (revised1374FactsForBatch008 true true false false true false false) .promoterInterdict := by
  simp [RevisedAssociationPenaltyByCanon1374, RevisedAssociationPromotionOrDirectionOffenseByCanon1374, revised1374FactsForBatch008]

example : ¬ PenalTriggerByCanon1374
    (revised1374FactsForBatch008 false true true true true true true) :=
  canon1374_no_association_plot_no_membership_or_promotion_offense _ (by simp [revised1374FactsForBatch008])

example : ¬ PenalTriggerByCanon1374
    { revised1374FactsForBatch008 true true true true true true true with association := ⟨"other-association"⟩ } := by
  simp [PenalTriggerByCanon1374, RevisedAssociationMembershipOffenseByCanon1374,
    RevisedAssociationPromotionOrDirectionOffenseByCanon1374, revised1374FactsForBatch008]

example : ¬ PenalTriggerByCanon1374
    (revised1374FactsForBatch008 true false false false true true true) := by
  simp [PenalTriggerByCanon1374, RevisedAssociationMembershipOffenseByCanon1374,
    RevisedAssociationPromotionOrDirectionOffenseByCanon1374, revised1374FactsForBatch008]

example (kind : RevisedAssociationPenaltyKindByCanon1374) : ¬ RevisedAssociationPenaltyByCanon1374
    (revised1374FactsForBatch008 true true true true false true true) kind := by
  simp [RevisedAssociationPenaltyByCanon1374, revised1374FactsForBatch008]

example : ¬ RevisedAssociationPenaltyDutiesFulfilledByCanon1374
    (revised1374FactsForBatch008 true true false true true true false) := by
  intro h
  have duty : RevisedAssociationPenaltyByCanon1374
      (revised1374FactsForBatch008 true true false true true true false) .promoterInterdict := by
    simp [RevisedAssociationPenaltyByCanon1374, RevisedAssociationPromotionOrDirectionOffenseByCanon1374, revised1374FactsForBatch008]
  obtain ⟨penalty, imposed⟩ := h.2.2 duty
  exact Bool.noConfusion imposed.1

example : RevisedAssociationPenaltyDutiesFulfilledByCanon1374
    (revised1374FactsForBatch008 true true true true true true true) := by
  refine ⟨⟨.promoterInterdict, ?_⟩, ?_, ?_⟩
  · simp [RevisedAssociationPenaltyByCanon1374, RevisedAssociationPromotionOrDirectionOffenseByCanon1374, revised1374FactsForBatch008]
  · intro _
    exact ⟨⟨"penalty"⟩,rfl,rfl,rfl,rfl⟩
  · intro _
    exact ⟨⟨"penalty"⟩,rfl,rfl,rfl,rfl⟩

example : RevisedAssociationPenaltyDutiesFulfilledByCanon1374
    (revised1374FactsForBatch008 true true false false true true false) := by
  refine ⟨⟨.memberJustPenalty, ?_⟩, ?_, ?_⟩
  · simp [RevisedAssociationPenaltyByCanon1374, RevisedAssociationMembershipOffenseByCanon1374, revised1374FactsForBatch008]
  · intro _
    exact ⟨⟨"penalty"⟩,rfl,rfl,rfl,rfl⟩
  · intro duty
    have noRoute : ¬ RevisedAssociationPenaltyByCanon1374
        (revised1374FactsForBatch008 true true false false true true false) .promoterInterdict := by
      simp [RevisedAssociationPenaltyByCanon1374, RevisedAssociationPromotionOrDirectionOffenseByCanon1374, revised1374FactsForBatch008]
    exact False.elim (noRoute duty)

example : ¬ RevisedAssociationPenaltyDutiesFulfilledByCanon1374
    (revised1374FactsForBatch008 true false false false true true true) := by
  intro h
  obtain ⟨kind, duty⟩ := h.1
  cases kind <;> simp [RevisedAssociationPenaltyByCanon1374, RevisedAssociationMembershipOffenseByCanon1374,
    RevisedAssociationPromotionOrDirectionOffenseByCanon1374, revised1374FactsForBatch008] at duty

-- Historical c1375: permission rather than mandatory punishment.
-- Actual sacred goods, or other ecclesiastical goods, are the original
-- protected resource classes. All three intimidation targets remain.
def original1375FactsForBatch008 (ministry power sacred other lawful hindered priorPower priorMinistry intimidate reviewed imposed : Bool)
    (earlier later : Nat) (election : ElectionInterferenceCaseByCanon1372p1i2) : OriginalLibertyCaseByCanon1375 where
  offender := ⟨"offender"⟩
  delict := ⟨"interference"⟩
  ministryOrPowerActivity := ⟨"ministry-power"⟩
  useActivity := ⟨"use"⟩
  sacredOrEcclesiasticalGoods := ⟨"goods"⟩
  intimidatedPerson := ⟨"target"⟩
  priorExercise := ⟨"exercise"⟩
  exerciseAt := ⟨earlier⟩
  intimidationAt := ⟨later⟩
  electionReview := election
  actualImpedimentToMinistryFreedom := fun o d a => ministry = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ a.key = "ministry-power"
  actualImpedimentToEcclesiasticalPowerFreedom := fun o d a => power = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ a.key = "ministry-power"
  actualLawfulUseOfSacredGoods := fun u g => sacred = true ∧ lawful = true ∧ u.key = "use" ∧ g.key = "goods"
  actualLawfulUseOfOtherEcclesiasticalGoods := fun u g => other = true ∧ lawful = true ∧ u.key = "use" ∧ g.key = "goods"
  actualImpedimentToThatUse := fun o d u g => hindered = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ u.key = "use" ∧ g.key = "goods"
  actualPriorExerciseOfEcclesiasticalPower := fun p a t => priorPower = true ∧ p.key = "target" ∧ a.key = "exercise" ∧ t.tick = earlier
  actualPriorExerciseOfEcclesiasticalMinistry := fun p a t => priorMinistry = true ∧ p.key = "target" ∧ a.key = "exercise" ∧ t.tick = earlier
  actualReviewedIntimidationOfPerson := fun o d p t => intimidate = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ p.key = "target" ∧ t.tick = later
  reviewedGeneralPenaltyConditions := fun o d => reviewed = true ∧ o.key = "offender" ∧ d.key = "interference"
  actualJustPenaltyImposed := fun o d p => imposed = true ∧ o.key = "offender" ∧ d.key = "interference" ∧ p.key = "penalty"

def noElection1375ForBatch008 := revised1372ElectionReviewForBatch008 false false false false false

example : OriginalJustPenaltyPermittedByCanon1375
    (original1375FactsForBatch008 true false false false false false false false false true false 10 11 noElection1375ForBatch008) :=
  canon1375_1983_listed_interference_permits_just_penalty _
    (Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩)) ⟨rfl,rfl,rfl⟩

example : ¬ OriginalPermittedJustPenaltyActuallyImposedByCanon1375
    (original1375FactsForBatch008 true false false false false false false false false true false 10 11 noElection1375ForBatch008) := by
  intro h
  obtain ⟨penalty, imposed⟩ := h.2
  exact Bool.noConfusion imposed.1

example : OriginalPermittedJustPenaltyActuallyImposedByCanon1375
    (original1375FactsForBatch008 true false false false false false false false false true true 10 11 noElection1375ForBatch008) :=
  ⟨⟨Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩),⟨rfl,rfl,rfl⟩⟩,⟨⟨"penalty"⟩,rfl,rfl,rfl,rfl⟩⟩

example : OriginalMinistryPowerOrGoodsImpedimentByCanon1375
    (original1375FactsForBatch008 false true false false false false false false false true false 10 11 noElection1375ForBatch008) :=
  Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)

example : OriginalMinistryPowerOrGoodsImpedimentByCanon1375
    (original1375FactsForBatch008 false false true false true true false false false true false 10 11 noElection1375ForBatch008) :=
  Or.inr (Or.inr ⟨Or.inl ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩)

example : OriginalMinistryPowerOrGoodsImpedimentByCanon1375
    (original1375FactsForBatch008 false false false true true true false false false true false 10 11 noElection1375ForBatch008) :=
  Or.inr (Or.inr ⟨Or.inr ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩)

example : ¬ OriginalMinistryPowerOrGoodsImpedimentByCanon1375
    (original1375FactsForBatch008 false false true true false true false false false true false 10 11 noElection1375ForBatch008) := by
  simp [OriginalMinistryPowerOrGoodsImpedimentByCanon1375, original1375FactsForBatch008]

example : ¬ OriginalMinistryPowerOrGoodsImpedimentByCanon1375
    { original1375FactsForBatch008 false false true true true true false false false true false 10 11 noElection1375ForBatch008 with
      sacredOrEcclesiasticalGoods := ⟨"unrelated-goods"⟩ } := by
  simp [OriginalMinistryPowerOrGoodsImpedimentByCanon1375, original1375FactsForBatch008]

example : OriginalElectionFreedomImpedimentByCanon1375
    (original1375FactsForBatch008 false false false false false false false false false true false 10 11
      (revised1372ElectionReviewForBatch008 true true false false false)) :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

example : OriginalElectionParticipantIntimidationByCanon1375
    (original1375FactsForBatch008 false false false false false false false false false true false 10 11
      (revised1372ElectionReviewForBatch008 true false true false true)) :=
  ⟨⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : OriginalElectionParticipantIntimidationByCanon1375
    (original1375FactsForBatch008 false false false false false false false false false true false 10 11
      (revised1372ElectionReviewForBatch008 true false false true true)) :=
  ⟨⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ OriginalElectionParticipantIntimidationByCanon1375
    (original1375FactsForBatch008 false false false false false false false false false true false 10 11
      { revised1372ElectionReviewForBatch008 true false true true true with intimidatedPerson := ⟨"other-person"⟩ }) := by
  simp [OriginalElectionParticipantIntimidationByCanon1375, original1375FactsForBatch008, revised1372ElectionReviewForBatch008]

example : OriginalPriorMinistryOrPowerIntimidationByCanon1375
    (original1375FactsForBatch008 false false false false false false true false true true false 10 11 noElection1375ForBatch008) :=
  ⟨Or.inl ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,by decide⟩

example : OriginalPriorMinistryOrPowerIntimidationByCanon1375
    (original1375FactsForBatch008 false false false false false false false true true true false 10 11 noElection1375ForBatch008) :=
  ⟨Or.inr ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,by decide⟩

example : ¬ OriginalPriorMinistryOrPowerIntimidationByCanon1375
    (original1375FactsForBatch008 false false false false false false false false true true false 10 11 noElection1375ForBatch008) := by
  simp [OriginalPriorMinistryOrPowerIntimidationByCanon1375, original1375FactsForBatch008]

example : ¬ OriginalPriorMinistryOrPowerIntimidationByCanon1375
    (original1375FactsForBatch008 false false false false false false true false true true false 10 10 noElection1375ForBatch008) :=
  canon1375_1983_prior_exercise_must_precede_intimidation _ (by decide)

example : ¬ OriginalPriorMinistryOrPowerIntimidationByCanon1375
    (original1375FactsForBatch008 false false false false false false true false true true false 10 9 noElection1375ForBatch008) :=
  canon1375_1983_prior_exercise_must_precede_intimidation _ (by decide)

example : ¬ OriginalJustPenaltyPermittedByCanon1375
    (original1375FactsForBatch008 true true true true true true true true true false false 10 11 noElection1375ForBatch008) :=
  fun h => Bool.noConfusion h.2.1

def revised1375RetentionReviewForBatch008 (held deprived ceased retained illegitimate : Bool)
    (lossAt retainedAt : Nat) : ReviewOfOfficeRetentionByCanon1375p2 where
  lossEvent := ⟨"loss"⟩
  lossEffectiveAt := ⟨lossAt⟩
  retentionAt := ⟨retainedAt⟩
  actualPriorHoldingOfSameOffice := fun p o e => held = true ∧ p.key = "offender" ∧ o.key = "office" ∧ e.key = "loss"
  effectiveDeprivationOfOffice := fun p o e t => deprived = true ∧ p.key = "offender" ∧ o.key = "office" ∧ e.key = "loss" ∧ t.tick = lossAt
  effectiveCessationOfOffice := fun p o e t => ceased = true ∧ p.key = "offender" ∧ o.key = "office" ∧ e.key = "loss" ∧ t.tick = lossAt
  actualRetentionOfOffice := fun p d o t => retained = true ∧ p.key = "offender" ∧ d.key = "occupation" ∧ o.key = "office" ∧ t.tick = retainedAt
  reviewedIllegitimateRetention := fun p d o t => illegitimate = true ∧ p.key = "offender" ∧ d.key = "occupation" ∧ o.key = "office" ∧ t.tick = retainedAt

-- Revised c1375 §1: actual unjust occupation of the same ecclesiastical
-- office is distinct from an appointment defect without occupation.
def revised1375p1FactsForBatch008 (ecclesial occupied illegitimate reviewed imposed : Bool) :
    EcclesiasticalOfficeUsurpationByCanon1375 where
  offender := ⟨"offender"⟩
  delict := ⟨"occupation"⟩
  office := ⟨"office"⟩
  actualEcclesiasticalOffice := fun o => ecclesial = true ∧ o.key = "office"
  actualOccupationOfOffice := fun p d o => occupied = true ∧ p.key = "offender" ∧ d.key = "occupation" ∧ o.key = "office"
  reviewedIllegitimateOccupation := fun p d o => illegitimate = true ∧ p.key = "offender" ∧ d.key = "occupation" ∧ o.key = "office"
  reviewedGeneralPenaltyConditions := fun p d o => reviewed = true ∧ p.key = "offender" ∧ d.key = "occupation" ∧ o.key = "office"
  actualJustPenaltyImposed := fun p d o penalty => imposed = true ∧ p.key = "offender" ∧ d.key = "occupation" ∧ o.key = "office" ∧ penalty.key = "penalty"
  retentionReview := revised1375RetentionReviewForBatch008 false false false false false 0 0

example : RevisedJustPenaltyDutyByCanon1375p1 (revised1375p1FactsForBatch008 true true true true false) :=
  canon1375p1_2021_actual_usurpation_requires_just_penalty _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl,rfl,rfl⟩

example : ¬ PenalTriggerByCanon1375p1 (revised1375p1FactsForBatch008 false true true true false) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ PenalTriggerByCanon1375p1 (revised1375p1FactsForBatch008 true false true true false) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ PenalTriggerByCanon1375p1 (revised1375p1FactsForBatch008 true true false true false) :=
  fun h => Bool.noConfusion h.2.2.1

example : ¬ PenalTriggerByCanon1375p1
    { revised1375p1FactsForBatch008 true true true true false with office := ⟨"different-office"⟩ } := by
  simp [PenalTriggerByCanon1375p1, revised1375p1FactsForBatch008]

example : ¬ RevisedJustPenaltyDutyByCanon1375p1 (revised1375p1FactsForBatch008 true true true false true) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ RevisedJustPenaltyDutyFulfilledByCanon1375p1 (revised1375p1FactsForBatch008 true true true true false) := by
  intro h
  obtain ⟨penalty, actual⟩ := h.2
  exact Bool.noConfusion actual.1

example : RevisedJustPenaltyDutyFulfilledByCanon1375p1 (revised1375p1FactsForBatch008 true true true true true) :=
  ⟨⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl⟩⟩,⟨⟨"penalty"⟩,rfl,rfl,rfl,rfl,rfl⟩⟩

-- Revised c1375 §2 equivalence does not require separate initial
-- usurpation. Actual effective deprivation or cessation must precede
-- illegitimate actual retention of the same office.
def revised1375p2FactsForBatch008 (review : ReviewOfOfficeRetentionByCanon1375p2) (reviewed imposed : Bool) :
    EcclesiasticalOfficeUsurpationByCanon1375 :=
  { revised1375p1FactsForBatch008 true false false reviewed imposed with retentionReview := review }

example : RevisedJustPenaltyDutyByCanon1375p2
    (revised1375p2FactsForBatch008 (revised1375RetentionReviewForBatch008 true true false true true 10 11) true false) :=
  canon1375p2_2021_equivalent_usurpation_requires_same_kind_of_penalty _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
    ⟨rfl,rfl,rfl,rfl⟩

example : RevisedJustPenaltyDutyByCanon1375p2
    (revised1375p2FactsForBatch008 (revised1375RetentionReviewForBatch008 true false true true true 10 11) true false) :=
  canon1375p2_2021_equivalent_usurpation_requires_same_kind_of_penalty _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
    ⟨rfl,rfl,rfl,rfl⟩

example : ¬ PenalTriggerByCanon1375p1
    (revised1375p2FactsForBatch008 (revised1375RetentionReviewForBatch008 true true false true true 10 11) true false) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ EquivalentUsurpationByCanon1375p2
    (revised1375p2FactsForBatch008 (revised1375RetentionReviewForBatch008 true false false true true 10 11) true false) :=
  fun h => h.2.2.1.elim (fun deprivation => Bool.noConfusion deprivation.1) (fun cessation => Bool.noConfusion cessation.1)

example : ¬ EquivalentUsurpationByCanon1375p2
    (revised1375p2FactsForBatch008 (revised1375RetentionReviewForBatch008 false true true true true 10 11) true false) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ EquivalentUsurpationByCanon1375p2
    (revised1375p2FactsForBatch008 (revised1375RetentionReviewForBatch008 true true true false true 10 11) true false) :=
  canon1375p2_no_illegal_retention_after_deprivation_no_equivalent_usurpation _ (fun h => Bool.noConfusion h.1)

example : ¬ EquivalentUsurpationByCanon1375p2
    (revised1375p2FactsForBatch008 (revised1375RetentionReviewForBatch008 true true true true false 10 11) true false) :=
  fun h => Bool.noConfusion h.2.2.2.2.2.1

example : ¬ EquivalentUsurpationByCanon1375p2
    (revised1375p2FactsForBatch008 (revised1375RetentionReviewForBatch008 true true true true true 10 10) true false) :=
  canon1375p2_no_effective_loss_before_retention_no_equivalence _ (by decide)

example : ¬ EquivalentUsurpationByCanon1375p2
    (revised1375p2FactsForBatch008 (revised1375RetentionReviewForBatch008 true true true true true 10 9) true false) :=
  canon1375p2_no_effective_loss_before_retention_no_equivalence _ (by decide)

example : ¬ EquivalentUsurpationByCanon1375p2
    (revised1375p2FactsForBatch008 { revised1375RetentionReviewForBatch008 true true true true true 10 11 with lossEvent := ⟨"other-loss"⟩ } true false) := by
  simp [EquivalentUsurpationByCanon1375p2, revised1375p2FactsForBatch008, revised1375p1FactsForBatch008, revised1375RetentionReviewForBatch008]

example : ¬ RevisedJustPenaltyDutyByCanon1375p2
    (revised1375p2FactsForBatch008 (revised1375RetentionReviewForBatch008 true true false true true 10 11) false true) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ RevisedJustPenaltyDutyFulfilledByCanon1375p2
    (revised1375p2FactsForBatch008 (revised1375RetentionReviewForBatch008 true true false true true 10 11) true false) := by
  intro h
  obtain ⟨penalty, actual⟩ := h.2
  exact Bool.noConfusion actual.1

example : RevisedJustPenaltyDutyFulfilledByCanon1375p2
    (revised1375p2FactsForBatch008 (revised1375RetentionReviewForBatch008 true false true true true 10 11) true true) :=
  ⟨⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,
    ⟨rfl,rfl,rfl,rfl⟩⟩,⟨⟨"penalty"⟩,rfl,rfl,rfl,rfl,rfl⟩⟩

-- Original c1376 independently models both sacred-object classes and
-- actual same-object profanation under original-source penal conditions.
def original1376FactsForBatch008 (kind : SacredObjectKindByCanon1369)
    (sacred profaned reviewed imposed : Bool) : OriginalSacredThingProfanationByCanon1376 where
  offender := ⟨"offender"⟩
  delict := ⟨"profanation"⟩
  object := ⟨"object"⟩
  kind := kind
  actualSacredObjectOfKind := fun o k => sacred = true ∧ o.key = "object" ∧ k = kind
  actualProfanationOfObject := fun p d o => profaned = true ∧ p.key = "offender" ∧ d.key = "profanation" ∧ o.key = "object"
  reviewedOriginalPenaltyConditions := fun p d => reviewed = true ∧ p.key = "offender" ∧ d.key = "profanation"
  actualJustPenaltyImposedForOffense := fun p d penalty => imposed = true ∧ p.key = "offender" ∧ d.key = "profanation" ∧ penalty.key = "penalty"

example : OriginalJustPenaltyDutyByCanon1376 (original1376FactsForBatch008 .movable true true true false) :=
  canon1376_1983_profanation_of_sacred_thing_requires_just_penalty _
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

example : OriginalJustPenaltyDutyByCanon1376 (original1376FactsForBatch008 .immovable true true true false) :=
  canon1376_1983_profanation_of_sacred_thing_requires_just_penalty _
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

example : ¬ OriginalJustPenaltyDutyByCanon1376 (original1376FactsForBatch008 .movable false true true false) :=
  fun h => Bool.noConfusion h.1.1.1

example : ¬ OriginalJustPenaltyDutyByCanon1376 (original1376FactsForBatch008 .immovable true false true false) :=
  canon1376_1983_no_same_object_profanation_no_duty _ (fun h => Bool.noConfusion h.1)

example : ¬ OriginalJustPenaltyDutyByCanon1376
    { original1376FactsForBatch008 .movable true true true false with object := ⟨"other-object"⟩ } := by
  simp [OriginalJustPenaltyDutyByCanon1376, OriginalSacredObjectProfanationOffenseByCanon1376, original1376FactsForBatch008]

example : ¬ OriginalJustPenaltyDutyByCanon1376
    { original1376FactsForBatch008 .movable true true true false with kind := .immovable } := by
  simp [OriginalJustPenaltyDutyByCanon1376, OriginalSacredObjectProfanationOffenseByCanon1376, original1376FactsForBatch008]

example : ¬ OriginalJustPenaltyDutyByCanon1376 (original1376FactsForBatch008 .movable true true false true) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ OriginalJustPenaltyDutyFulfilledByCanon1376 (original1376FactsForBatch008 .immovable true true true false) := by
  intro h
  obtain ⟨penalty, imposed⟩ := h.2
  exact Bool.noConfusion imposed.1

example : OriginalJustPenaltyDutyFulfilledByCanon1376 (original1376FactsForBatch008 .movable true true true true) :=
  ⟨⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl⟩⟩,⟨⟨"penalty"⟩,rfl,rfl,rfl,rfl⟩⟩

-- Revised c1376 §1 heading: the two listed conduct routes require
-- reviewed deliberate offense and general conditions, then the exact
-- c1336 §§2–4 sanction range. Reparations remain an independent duty.
def revised1376FactsForBatch008 (appropriation administration deliberate reviewed harm liable repaired : Bool) :
    EcclesiasticalGoodsOffenseByCanon1376 where
  offender := ⟨"offender"⟩
  delict := ⟨"goods-offense"⟩
  reviewedDeliberateGoodsOffense := fun p d => deliberate = true ∧ p.key = "offender" ∧ d.key = "goods-offense"
  reviewedGeneralPenaltyConditions := fun p d => reviewed = true ∧ p.key = "offender" ∧ d.key = "goods-offense"
  actualHarmCausedByDelict := fun p d h => harm = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ h.key = "harm"
  reviewedRepairLiabilityForHarm := fun p d h => liable = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ h.key = "harm"
  actualReviewedSatisfactionOfRepairObligation := fun p d h => repaired = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ h.key = "harm"
  goods := ⟨"goods"⟩
  proceeds := ⟨"proceeds"⟩
  entitledRecipient := .juridic ⟨"recipient"⟩
  actualEcclesiasticalGoods := fun g => g.key = "goods"
  actualUnlawfulSubtractionOfGoods := fun p d g => appropriation = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ g.key = "goods"
  actualProceedsOfGoods := fun g f => g.key = "goods" ∧ f.key = "proceeds"
  actualEntitlementToReceiveProceeds := fun r f => r = .juridic ⟨"recipient"⟩ ∧ f.key = "proceeds"
  actualPreventionOfProceedsReceipt := fun _ _ _ _ _ => False
  administrationAct := ⟨"administration"⟩
  actualAlienationOfGoods := fun p d a g => administration = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ a.key = "administration" ∧ g.key = "goods"
  actualAdministrationActOnGoods := fun _ _ _ _ => False
  actualPrescribedRequirementForAct := fun a g r k => administration = true ∧ a.key = "administration" ∧ g.key = "goods" ∧ r.key = "permission" ∧ k = .licence
  actualFailureToMeetRequirement := fun p d a g r k => administration = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ a.key = "administration" ∧ g.key = "goods" ∧ r.key = "permission" ∧ k = .licence
  reviewedGravePersonalCulpaForRequirementOmission := fun _ _ _ _ _ _ => False
  actualAdministrativeResponsibilityForGoods := fun _ _ _ => False
  actualNegligentAdministrationConduct := fun _ _ _ => False
  reviewedOtherwiseGraveAdministrationNegligence := fun _ _ _ => False

def revised1376PenaltyForBatch008 (facts : EcclesiasticalGoodsOffenseByCanon1376)
    (kind : ExpiatoryPenaltyKindByCanon1336) (applicable imposed : Bool) : EcclesiasticalGoodsPenaltyResponseByCanon1376 where
  facts := facts
  proposedPenalty := ⟨"penalty"⟩
  descriptor := ⟨kind,.fixedTerm⟩
  reviewedApplicablePenalty := fun p d e k => applicable = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ e.key = "penalty" ∧ k.kind = kind
  actualSelectedPenaltyImposed := fun p d e k => imposed = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ e.key = "penalty" ∧ k.kind = kind

example : Canon1376p1ListedPenaltyDuty (revised1376FactsForBatch008 true false true true false false false) :=
  canon1376p1_established_deliberate_goods_offense_requires_c1336_penalty _
    (Or.inl (Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl⟩⟩)) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

-- Actual pecuniary harm is not necessary for an unauthorized act offense.
example : Canon1376p1ListedPenaltyDuty (revised1376FactsForBatch008 false true true true false false false) :=
  canon1376p1_established_deliberate_goods_offense_requires_c1336_penalty _
    (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨⟨"permission"⟩,.licence,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

example : ¬ Canon1376p1ListedPenaltyDuty (revised1376FactsForBatch008 true true false true true true false) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ Canon1376p1ListedPenaltyDuty (revised1376FactsForBatch008 true true true false true true false) :=
  fun h => Bool.noConfusion h.2.2.1

example : ¬ Canon1376p1ListedPenaltyDuty (revised1376FactsForBatch008 false false true true true true false) := by
  simp [Canon1376p1ListedPenaltyDuty, GoodsAppropriationOffenseByCanon1376p1i1,
    GoodsSubtractionOffenseByCanon1376p1i1, GoodsProceedsReceiptObstructionByCanon1376p1i1,
    UnauthorizedGoodsAdministrationByCanon1376p1i2, UnmetGoodsAdministrationRequirementByCanon1376p1i2, revised1376FactsForBatch008]

example : Canon1376p1ListedPenaltyRoute
    (revised1376PenaltyForBatch008 (revised1376FactsForBatch008 true false true true true true false) .ecclesiasticalFine true false) :=
  ⟨⟨Or.inl (Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl⟩⟩),⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : Canon1376p1ListedPenaltyRoute
    (revised1376PenaltyForBatch008 (revised1376FactsForBatch008 true false true true true true false) .prohibitGovernanceAct true false) :=
  ⟨⟨Or.inl (Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl⟩⟩),⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : Canon1376p1ListedPenaltyDutyFulfilled
    (revised1376PenaltyForBatch008 (revised1376FactsForBatch008 true false true true true true false) .depriveOfficeOrFunction true true) :=
  ⟨⟨⟨Or.inl (Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl⟩⟩),⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ Canon1376p1ListedPenaltyRoute
    (revised1376PenaltyForBatch008 (revised1376FactsForBatch008 true false true true true true false) .dismissFromClericalState true true) :=
  fun h => h.2.1 rfl

example : ¬ Canon1376p1ListedPenaltyRoute
    (revised1376PenaltyForBatch008 (revised1376FactsForBatch008 true false true true true true false) .ecclesiasticalFine false true) :=
  fun h => Bool.noConfusion h.2.2.1

example : ¬ Canon1376p1ListedPenaltyDutyFulfilled
    (revised1376PenaltyForBatch008 (revised1376FactsForBatch008 true false true true true true false) .ecclesiasticalFine true false) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ RepairObligationByCanon1376 (revised1376FactsForBatch008 false true true true false true false) ⟨"harm"⟩ :=
  fun h => Bool.noConfusion h.1.1

example : ¬ RepairObligationByCanon1376 (revised1376FactsForBatch008 true false true true true true false) ⟨"other-harm"⟩ := by
  simp [RepairObligationByCanon1376, revised1376FactsForBatch008]

example : OutstandingRepairObligationByCanon1376 (revised1376FactsForBatch008 true false true true true true false) ⟨"harm"⟩ :=
  canon1376p1_penalty_does_not_discharge_unrepaired_harm
    (revised1376PenaltyForBatch008 (revised1376FactsForBatch008 true false true true true true false) .ecclesiasticalFine true true) _
    ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ (fun h => Bool.noConfusion h.1)
    ⟨⟨⟨Or.inl (Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl⟩⟩),⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ OutstandingRepairObligationByCanon1376 (revised1376FactsForBatch008 true false true true true true true) ⟨"harm"⟩ :=
  fun h => h.2 ⟨rfl,rfl,rfl,rfl⟩

-- Revised c1376 §1 item1: protected goods and their same proceeds,
-- actual subtraction or prevention of a legally entitled receipt.
def revised1376ObstructionForBatch008 (ecclesial matchingProceeds entitled prevented deliberate reviewed : Bool) :
    EcclesiasticalGoodsOffenseByCanon1376 :=
  { revised1376FactsForBatch008 false false deliberate reviewed false false false with
    actualEcclesiasticalGoods := fun g => ecclesial = true ∧ g.key = "goods"
    actualProceedsOfGoods := fun g f => matchingProceeds = true ∧ g.key = "goods" ∧ f.key = "proceeds"
    actualEntitlementToReceiveProceeds := fun r f => entitled = true ∧ r = .juridic ⟨"recipient"⟩ ∧ f.key = "proceeds"
    actualPreventionOfProceedsReceipt := fun p d g f r => prevented = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ g.key = "goods" ∧ f.key = "proceeds" ∧ r = .juridic ⟨"recipient"⟩ }

example : GoodsSubtractionOffenseByCanon1376p1i1
    (revised1376FactsForBatch008 true false true true false false false) := ⟨rfl,⟨rfl,rfl,rfl,rfl⟩⟩

example : ¬ GoodsSubtractionOffenseByCanon1376p1i1
    { revised1376FactsForBatch008 true false true true false false false with goods := ⟨"other-goods"⟩ } := by
  simp [GoodsSubtractionOffenseByCanon1376p1i1, revised1376FactsForBatch008]

example : Canon1376p1ListedPenaltyDuty (revised1376ObstructionForBatch008 true true true true true true) :=
  canon1376p1i1_2021_actual_subtraction_or_obstruction_requires_listed_penalty _
    (Or.inr ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩)
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

example : ¬ GoodsProceedsReceiptObstructionByCanon1376p1i1
    (revised1376ObstructionForBatch008 false true true true true true) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ GoodsProceedsReceiptObstructionByCanon1376p1i1
    (revised1376ObstructionForBatch008 true false true true true true) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ GoodsProceedsReceiptObstructionByCanon1376p1i1
    (revised1376ObstructionForBatch008 true true false true true true) :=
  fun h => Bool.noConfusion h.2.2.1.1

example : ¬ GoodsProceedsReceiptObstructionByCanon1376p1i1
    (revised1376ObstructionForBatch008 true true true false true true) :=
  fun h => Bool.noConfusion h.2.2.2.1

example : ¬ GoodsProceedsReceiptObstructionByCanon1376p1i1
    { revised1376ObstructionForBatch008 true true true true true true with proceeds := ⟨"other-proceeds"⟩ } := by
  simp [GoodsProceedsReceiptObstructionByCanon1376p1i1, revised1376ObstructionForBatch008, revised1376FactsForBatch008]

example : ¬ GoodsProceedsReceiptObstructionByCanon1376p1i1
    { revised1376ObstructionForBatch008 true true true true true true with entitledRecipient := .juridic ⟨"other-recipient"⟩ } := by
  simp [GoodsProceedsReceiptObstructionByCanon1376p1i1, revised1376ObstructionForBatch008, revised1376FactsForBatch008]

example : ¬ Canon1376p1ListedPenaltyDuty (revised1376ObstructionForBatch008 true true true true false true) :=
  fun h => Bool.noConfusion h.2.1.1

-- Revised c1376 §1 item2: actual alienation or administrative act on
-- identified ecclesiastical goods plus an existential actual omission.
def revised1376AdministrationForBatch008 (kind : GoodsAdministrationRequirementKindByCanon1376p1i2)
    (ecclesial alienate admin prescribed omitted deliberate reviewed : Bool) : EcclesiasticalGoodsOffenseByCanon1376 :=
  { revised1376FactsForBatch008 false false deliberate reviewed false false false with
    actualEcclesiasticalGoods := fun g => ecclesial = true ∧ g.key = "goods"
    actualAlienationOfGoods := fun p d a g => alienate = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ a.key = "administration" ∧ g.key = "goods"
    actualAdministrationActOnGoods := fun p d a g => admin = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ a.key = "administration" ∧ g.key = "goods"
    actualPrescribedRequirementForAct := fun a g r k => prescribed = true ∧ a.key = "administration" ∧ g.key = "goods" ∧ r.key = "requirement" ∧ k = kind
    actualFailureToMeetRequirement := fun p d a g r k => omitted = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ a.key = "administration" ∧ g.key = "goods" ∧ r.key = "requirement" ∧ k = kind }

-- All three expressly named requisites and other law-imposed validity
-- or liceity requisites independently support the actual act route.
example (kind : GoodsAdministrationRequirementKindByCanon1376p1i2) :
    UnauthorizedGoodsAdministrationByCanon1376p1i2 (revised1376AdministrationForBatch008 kind true true false true true true true) :=
  ⟨⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨⟨"requirement"⟩,kind,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩

example : Canon1376p1ListedPenaltyDuty
    (revised1376AdministrationForBatch008 .otherForLiceity true false true true true true true) :=
  canon1376p1i2_2021_actual_unauthorized_alienation_or_administration_requires_listed_penalty _
    ⟨⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨⟨"requirement"⟩,.otherForLiceity,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

example : ¬ UnauthorizedGoodsAdministrationByCanon1376p1i2
    (revised1376AdministrationForBatch008 .licence false true true true true true true) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ UnauthorizedGoodsAdministrationByCanon1376p1i2
    (revised1376AdministrationForBatch008 .consultation true false false true true true true) :=
  fun h => h.2.1.elim (fun alienation => Bool.noConfusion alienation.1) (fun admin => Bool.noConfusion admin.1)

example : ¬ UnauthorizedGoodsAdministrationByCanon1376p1i2
    (revised1376AdministrationForBatch008 .consent true true true false true true true) := by
  intro offense
  obtain ⟨r,k,required,failed⟩ := offense.2.2
  exact Bool.noConfusion required.1

example : ¬ UnauthorizedGoodsAdministrationByCanon1376p1i2
    (revised1376AdministrationForBatch008 .otherForValidity true true true true false true true) := by
  intro offense
  obtain ⟨r,k,required,failed⟩ := offense.2.2
  exact Bool.noConfusion failed.1

example : ¬ UnauthorizedGoodsAdministrationByCanon1376p1i2
    { revised1376AdministrationForBatch008 .licence true true true true true true true with administrationAct := ⟨"different-act"⟩ } := by
  simp [UnauthorizedGoodsAdministrationByCanon1376p1i2, revised1376AdministrationForBatch008, revised1376FactsForBatch008]

-- Requirement omission for a different requirement identifier cannot
-- combine with the prescription of this one.
example : ¬ UnauthorizedGoodsAdministrationByCanon1376p1i2
    { revised1376AdministrationForBatch008 .consent true true true true true true true with
      actualFailureToMeetRequirement := fun _ _ _ _ r k => r.key = "other-requirement" ∧ k = .consent } := by
  intro offense
  obtain ⟨r,k,required,failed⟩ := offense.2.2
  have wrong : r.key = "requirement" := required.2.2.2.1
  exact (by decide : ("requirement" : String) ≠ "other-requirement") (wrong.symm.trans failed.1)

-- The existence of a prescribed but satisfied first requirement does
-- not hide a different prescribed and actually unfulfilled requirement.
example : UnauthorizedGoodsAdministrationByCanon1376p1i2
    { revised1376AdministrationForBatch008 .consent true true false true true true true with
      actualPrescribedRequirementForAct := fun a g r k => a.key = "administration" ∧ g.key = "goods" ∧
        ((r.key = "satisfied" ∧ k = .consultation) ∨ (r.key = "omitted" ∧ k = .consent))
      actualFailureToMeetRequirement := fun p d a g r k => p.key = "offender" ∧ d.key = "goods-offense" ∧
        a.key = "administration" ∧ g.key = "goods" ∧ r.key = "omitted" ∧ k = .consent } :=
  ⟨⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨⟨"omitted"⟩,.consent,⟨rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩

example : ¬ Canon1376p1ListedPenaltyDuty
    (revised1376AdministrationForBatch008 .consultation true false true true true false true) :=
  fun h => Bool.noConfusion h.2.1.1

-- Revised c1376 §2 heading: generic statutory just penalty and Office
-- deprivation expressly available, with a distinct Guide expiatory-only
-- scope hypothesis. Exact c1349 candidate and c1347 warning reviewed.
def revised1376p2FactsForBatch008 (fault negligence general harm liable repaired : Bool) : EcclesiasticalGoodsOffenseByCanon1376 :=
  { revised1376FactsForBatch008 false fault false general harm liable repaired with
    reviewedGravePersonalCulpaForRequirementOmission := fun p d a g r k => fault = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ a.key = "administration" ∧ g.key = "goods" ∧ r.key = "permission" ∧ k = .licence
    actualAdministrativeResponsibilityForGoods := fun p d g => negligence = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ g.key = "goods"
    actualNegligentAdministrationConduct := fun p d g => negligence = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ g.key = "goods"
    reviewedOtherwiseGraveAdministrationNegligence := fun p d g => negligence = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ g.key = "goods" }

theorem revised1376NegligenceForBatch008 (general harm liable repaired : Bool) :
    GraveNegligenceGoodsOffenseByCanon1376p2i2 (revised1376p2FactsForBatch008 false true general harm liable repaired) :=
  ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,
    (fun fault => fault.1.2.1.elim (fun alienation => Bool.noConfusion alienation.1) id),
    fun deliberate => Bool.noConfusion deliberate.1⟩

def revised1376p2SelectionForBatch008 (kind : GoodsJustPenaltyKindByCanon1376p2)
    (perpetual graver gravity proportionateScandal proportionateHarm : Bool) : IndeterminatePenaltySelectionByCanon1349 where
  candidate := {
    offender := ⟨"offender"⟩, delict := ⟨"goods-offense"⟩, selectedPenalty := ⟨"penalty"⟩
    qualifiedCompetentJudge := True, determination := .indeterminateNoOtherLawProvidingOtherwise
    selectedKind := GoodsJustPenaltyClassByCanon1376p2 kind, selectedGraverPenalty := graver = true
    selectedPerpetualPenalty := perpetual = true
    gravityReviewedOffender := ⟨"offender"⟩, gravityReviewedDelict := ⟨"goods-offense"⟩, gravityReviewedPenalty := ⟨"penalty"⟩
    gravityWhollyRequiresSelectedPenalty := gravity = true }
  proportionalityReviewedOffender := ⟨"offender"⟩
  proportionalityReviewedDelict := ⟨"goods-offense"⟩
  proportionalityReviewedPenalty := ⟨"penalty"⟩
  proportionateToScandalCaused := proportionateScandal = true
  proportionateToGravityOfHarmCaused := proportionateHarm = true

def revised1376p2CensureReviewForBatch008 (warned departed : Bool) : GoodsCensureReviewByCanon1376p2 where
  penalty := ⟨"penalty"⟩
  warning := {
    offender := ⟨"offender"⟩, delict := ⟨"goods-offense"⟩
    warnedOffender := ⟨"offender"⟩, warnedDelict := ⟨"goods-offense"⟩
    warningCount := 1, warnedToWithdrawFromContumacy := warned = true
    qualifyingWarningAt := 10, allowedRepentanceUntil := 11, impositionAt := 12
    allottedTimeAdequateForRepentance := True }
  contumacy := {
    offender := ⟨"offender"⟩, delict := ⟨"goods-offense"⟩
    trulyRepentedOf := fun _ _ => departed = true
    adequatelyRepairedHarmOf := fun _ _ => departed = true
    adequatelyRepairedScandalOf := fun _ _ => departed = true
    seriouslyPromisedAdequateRepairOfHarmAndScandal := fun _ _ => False }
  reviewedContinuedContumacy := departed = false

def revised1376p2PenaltyForBatch008 (facts : EcclesiasticalGoodsOffenseByCanon1376)
    (kind : GoodsJustPenaltyKindByCanon1376p2) (scope : Option GoodsPenaltyScopeReadingByCanon1376p2)
    (selection : IndeterminatePenaltySelectionByCanon1349) (censure : Option GoodsCensureReviewByCanon1376p2)
    (applicable imposed : Bool) : GoodsJustPenaltyResponseByCanon1376p2 where
  facts := facts
  proposedPenalty := ⟨"penalty"⟩
  kind := kind
  reviewedScope := scope
  selectionReview := selection
  censureReview := censure
  reviewedOtherLawSelection := fun _ _ _ _ => False
  reviewedApplicableJustPenalty := fun p d e _ => applicable = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ e.key = "penalty"
  actualSelectedPenaltyImposed := fun p d e _ => imposed = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ e.key = "penalty"

def reviewedGoods1376p2ForBatch008 := revised1376p2FactsForBatch008 false true true true true false

def expiatoryGoods1376p2ForBatch008 : GoodsJustPenaltyResponseByCanon1376p2 :=
  revised1376p2PenaltyForBatch008 reviewedGoods1376p2ForBatch008 (.officeDeprivation ⟨"office"⟩) (some .guideExpiatoryOnly)
    (revised1376p2SelectionForBatch008 (.officeDeprivation ⟨"office"⟩) false false false true true) none true true

def censureGoods1376p2ForBatch008 (scope : Option GoodsPenaltyScopeReadingByCanon1376p2) : GoodsJustPenaltyResponseByCanon1376p2 :=
  revised1376p2PenaltyForBatch008 reviewedGoods1376p2ForBatch008 (.censure .interdict) scope
    (revised1376p2SelectionForBatch008 (.censure .interdict) false true true true true)
    (some (revised1376p2CensureReviewForBatch008 true false)) true false

example : Canon1376p2JustPenaltyDuty (revised1376p2FactsForBatch008 true false true false false false) := by
  apply canon1376p2_established_grave_fault_or_negligence_requires_just_penalty
  · exact Or.inl ⟨⟨rfl,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨⟨"permission"⟩,.licence,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩,
      ⟨⟨"permission"⟩,.licence,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
      fun deliberate => Bool.noConfusion deliberate.1⟩
  · exact ⟨rfl,rfl,rfl⟩

example : Canon1376p2JustPenaltyDuty (revised1376p2FactsForBatch008 false true true false false false) :=
  canon1376p2_established_grave_fault_or_negligence_requires_just_penalty _ (Or.inr (revised1376NegligenceForBatch008 true false false false)) ⟨rfl,rfl,rfl⟩

example : ¬ Canon1376p2JustPenaltyDuty (revised1376p2FactsForBatch008 false true false true true false) :=
  fun h => Bool.noConfusion h.2.1

example : Canon1376p2JustPenaltyDutyFulfilled expiatoryGoods1376p2ForBatch008 := by
  refine ⟨⟨⟨Or.inr (revised1376NegligenceForBatch008 true true true false),⟨rfl,rfl,rfl⟩⟩,?_ ,True.intro,⟨rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl⟩⟩
  simp [GoodsJustPenaltySelectionReviewByCanon1376p2, GoodsPenaltyDurationAgreementByCanon1376p2,
    expiatoryGoods1376p2ForBatch008, revised1376p2PenaltyForBatch008, revised1376p2SelectionForBatch008,
    reviewedGoods1376p2ForBatch008, revised1376p2FactsForBatch008, revised1376FactsForBatch008,
    RevisedIndeterminateSelectionScreenByCanon1349, RevisedProportionalityReviewByCanon1349,
    GoodsJustPenaltyClassByCanon1376p2]

example : GoodsPenaltyScopeConditionByCanon1376p2 { expiatoryGoods1376p2ForBatch008 with reviewedScope := none } := True.intro

-- Exact same censure candidate: broader qualified statutory reading
-- allows this local screen; Guide reading and unreviewed scope exclude it.
example : Canon1376p2JustPenaltyRoute (censureGoods1376p2ForBatch008 (some .statutoryJustPenalty)) := by
  refine ⟨⟨Or.inr (revised1376NegligenceForBatch008 true true true false),⟨rfl,rfl,rfl⟩⟩,?_,?_,⟨rfl,rfl,rfl,rfl⟩⟩
  · simp [GoodsJustPenaltySelectionReviewByCanon1376p2, GoodsPenaltyDurationAgreementByCanon1376p2,
      censureGoods1376p2ForBatch008, revised1376p2PenaltyForBatch008, revised1376p2SelectionForBatch008,
      reviewedGoods1376p2ForBatch008, revised1376p2FactsForBatch008, revised1376FactsForBatch008,
      RevisedIndeterminateSelectionScreenByCanon1349, RevisedProportionalityReviewByCanon1349,
      AbsoluteGravityReviewByCanon1349, GoodsJustPenaltyClassByCanon1376p2]
  · refine ⟨rfl,⟨revised1376p2CensureReviewForBatch008 true false,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,?_⟩⟩
    · simp [CensureValidityRequirementByCanon1347, revised1376p2CensureReviewForBatch008]
    · simp [ContumacyDepartedByCanon1347p2, revised1376p2CensureReviewForBatch008]

example : ¬ Canon1376p2JustPenaltyRoute (censureGoods1376p2ForBatch008 (some .guideExpiatoryOnly)) :=
  canon1376p2_guide_scope_excludes_censure_candidate _ .interdict rfl rfl

example : ¬ Canon1376p2JustPenaltyRoute (censureGoods1376p2ForBatch008 none) := by
  intro h
  have impossible : (none : Option GoodsPenaltyScopeReadingByCanon1376p2) = some .statutoryJustPenalty := h.2.2.1.1
  contradiction

example : ¬ GoodsCensureConditionByCanon1376p2
    { censureGoods1376p2ForBatch008 (some .statutoryJustPenalty) with censureReview := some (revised1376p2CensureReviewForBatch008 false false) } := by
  intro h
  obtain ⟨r,eqReview,_,_,_,warning,_,_,_,_⟩ := h
  have eq : r = revised1376p2CensureReviewForBatch008 false false := Option.some.inj eqReview.symm
  rw [eq] at warning
  exact Bool.noConfusion warning.2.2.2.1

example : ¬ GoodsCensureConditionByCanon1376p2
    { censureGoods1376p2ForBatch008 (some .statutoryJustPenalty) with censureReview := some (revised1376p2CensureReviewForBatch008 true true) } := by
  intro h
  obtain ⟨r,eqReview,_,_,_,_,_,_,remaining,_⟩ := h
  have eq : r = revised1376p2CensureReviewForBatch008 true true := Option.some.inj eqReview.symm
  rw [eq] at remaining
  exact Bool.noConfusion remaining

example : ¬ GoodsJustPenaltySelectionReviewByCanon1376p2
    { expiatoryGoods1376p2ForBatch008 with selectionReview := (revised1376p2SelectionForBatch008 (.officeDeprivation ⟨"office"⟩) true false false true true) } := by
  simp [GoodsJustPenaltySelectionReviewByCanon1376p2, GoodsPenaltyDurationAgreementByCanon1376p2,
    expiatoryGoods1376p2ForBatch008, revised1376p2PenaltyForBatch008, revised1376p2SelectionForBatch008,
    reviewedGoods1376p2ForBatch008, revised1376p2FactsForBatch008, revised1376FactsForBatch008,
    RevisedIndeterminateSelectionScreenByCanon1349, RevisedProportionalityReviewByCanon1349, GoodsJustPenaltyClassByCanon1376p2]

example : ¬ GoodsJustPenaltySelectionReviewByCanon1376p2
    { expiatoryGoods1376p2ForBatch008 with selectionReview := (revised1376p2SelectionForBatch008 (.officeDeprivation ⟨"office"⟩) false true false true true) } := by
  simp [GoodsJustPenaltySelectionReviewByCanon1376p2, GoodsPenaltyDurationAgreementByCanon1376p2,
    expiatoryGoods1376p2ForBatch008, revised1376p2PenaltyForBatch008, revised1376p2SelectionForBatch008,
    reviewedGoods1376p2ForBatch008, revised1376p2FactsForBatch008, revised1376FactsForBatch008,
    RevisedIndeterminateSelectionScreenByCanon1349, RevisedProportionalityReviewByCanon1349,
    AbsoluteGravityReviewByCanon1349, GoodsJustPenaltyClassByCanon1376p2]

example : ¬ GoodsJustPenaltySelectionReviewByCanon1376p2
    { expiatoryGoods1376p2ForBatch008 with selectionReview := (revised1376p2SelectionForBatch008 (.officeDeprivation ⟨"office"⟩) false false false true false) } := by
  simp [GoodsJustPenaltySelectionReviewByCanon1376p2, GoodsPenaltyDurationAgreementByCanon1376p2,
    expiatoryGoods1376p2ForBatch008, revised1376p2PenaltyForBatch008, revised1376p2SelectionForBatch008,
    reviewedGoods1376p2ForBatch008, revised1376p2FactsForBatch008, revised1376FactsForBatch008,
    RevisedIndeterminateSelectionScreenByCanon1349, RevisedProportionalityReviewByCanon1349, GoodsJustPenaltyClassByCanon1376p2]

example : ¬ GoodsJustPenaltySelectionReviewByCanon1376p2
    { expiatoryGoods1376p2ForBatch008 with proposedPenalty := ⟨"different-penalty"⟩ } := by
  simp [GoodsJustPenaltySelectionReviewByCanon1376p2, expiatoryGoods1376p2ForBatch008, revised1376p2PenaltyForBatch008, revised1376p2SelectionForBatch008]

example : ¬ GoodsPenaltyDurationAgreementByCanon1376p2
    (revised1376p2PenaltyForBatch008 reviewedGoods1376p2ForBatch008 (.otherExpiatory ⟨.ecclesiasticalFine,.perpetual⟩) (some .guideExpiatoryOnly)
      (revised1376p2SelectionForBatch008 (.otherExpiatory ⟨.ecclesiasticalFine,.perpetual⟩) false false false true true) none true false) := by
  simp [GoodsPenaltyDurationAgreementByCanon1376p2, revised1376p2PenaltyForBatch008, revised1376p2SelectionForBatch008]

example : ¬ Canon1376p2JustPenaltyDutyFulfilled (censureGoods1376p2ForBatch008 (some .statutoryJustPenalty)) :=
  fun h => Bool.noConfusion h.2.1

example : OutstandingRepairObligationByCanon1376 expiatoryGoods1376p2ForBatch008.facts ⟨"harm"⟩ :=
  ⟨⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,fun h => Bool.noConfusion h.1⟩

-- Revised c1376 §2 n.1: actual same unauthorized act and own grave
-- source-level culpa for its actually omitted requirement, rather
-- than deriving guilt from absent deliberate evidence.
def revised1376GraveFaultForBatch008 (culpa deliberate general : Bool) : EcclesiasticalGoodsOffenseByCanon1376 :=
  { revised1376AdministrationForBatch008 .consent true true false true true deliberate general with
    reviewedGravePersonalCulpaForRequirementOmission := fun p d a g r k => culpa = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ a.key = "administration" ∧ g.key = "goods" ∧ r.key = "requirement" ∧ k = .consent }

example : Canon1376p2JustPenaltyDuty (revised1376GraveFaultForBatch008 true false true) :=
  canon1376p2i1_2021_actual_grave_personal_fault_requires_just_penalty _
    ⟨⟨⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨⟨"requirement"⟩,.consent,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩,
      ⟨⟨"requirement"⟩,.consent,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
      fun h => Bool.noConfusion h.1⟩ ⟨rfl,rfl,rfl⟩

example : ¬ GraveFaultGoodsOffenseByCanon1376p2i1 (revised1376GraveFaultForBatch008 false false true) := by
  intro offense
  obtain ⟨r,k,omission,culpa⟩ := offense.2.1
  exact Bool.noConfusion culpa.1

example : ¬ GraveFaultGoodsOffenseByCanon1376p2i1 (revised1376GraveFaultForBatch008 true true true) :=
  fun offense => offense.2.2 ⟨rfl,rfl,rfl⟩

example : ¬ GraveFaultGoodsOffenseByCanon1376p2i1
    { revised1376GraveFaultForBatch008 true false true with actualAlienationOfGoods := fun _ _ _ _ => False } :=
  fun offense => offense.1.2.1.elim id (fun admin => Bool.noConfusion admin.1)

example : ¬ GraveFaultGoodsOffenseByCanon1376p2i1
    { revised1376GraveFaultForBatch008 true false true with actualFailureToMeetRequirement := fun _ _ _ _ _ _ => False } := by
  intro offense
  obtain ⟨r,k,required,omitted⟩ := offense.1.2.2
  exact omitted

-- Actual omission and grave personal fault must concern the same
-- requirement, not two different prescribed or hypothetical conditions.
example : ¬ GravePersonalCulpaForActualOmissionByCanon1376p2i1
    { revised1376GraveFaultForBatch008 true false true with
      reviewedGravePersonalCulpaForRequirementOmission := fun _ _ _ _ r _ => r.key = "unrelated-requirement" } := by
  intro h
  obtain ⟨r,k,omission,culpa⟩ := h
  have required : r.key = "requirement" := omission.1.2.2.2.1
  exact (by decide : ("requirement" : String) ≠ "unrelated-requirement") (required.symm.trans culpa)

example : ¬ GravePersonalCulpaForActualOmissionByCanon1376p2i1
    { revised1376GraveFaultForBatch008 true false true with
      reviewedGravePersonalCulpaForRequirementOmission := fun _ _ _ _ _ k => k = .licence } := by
  intro h
  obtain ⟨r,k,omission,culpa⟩ := h
  have required : k = .consent := omission.1.2.2.2.2
  have wrong : GoodsAdministrationRequirementKindByCanon1376p1i2.consent = .licence := required.symm.trans culpa
  contradiction

example : ¬ Canon1376p2JustPenaltyDuty (revised1376GraveFaultForBatch008 true false false) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ Canon1376p1ListedPenaltyDuty (revised1376GraveFaultForBatch008 true false true) :=
  fun h => Bool.noConfusion h.2.1.1

-- Revised c1376 §2 n2: actual administration responsibility, actual
-- negligent conduct or omission and review finding of its gravity;
-- the residual route excludes the same established n1 delict.
def revised1376OtherNegligenceForBatch008 (ecclesial responsible conduct grave deliberate reviewed : Bool) : EcclesiasticalGoodsOffenseByCanon1376 :=
  { revised1376FactsForBatch008 false false deliberate reviewed false false false with
    actualEcclesiasticalGoods := fun g => ecclesial = true ∧ g.key = "goods"
    actualAdministrativeResponsibilityForGoods := fun p d g => responsible = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ g.key = "goods"
    actualNegligentAdministrationConduct := fun p d g => conduct = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ g.key = "goods"
    reviewedOtherwiseGraveAdministrationNegligence := fun p d g => grave = true ∧ p.key = "offender" ∧ d.key = "goods-offense" ∧ g.key = "goods" }

example : Canon1376p2JustPenaltyDuty (revised1376OtherNegligenceForBatch008 true true true true false true) :=
  canon1376p2i2_2021_actual_other_grave_negligence_requires_just_penalty _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,
      (fun fault => fault.1.2.1.elim (fun alienation => Bool.noConfusion alienation.1) id),
      fun deliberate => Bool.noConfusion deliberate.1⟩ ⟨rfl,rfl,rfl⟩

example : ¬ GraveNegligenceGoodsOffenseByCanon1376p2i2
    (revised1376OtherNegligenceForBatch008 false true true true false true) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ GraveNegligenceGoodsOffenseByCanon1376p2i2
    (revised1376OtherNegligenceForBatch008 true false true true false true) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ GraveNegligenceGoodsOffenseByCanon1376p2i2
    (revised1376OtherNegligenceForBatch008 true true false true false true) :=
  fun h => Bool.noConfusion h.2.2.1.1

example : ¬ GraveNegligenceGoodsOffenseByCanon1376p2i2
    (revised1376OtherNegligenceForBatch008 true true true false false true) :=
  fun h => Bool.noConfusion h.2.2.2.1.1

example : ¬ GraveNegligenceGoodsOffenseByCanon1376p2i2
    { revised1376OtherNegligenceForBatch008 true true true true false true with goods := ⟨"unrelated-goods"⟩ } := by
  simp [GraveNegligenceGoodsOffenseByCanon1376p2i2, revised1376OtherNegligenceForBatch008, revised1376FactsForBatch008]

example : ¬ GraveNegligenceGoodsOffenseByCanon1376p2i2
    (revised1376OtherNegligenceForBatch008 true true true true true true) :=
  fun h => h.2.2.2.2.2 ⟨rfl,rfl,rfl⟩

example : ¬ GraveNegligenceGoodsOffenseByCanon1376p2i2
    (revised1376p2FactsForBatch008 true true true true true false) := by
  intro h
  have fault : GraveFaultGoodsOffenseByCanon1376p2i1 (revised1376p2FactsForBatch008 true true true true true false) :=
    ⟨⟨rfl,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩,⟨⟨"permission"⟩,.licence,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩,
      ⟨⟨"permission"⟩,.licence,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
      fun deliberate => Bool.noConfusion deliberate.1⟩
  exact h.2.2.2.2.1 fault

example : ¬ Canon1376p2JustPenaltyDuty (revised1376OtherNegligenceForBatch008 true true true true false false) :=
  fun h => Bool.noConfusion h.2.1

-- Original c1377: actual alienation of the same ecclesiastical goods
-- without an actually missing prescribed licence, not other formalities.
def original1377FactsForBatch008 (ecclesial alienated prescribed missing reviewed imposed : Bool) :
    OriginalAlienationByCanon1377 where
  offender := ⟨"offender"⟩
  delict := ⟨"alienation"⟩
  goods := ⟨"goods"⟩
  alienation := ⟨"alienation-act"⟩
  actualEcclesiasticalGoods := fun g => ecclesial = true ∧ g.key = "goods"
  actualAlienationOfGoods := fun p d a g => alienated = true ∧ p.key = "offender" ∧ d.key = "alienation" ∧ a.key = "alienation-act" ∧ g.key = "goods"
  prescribedLicenceForAlienation := fun a g l => prescribed = true ∧ a.key = "alienation-act" ∧ g.key = "goods" ∧ l.key = "licence"
  actualMissingLicenceForAlienation := fun p d a g l => missing = true ∧ p.key = "offender" ∧ d.key = "alienation" ∧ a.key = "alienation-act" ∧ g.key = "goods" ∧ l.key = "licence"
  reviewedOriginalPenaltyConditions := fun p d => reviewed = true ∧ p.key = "offender" ∧ d.key = "alienation"
  actualJustPenaltyImposedForOffense := fun p d e => imposed = true ∧ p.key = "offender" ∧ d.key = "alienation" ∧ e.key = "penalty"

example : OriginalJustPenaltyDutyByCanon1377 (original1377FactsForBatch008 true true true true true false) :=
  canon1377_1983_unlicensed_alienation_requires_just_penalty _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨⟨"licence"⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩ ⟨rfl,rfl,rfl⟩

example : ¬ OriginalUnlicensedAlienationOffenseByCanon1377 (original1377FactsForBatch008 false true true true true false) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ OriginalUnlicensedAlienationOffenseByCanon1377 (original1377FactsForBatch008 true false true true true false) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ OriginalMissingPrescribedLicenceByCanon1377 (original1377FactsForBatch008 true true false true true false) := by
  intro h
  obtain ⟨licence,required,missing⟩ := h
  exact Bool.noConfusion required.1

example : ¬ OriginalJustPenaltyDutyByCanon1377 (original1377FactsForBatch008 true true true false true false) :=
  canon1377_1983_no_missing_prescribed_licence_no_duty _ (by
    intro h
    obtain ⟨licence,required,missing⟩ := h
    exact Bool.noConfusion missing.1)

example : ¬ OriginalUnlicensedAlienationOffenseByCanon1377
    { original1377FactsForBatch008 true true true true true false with alienation := ⟨"other-act"⟩ } := by
  simp [OriginalUnlicensedAlienationOffenseByCanon1377, OriginalMissingPrescribedLicenceByCanon1377, original1377FactsForBatch008]

example : ¬ OriginalMissingPrescribedLicenceByCanon1377
    { original1377FactsForBatch008 true true true true true false with
      actualMissingLicenceForAlienation := fun _ _ _ _ l => l.key = "other-licence" } := by
  intro h
  obtain ⟨licence,required,missing⟩ := h
  exact (by decide : ("licence" : String) ≠ "other-licence") (required.2.2.2.symm.trans missing)

example : ¬ OriginalJustPenaltyDutyByCanon1377 (original1377FactsForBatch008 true true true true false true) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ OriginalJustPenaltyDutyFulfilledByCanon1377 (original1377FactsForBatch008 true true true true true false) := by
  intro h
  obtain ⟨penalty,imposed⟩ := h.2
  exact Bool.noConfusion imposed.1

example : OriginalJustPenaltyDutyFulfilledByCanon1377 (original1377FactsForBatch008 true true true true true true) :=
  ⟨⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨⟨"licence"⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩,⟨rfl,rfl,rfl⟩⟩,
    ⟨⟨"penalty"⟩,rfl,rfl,rfl,rfl⟩⟩

-- Revised c1377 §1: distinct giver and acceptor offenses, actual same
-- benefit/transaction and requested unlawful office act or omission.
def revised1377BriberyForBatch008 (form : BriberyBenefitFormByCanon1377p1) (conduct : BriberyRequestedConductByCanon1377p1)
    (role : BriberyOfficeOrFunctionByCanon1377) (roleActive transfer purpose illicit accepted giverReviewed recipientReviewed : Bool) : EcclesialBriberyByCanon1377 where
  giver := ⟨"giver"⟩
  recipient := ⟨"recipient"⟩
  activeDelict := ⟨"active"⟩
  passiveDelict := ⟨"passive"⟩
  transaction := ⟨"transaction"⟩
  benefit := ⟨"benefit"⟩
  benefitForm := form
  requestedAct := ⟨"requested-act"⟩
  requestedConduct := conduct
  officeOrFunction := role
  actualRecipientExercisesChurchOfficeOrFunction := fun r t o => roleActive = true ∧ r.key = "recipient" ∧ t.key = "transaction" ∧ o = role
  actualGiftOrPromise := fun g d r t b f => transfer = true ∧ g.key = "giver" ∧ d.key = "active" ∧ r.key = "recipient" ∧ t.key = "transaction" ∧ b.key = "benefit" ∧ f = form
  actualGiftOrPromiseForRequestedConduct := fun g d r t b f a k => purpose = true ∧ g.key = "giver" ∧ d.key = "active" ∧ r.key = "recipient" ∧ t.key = "transaction" ∧ b.key = "benefit" ∧ f = form ∧ a.key = "requested-act" ∧ k = conduct
  actualUnlawfulRequestedConduct := fun r o a k => illicit = true ∧ r.key = "recipient" ∧ o = role ∧ a.key = "requested-act" ∧ k = conduct
  actualAcceptanceOfIllicitGiftOrPromise := fun r d g t b f a k => accepted = true ∧ r.key = "recipient" ∧ d.key = "passive" ∧ g.key = "giver" ∧ t.key = "transaction" ∧ b.key = "benefit" ∧ f = form ∧ a.key = "requested-act" ∧ k = conduct
  reviewedGeneralPenaltyConditions := fun p d => (giverReviewed = true ∧ p.key = "giver" ∧ d.key = "active") ∨ (recipientReviewed = true ∧ p.key = "recipient" ∧ d.key = "passive")
  actualHarmCausedByDelict := fun p d h => (p.key = "giver" ∧ d.key = "active" ∧ h.key = "active-harm") ∨ (p.key = "recipient" ∧ d.key = "passive" ∧ h.key = "passive-harm")
  reviewedRepairLiabilityForHarm := fun p d h => (p.key = "giver" ∧ d.key = "active" ∧ h.key = "active-harm") ∨ (p.key = "recipient" ∧ d.key = "passive" ∧ h.key = "passive-harm")
  actualReviewedSatisfactionOfRepairObligation := fun _ _ _ => False

def revised1377GiftForBatch008 (accepted giverReviewed recipientReviewed : Bool) :=
  revised1377BriberyForBatch008 .giftOfferedOrGiven .act (.office ⟨"office"⟩) true true true true accepted giverReviewed recipientReviewed

example : ActiveBriberyPenaltyDutyByCanon1377p1 (revised1377GiftForBatch008 false true false) := by
  simp [ActiveBriberyPenaltyDutyByCanon1377p1, BriberyOfferTriggerByCanon1377p1, revised1377GiftForBatch008, revised1377BriberyForBatch008]

example : ActiveBriberyPenaltyDutyByCanon1377p1
    (revised1377BriberyForBatch008 .promise .omission (.function ⟨"function"⟩) true true true true false true false) := by
  simp [ActiveBriberyPenaltyDutyByCanon1377p1, BriberyOfferTriggerByCanon1377p1, revised1377BriberyForBatch008]

example : PassiveBriberyPenaltyDutyByCanon1377p1 (revised1377GiftForBatch008 true false true) := by
  simp [PassiveBriberyPenaltyDutyByCanon1377p1, BriberyAcceptanceTriggerByCanon1377p1, BriberyOfferTriggerByCanon1377p1, revised1377GiftForBatch008, revised1377BriberyForBatch008]

example : ¬ ActiveBriberyPenaltyDutyByCanon1377p1 (revised1377GiftForBatch008 true false true) := by
  simp [ActiveBriberyPenaltyDutyByCanon1377p1, revised1377GiftForBatch008, revised1377BriberyForBatch008]

example : ¬ PassiveBriberyPenaltyDutyByCanon1377p1 (revised1377GiftForBatch008 false true true) := by
  simp [PassiveBriberyPenaltyDutyByCanon1377p1, BriberyAcceptanceTriggerByCanon1377p1, revised1377GiftForBatch008, revised1377BriberyForBatch008]

example : ¬ BriberyOfferTriggerByCanon1377p1
    (revised1377BriberyForBatch008 .promise .act (.office ⟨"office"⟩) false true true true true true true) := by
  simp [BriberyOfferTriggerByCanon1377p1, revised1377BriberyForBatch008]

example : ¬ BriberyOfferTriggerByCanon1377p1
    (revised1377BriberyForBatch008 .promise .act (.office ⟨"office"⟩) true false true true true true true) := by
  simp [BriberyOfferTriggerByCanon1377p1, revised1377BriberyForBatch008]

example : ¬ BriberyOfferTriggerByCanon1377p1
    (revised1377BriberyForBatch008 .promise .act (.office ⟨"office"⟩) true true true false true true true) := by
  simp [BriberyOfferTriggerByCanon1377p1, revised1377BriberyForBatch008]

example : ¬ BriberyOfferTriggerByCanon1377p1
    (revised1377BriberyForBatch008 .promise .act (.office ⟨"office"⟩) true true false true true true true) := by
  simp [BriberyOfferTriggerByCanon1377p1, revised1377BriberyForBatch008]

example : ¬ BriberyOfferTriggerByCanon1377p1
    { revised1377GiftForBatch008 true true true with benefit := ⟨"other-benefit"⟩ } := by
  simp [BriberyOfferTriggerByCanon1377p1, revised1377GiftForBatch008, revised1377BriberyForBatch008]

example : ¬ BriberyAcceptanceTriggerByCanon1377p1
    { revised1377GiftForBatch008 true true true with passiveDelict := ⟨"other-acceptance"⟩ } := by
  simp [BriberyAcceptanceTriggerByCanon1377p1, revised1377GiftForBatch008, revised1377BriberyForBatch008]

example : ¬ BriberyOfferTriggerByCanon1377p1
    { revised1377GiftForBatch008 true true true with benefitForm := .promise } := by
  simp [BriberyOfferTriggerByCanon1377p1, revised1377GiftForBatch008, revised1377BriberyForBatch008]

-- Active candidate is confined to c1336 §§2–4; no acceptance required.
def revised1377ActivePenaltyForBatch008 (kind : ExpiatoryPenaltyKindByCanon1336) (applicable imposed : Bool) : ActiveBriberyPenaltyResponseByCanon1377p1 where
  facts := revised1377GiftForBatch008 false true false
  proposedPenalty := ⟨"active-penalty"⟩
  descriptor := ⟨kind,.fixedTerm⟩
  reviewedApplicableJustPenalty := fun p d e k => applicable = true ∧ p.key = "giver" ∧ d.key = "active" ∧ e.key = "active-penalty" ∧ k.kind = kind
  actualSelectedPenaltyImposed := fun p d e k => imposed = true ∧ p.key = "giver" ∧ d.key = "active" ∧ e.key = "active-penalty" ∧ k.kind = kind

example : ActiveBriberyPenaltyDutyFulfilledByCanon1377p1 (revised1377ActivePenaltyForBatch008 .ecclesiasticalFine true true) := by
  simp [ActiveBriberyPenaltyDutyFulfilledByCanon1377p1, ActiveBriberyPenaltyRouteByCanon1377p1,
    ActiveBriberyPenaltyDutyByCanon1377p1, BriberyOfferTriggerByCanon1377p1, revised1377ActivePenaltyForBatch008, revised1377GiftForBatch008, revised1377BriberyForBatch008]

example : ¬ ActiveBriberyPenaltyRouteByCanon1377p1 (revised1377ActivePenaltyForBatch008 .dismissFromClericalState true true) :=
  fun h => h.2.1 rfl

example : ¬ ActiveBriberyPenaltyDutyFulfilledByCanon1377p1 (revised1377ActivePenaltyForBatch008 .prohibitResidence true false) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ ActiveBriberyPenaltyRouteByCanon1377p1 (revised1377ActivePenaltyForBatch008 .depriveOfficeOrFunction false true) :=
  fun h => Bool.noConfusion h.2.2.1

-- Passive candidate selection is reviewed for acceptor's own delict and
-- actual chosen sanction; gravity and local c1349/c1347 screens separate.
def revised1377PassiveSelectionForBatch008 (kind : PassiveBriberyPenaltyKindByCanon1377p1) (perpetual graver demands : Bool) : IndeterminatePenaltySelectionByCanon1349 where
  candidate := {
    offender := ⟨"recipient"⟩, delict := ⟨"passive"⟩, selectedPenalty := ⟨"passive-penalty"⟩
    qualifiedCompetentJudge := True, determination := .indeterminateNoOtherLawProvidingOtherwise
    selectedKind := PassiveBriberyPenaltyClassByCanon1377p1 kind, selectedGraverPenalty := graver = true
    selectedPerpetualPenalty := perpetual = true
    gravityReviewedOffender := ⟨"recipient"⟩, gravityReviewedDelict := ⟨"passive"⟩, gravityReviewedPenalty := ⟨"passive-penalty"⟩
    gravityWhollyRequiresSelectedPenalty := demands = true }
  proportionalityReviewedOffender := ⟨"recipient"⟩
  proportionalityReviewedDelict := ⟨"passive"⟩
  proportionalityReviewedPenalty := ⟨"passive-penalty"⟩
  proportionateToScandalCaused := True
  proportionateToGravityOfHarmCaused := True

def revised1377PassiveWarningForBatch008 (warned : Bool) : PassiveBriberyCensureReviewByCanon1377p1 where
  penalty := ⟨"passive-penalty"⟩
  warning := {
    offender := ⟨"recipient"⟩, delict := ⟨"passive"⟩, warnedOffender := ⟨"recipient"⟩, warnedDelict := ⟨"passive"⟩
    warningCount := 1, warnedToWithdrawFromContumacy := warned = true, qualifyingWarningAt := 10
    allowedRepentanceUntil := 11, impositionAt := 12, allottedTimeAdequateForRepentance := True }
  contumacy := {
    offender := ⟨"recipient"⟩, delict := ⟨"passive"⟩, trulyRepentedOf := fun _ _ => False
    adequatelyRepairedHarmOf := fun _ _ => False, adequatelyRepairedScandalOf := fun _ _ => False
    seriouslyPromisedAdequateRepairOfHarmAndScandal := fun _ _ => False }
  reviewedContinuedContumacy := True

def revised1377PassivePenaltyForBatch008 (kind : PassiveBriberyPenaltyKindByCanon1377p1)
    (selection : IndeterminatePenaltySelectionByCanon1349) (warning : Option PassiveBriberyCensureReviewByCanon1377p1)
    (reviewed imposed : Bool) : PassiveBriberyPenaltyResponseByCanon1377p1 where
  facts := revised1377GiftForBatch008 true false true
  proposedPenalty := ⟨"passive-penalty"⟩
  kind := kind
  selectionReview := selection
  censureReview := warning
  reviewedOtherLawSelection := fun _ _ _ _ => False
  reviewedPenaltyAppropriateAccordingToGravity := fun p d e _ => reviewed = true ∧ p.key = "recipient" ∧ d.key = "passive" ∧ e.key = "passive-penalty"
  actualSelectedPenaltyImposed := fun p d e _ => imposed = true ∧ p.key = "recipient" ∧ d.key = "passive" ∧ e.key = "passive-penalty"

def revised1377PassiveDeprivationForBatch008 :=
  revised1377PassivePenaltyForBatch008 (.officeDeprivation ⟨"office"⟩)
    (revised1377PassiveSelectionForBatch008 (.officeDeprivation ⟨"office"⟩) false false false) none true true

def revised1377PassiveCensureForBatch008 (warned : Bool) :=
  revised1377PassivePenaltyForBatch008 (.censure .interdict)
    (revised1377PassiveSelectionForBatch008 (.censure .interdict) false true true)
    (some (revised1377PassiveWarningForBatch008 warned)) true false

example : PassiveBriberyPenaltyDutyFulfilledByCanon1377p1 revised1377PassiveDeprivationForBatch008 := by
  refine ⟨⟨?_,?_,True.intro,⟨rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl⟩⟩
  · simp [PassiveBriberyPenaltyDutyByCanon1377p1, BriberyAcceptanceTriggerByCanon1377p1, BriberyOfferTriggerByCanon1377p1,
      revised1377PassiveDeprivationForBatch008, revised1377PassivePenaltyForBatch008, revised1377GiftForBatch008, revised1377BriberyForBatch008]
  · simp [PassiveBriberyPenaltySelectionByCanon1377p1, PassiveBriberyPenaltyDurationAgreementByCanon1377p1, revised1377PassiveDeprivationForBatch008, revised1377PassivePenaltyForBatch008,
      revised1377PassiveSelectionForBatch008, RevisedIndeterminateSelectionScreenByCanon1349, RevisedProportionalityReviewByCanon1349, PassiveBriberyPenaltyClassByCanon1377p1, revised1377GiftForBatch008, revised1377BriberyForBatch008]

example : PassiveBriberyPenaltyRouteByCanon1377p1 (revised1377PassiveCensureForBatch008 true) := by
  refine ⟨?_,?_,?_,⟨rfl,rfl,rfl,rfl⟩⟩
  · simp [PassiveBriberyPenaltyDutyByCanon1377p1, BriberyAcceptanceTriggerByCanon1377p1, BriberyOfferTriggerByCanon1377p1,
      revised1377PassiveCensureForBatch008, revised1377PassivePenaltyForBatch008, revised1377GiftForBatch008, revised1377BriberyForBatch008]
  · simp [PassiveBriberyPenaltySelectionByCanon1377p1, PassiveBriberyPenaltyDurationAgreementByCanon1377p1, revised1377PassiveCensureForBatch008, revised1377PassivePenaltyForBatch008,
      revised1377PassiveSelectionForBatch008, RevisedIndeterminateSelectionScreenByCanon1349, RevisedProportionalityReviewByCanon1349, AbsoluteGravityReviewByCanon1349, PassiveBriberyPenaltyClassByCanon1377p1, revised1377GiftForBatch008, revised1377BriberyForBatch008]
  · refine ⟨revised1377PassiveWarningForBatch008 true,rfl,rfl,rfl,rfl,?_,rfl,rfl,True.intro,?_⟩
    · simp [CensureValidityRequirementByCanon1347, revised1377PassiveWarningForBatch008]
    · simp [ContumacyDepartedByCanon1347p2, revised1377PassiveWarningForBatch008]

example : ¬ PassiveBriberyCensureConditionByCanon1377p1 (revised1377PassiveCensureForBatch008 false) := by
  intro h
  obtain ⟨r,eqReview,_,_,_,warning,_,_,_,_⟩ := h
  have eq : r = revised1377PassiveWarningForBatch008 false := Option.some.inj eqReview.symm
  rw [eq] at warning
  exact Bool.noConfusion warning.2.2.2.1

example : ¬ PassiveBriberyPenaltySelectionByCanon1377p1
    { revised1377PassiveDeprivationForBatch008 with proposedPenalty := ⟨"active-penalty"⟩ } := by
  simp [PassiveBriberyPenaltySelectionByCanon1377p1, revised1377PassiveDeprivationForBatch008, revised1377PassivePenaltyForBatch008, revised1377PassiveSelectionForBatch008]

example : ¬ PassiveBriberyPenaltyDutyFulfilledByCanon1377p1 (revised1377PassiveCensureForBatch008 true) :=
  fun h => Bool.noConfusion h.2.1

example : OutstandingBriberyRepairObligationByCanon1377p1 (revised1377GiftForBatch008 false true false) .giver ⟨"active-harm"⟩ :=
  ⟨⟨Or.inl ⟨rfl,rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl⟩⟩,id⟩

example : OutstandingBriberyRepairObligationByCanon1377p1 (revised1377GiftForBatch008 true false true) .acceptor ⟨"passive-harm"⟩ :=
  ⟨⟨Or.inr ⟨rfl,rfl,rfl⟩,Or.inr ⟨rfl,rfl,rfl⟩⟩,id⟩

example : ¬ BriberyRepairObligationByCanon1377p1 (revised1377GiftForBatch008 true false true) .giver ⟨"passive-harm"⟩ := by
  simp [BriberyRepairObligationByCanon1377p1, BriberyPartyOffenderByCanon1377p1, BriberyPartyDelictByCanon1377p1, revised1377GiftForBatch008, revised1377BriberyForBatch008]

-- Revised c1377 §2: three independently actual demands in exercise of the office/function.
def excess1377ForBatch008 (role : BriberyOfficeOrFunctionByCanon1377)
    (requested established : Nat) (exercise illegitimate offering additional personal reviewed : Bool) : EcclesialExcessChargeByCanon1377p2 where
  offender := ⟨"offender"⟩
  delict := ⟨"delict"⟩
  officeOrFunction := role
  exerciseActivity := ⟨"activity"⟩
  demand := ⟨"demand"⟩
  requestedFrom := .physical ⟨"payor"⟩
  requestedOffering := requested
  establishedOffering := established
  requestedDenomination := "unit"
  establishedDenomination := "unit"
  requestedBenefit := ⟨"benefit"⟩
  actualExerciseOfOfficeOrFunction := fun p a o => exercise = true ∧ p.key = "offender" ∧ a.key = "activity" ∧ o = role
  actualIllegitimateDemandWithinExercise := fun p d a o e s => illegitimate = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "activity" ∧ o = role ∧ e.key = "demand" ∧ s = .physical ⟨"payor"⟩
  actualOfferingAmountDemanded := fun p d e s n u => offering = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "demand" ∧ s = .physical ⟨"payor"⟩ ∧ n = requested ∧ u = "unit"
  actualOfferingAmountEstablishedForActivity := fun o a n u => o = role ∧ a.key = "activity" ∧ n = established ∧ u = "unit"
  actualAdditionalSumDemanded := fun p d e s => additional = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "demand" ∧ s = .physical ⟨"payor"⟩
  actualThingDemandedForOwnBenefit := fun p d e s b => personal = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "demand" ∧ s = .physical ⟨"payor"⟩ ∧ b.key = "benefit"
  reviewedGeneralPenaltyConditions := fun p d => reviewed = true ∧ p.key = "offender" ∧ d.key = "delict"
  actualHarmCausedByDelict := fun p d h => p.key = "offender" ∧ d.key = "delict" ∧ h.key = "harm"
  reviewedRepairLiabilityForHarm := fun p d h => p.key = "offender" ∧ d.key = "delict" ∧ h.key = "harm"
  actualReviewedSatisfactionOfRepairObligation := fun _ _ _ => False

def excess1377OfficeForBatch008 (requested established : Nat) (offering additional personal reviewed : Bool) :=
  excess1377ForBatch008 (.office ⟨"office"⟩) requested established true true offering additional personal reviewed

example : ExcessChargePenaltyDutyByCanon1377p2 (excess1377OfficeForBatch008 11 10 true false false true) := by
  simp [ExcessChargePenaltyDutyByCanon1377p2, ExcessChargeTriggerByCanon1377p2, ExcessOfferingDemandByCanon1377p2, AdditionalSumDemandByCanon1377p2, PersonalBenefitDemandByCanon1377p2, excess1377OfficeForBatch008, excess1377ForBatch008]

example : ¬ ExcessChargeTriggerByCanon1377p2 (excess1377OfficeForBatch008 10 10 true false false true) := by
  simp [ExcessChargeTriggerByCanon1377p2, ExcessOfferingDemandByCanon1377p2, AdditionalSumDemandByCanon1377p2, PersonalBenefitDemandByCanon1377p2, excess1377OfficeForBatch008, excess1377ForBatch008]

example : ¬ ExcessChargeTriggerByCanon1377p2 (excess1377OfficeForBatch008 9 10 true false false true) := by
  simp [ExcessChargeTriggerByCanon1377p2, ExcessOfferingDemandByCanon1377p2, AdditionalSumDemandByCanon1377p2, PersonalBenefitDemandByCanon1377p2, excess1377OfficeForBatch008, excess1377ForBatch008]

example : ExcessChargePenaltyDutyByCanon1377p2 (excess1377OfficeForBatch008 10 10 false true false true) := by
  simp [ExcessChargePenaltyDutyByCanon1377p2, ExcessChargeTriggerByCanon1377p2, ExcessOfferingDemandByCanon1377p2, AdditionalSumDemandByCanon1377p2, PersonalBenefitDemandByCanon1377p2, excess1377OfficeForBatch008, excess1377ForBatch008]

example : ExcessChargePenaltyDutyByCanon1377p2
    (excess1377ForBatch008 (.function ⟨"function"⟩) 0 10 true true false false true true) := by
  simp [ExcessChargePenaltyDutyByCanon1377p2, ExcessChargeTriggerByCanon1377p2, ExcessOfferingDemandByCanon1377p2, AdditionalSumDemandByCanon1377p2, PersonalBenefitDemandByCanon1377p2, excess1377ForBatch008]

example : ¬ ExcessChargeTriggerByCanon1377p2
    (excess1377ForBatch008 (.office ⟨"office"⟩) 11 10 false true true true true true) := by
  simp [ExcessChargeTriggerByCanon1377p2, excess1377ForBatch008]

example : ¬ ExcessChargeTriggerByCanon1377p2
    (excess1377ForBatch008 (.office ⟨"office"⟩) 11 10 true false true true true true) := by
  simp [ExcessChargeTriggerByCanon1377p2, excess1377ForBatch008]

example : ¬ ExcessChargeTriggerByCanon1377p2
    { excess1377OfficeForBatch008 11 10 true true true true with demand := ⟨"other-demand"⟩ } := by
  simp [ExcessChargeTriggerByCanon1377p2, excess1377OfficeForBatch008, excess1377ForBatch008]

example : ¬ ExcessOfferingDemandByCanon1377p2
    { excess1377OfficeForBatch008 11 10 true false false true with requestedDenomination := "other" } := by
  simp [ExcessOfferingDemandByCanon1377p2, excess1377OfficeForBatch008, excess1377ForBatch008]

example : ¬ ExcessChargePenaltyDutyByCanon1377p2 (excess1377OfficeForBatch008 11 10 true false false false) :=
  fun h => Bool.noConfusion h.2.1

def excess1377SelectionForBatch008 (kind : ExcessChargePenaltyKindByCanon1377p2) (perpetual : Bool) : IndeterminatePenaltySelectionByCanon1349 where
  candidate := {
    offender := ⟨"offender"⟩, delict := ⟨"delict"⟩, selectedPenalty := ⟨"penalty"⟩
    qualifiedCompetentJudge := True, determination := .indeterminateNoOtherLawProvidingOtherwise
    selectedKind := ExcessChargePenaltyClassByCanon1377p2 kind, selectedGraverPenalty := False
    selectedPerpetualPenalty := perpetual = true
    gravityReviewedOffender := ⟨"offender"⟩, gravityReviewedDelict := ⟨"delict"⟩, gravityReviewedPenalty := ⟨"penalty"⟩
    gravityWhollyRequiresSelectedPenalty := True }
  proportionalityReviewedOffender := ⟨"offender"⟩
  proportionalityReviewedDelict := ⟨"delict"⟩
  proportionalityReviewedPenalty := ⟨"penalty"⟩
  proportionateToScandalCaused := True
  proportionateToGravityOfHarmCaused := True

def excess1377ResponseForBatch008 (kind : ExcessChargePenaltyKindByCanon1377p2) (perpetual reviewed imposed : Bool) : ExcessChargePenaltyResponseByCanon1377p2 where
  facts := excess1377OfficeForBatch008 11 10 true false false true
  proposedPenalty := ⟨"penalty"⟩
  kind := kind
  selectionReview := excess1377SelectionForBatch008 kind perpetual
  censureReview := none
  reviewedOtherLawSelection := fun _ _ _ _ => False
  reviewedApplicableAndAppropriatePenalty := fun p d e _ => reviewed = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "penalty"
  actualSelectedPenaltyImposed := fun p d e _ => imposed = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "penalty"

example : ExcessChargePenaltyDutyFulfilledByCanon1377p2
    (excess1377ResponseForBatch008 (.monetaryFine 1 "unit") false true true) := by
  simp [ExcessChargePenaltyDutyFulfilledByCanon1377p2, ExcessChargePenaltyRouteByCanon1377p2, ExcessChargePenaltyShapeByCanon1377p2,
    ExcessChargePenaltySelectionByCanon1377p2, ExcessChargeCensureConditionByCanon1377p2, ExcessChargePenaltyClassByCanon1377p2,
    RevisedIndeterminateSelectionScreenByCanon1349, RevisedProportionalityReviewByCanon1349, excess1377ResponseForBatch008, excess1377SelectionForBatch008,
    ExcessChargePenaltyDutyByCanon1377p2, ExcessChargeTriggerByCanon1377p2, ExcessOfferingDemandByCanon1377p2,
    AdditionalSumDemandByCanon1377p2, PersonalBenefitDemandByCanon1377p2, excess1377OfficeForBatch008, excess1377ForBatch008]

example : ExcessChargePenaltyRouteByCanon1377p2
    (excess1377ResponseForBatch008 (.other (.officeDeprivation ⟨"office"⟩)) false true false) := by
  simp [ExcessChargePenaltyRouteByCanon1377p2, ExcessChargePenaltyShapeByCanon1377p2,
    ExcessChargePenaltySelectionByCanon1377p2, ExcessChargeCensureConditionByCanon1377p2, ExcessChargePenaltyClassByCanon1377p2,
    PassiveBriberyPenaltyClassByCanon1377p1, RevisedIndeterminateSelectionScreenByCanon1349, RevisedProportionalityReviewByCanon1349,
    excess1377ResponseForBatch008, excess1377SelectionForBatch008, ExcessChargePenaltyDutyByCanon1377p2, ExcessChargeTriggerByCanon1377p2,
    ExcessOfferingDemandByCanon1377p2, AdditionalSumDemandByCanon1377p2, PersonalBenefitDemandByCanon1377p2,
    excess1377OfficeForBatch008, excess1377ForBatch008]

example : ¬ ExcessChargePenaltyShapeByCanon1377p2 (excess1377ResponseForBatch008 (.monetaryFine 0 "unit") false true true) := by
  simp [ExcessChargePenaltyShapeByCanon1377p2, excess1377ResponseForBatch008]

example : ¬ ExcessChargePenaltyShapeByCanon1377p2
    (excess1377ResponseForBatch008 (.other (.otherExpiatory ⟨.ecclesiasticalFine,.fixedTerm⟩)) false true true) := by
  simp [ExcessChargePenaltyShapeByCanon1377p2, excess1377ResponseForBatch008]

example : ¬ ExcessChargePenaltySelectionByCanon1377p2
    { excess1377ResponseForBatch008 (.monetaryFine 1 "unit") false true true with proposedPenalty := ⟨"other-penalty"⟩ } := by
  simp [ExcessChargePenaltySelectionByCanon1377p2, excess1377ResponseForBatch008, excess1377SelectionForBatch008]

example : ¬ ExcessChargePenaltyDutyFulfilledByCanon1377p2
    (excess1377ResponseForBatch008 (.monetaryFine 1 "unit") false true false) := fun h => Bool.noConfusion h.2.1

example : ¬ ExcessChargePenaltyRouteByCanon1377p2
    (excess1377ResponseForBatch008 (.monetaryFine 1 "unit") false false true) := fun h => Bool.noConfusion h.2.2.2.2.1

example : ¬ ExcessChargeCensureConditionByCanon1377p2
    (excess1377ResponseForBatch008 (.other (.censure .interdict)) false true true) := by
  simp [ExcessChargeCensureConditionByCanon1377p2, excess1377ResponseForBatch008]

example : OutstandingExcessChargeRepairObligationByCanon1377p2 (excess1377OfficeForBatch008 11 10 true false false true) ⟨"harm"⟩ :=
  ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩,id⟩

example : ¬ ExcessChargeRepairObligationByCanon1377p2 (excess1377OfficeForBatch008 11 10 true false false true) ⟨"unrelated-harm"⟩ := by
  simp [ExcessChargeRepairObligationByCanon1377p2, excess1377OfficeForBatch008, excess1377ForBatch008]

-- Historical c1378 §1, specifically c977's accomplice-absolution act
-- outside the danger-of-death exception; review of automatic incurrence is separate.
def original1378AbsolutionForBatch008
    (priest act accomplice outside danger contrary automatic exempt mitigating : Bool) : OriginalPriestAbsolutionByCanon1378p1 where
  offender := ⟨"priest"⟩
  delict := ⟨"delict"⟩
  absolutionAct := ⟨"absolution"⟩
  penitent := ⟨"penitent"⟩
  actualActorIsPriest := fun p => priest = true ∧ p.key = "priest"
  actualActPurportingSacramentalAbsolution := fun p d a q => act = true ∧ p.key = "priest" ∧ d.key = "delict" ∧ a.key = "absolution" ∧ q.key = "penitent"
  actualAccompliceInSixthCommandmentSin := fun p q a => accomplice = true ∧ p.key = "priest" ∧ q.key = "penitent" ∧ a.key = "absolution"
  reviewedOutsideDangerOfDeath := fun q a => outside = true ∧ q.key = "penitent" ∧ a.key = "absolution"
  actualDangerOfDeath := fun q a => danger = true ∧ q.key = "penitent" ∧ a.key = "absolution"
  reviewedContraryToCanon977 := fun p d a q => contrary = true ∧ p.key = "priest" ∧ d.key = "delict" ∧ a.key = "absolution" ∧ q.key = "penitent"
  reviewedOriginalAutomaticPenaltyConditions := fun p d => automatic = true ∧ p.key = "priest" ∧ d.key = "delict"
  knownOriginalCanon1323Exemption := fun p d => exempt = true ∧ p.key = "priest" ∧ d.key = "delict"
  knownOriginalCanon1324p3Exclusion := fun p d => mitigating = true ∧ p.key = "priest" ∧ d.key = "delict"

def original1378ReviewedForBatch008 :=
  original1378AbsolutionForBatch008 true true true true false true true false false

example : OriginalReservedLataeExcommunicationByCanon1378p1 original1378ReviewedForBatch008 := by
  simp [OriginalReservedLataeExcommunicationByCanon1378p1, OriginalCanon977OffenseByCanon1378p1, original1378ReviewedForBatch008, original1378AbsolutionForBatch008]

example : ¬ OriginalCanon977OffenseByCanon1378p1
    (original1378AbsolutionForBatch008 false true true true false true true false false) := fun h => Bool.noConfusion h.1.1

example : ¬ OriginalCanon977OffenseByCanon1378p1
    (original1378AbsolutionForBatch008 true false true true false true true false false) := fun h => Bool.noConfusion h.2.1.1

example : ¬ OriginalCanon977OffenseByCanon1378p1
    (original1378AbsolutionForBatch008 true true false true false true true false false) := fun h => Bool.noConfusion h.2.2.1.1

example : ¬ OriginalCanon977OffenseByCanon1378p1
    (original1378AbsolutionForBatch008 true true true true true true true false false) :=
  canon1378p1_1983_danger_of_death_excludes_c977_route _ ⟨rfl,rfl,rfl⟩

example : ¬ OriginalCanon977OffenseByCanon1378p1
    (original1378AbsolutionForBatch008 true true true false false true true false false) := fun h => Bool.noConfusion h.2.2.2.1.1

example : ¬ OriginalCanon977OffenseByCanon1378p1
    (original1378AbsolutionForBatch008 true true true true false false true false false) := fun h => Bool.noConfusion h.2.2.2.2.2.1

example : ¬ OriginalCanon977OffenseByCanon1378p1
    { original1378ReviewedForBatch008 with penitent := ⟨"other-penitent"⟩ } := by
  simp [OriginalCanon977OffenseByCanon1378p1, original1378ReviewedForBatch008, original1378AbsolutionForBatch008]

example : ¬ OriginalCanon977OffenseByCanon1378p1
    { original1378ReviewedForBatch008 with absolutionAct := ⟨"unrelated-act"⟩ } := by
  simp [OriginalCanon977OffenseByCanon1378p1, original1378ReviewedForBatch008, original1378AbsolutionForBatch008]

example : OriginalCanon977OffenseByCanon1378p1
    (original1378AbsolutionForBatch008 true true true true false true false false false) := by
  simp [OriginalCanon977OffenseByCanon1378p1, original1378AbsolutionForBatch008]

example : ¬ OriginalReservedLataeExcommunicationByCanon1378p1
    (original1378AbsolutionForBatch008 true true true true false true false false false) := fun h => Bool.noConfusion h.2.1.1

example : ¬ OriginalReservedLataeExcommunicationByCanon1378p1
    (original1378AbsolutionForBatch008 true true true true false true true true false) :=
  canon1378p1_1983_known_general_exclusion_blocks_automatic_route _ (Or.inl ⟨rfl,rfl,rfl⟩)

example : ¬ OriginalReservedLataeExcommunicationByCanon1378p1
    (original1378AbsolutionForBatch008 true true true true false true true false true) :=
  canon1378p1_1983_known_general_exclusion_blocks_automatic_route _ (Or.inr ⟨rfl,rfl,rfl⟩)

example : ¬ OriginalReservedLataeExcommunicationByCanon1378p1
    { original1378ReviewedForBatch008 with reviewedOriginalAutomaticPenaltyConditions := fun p d => p.key = "priest" ∧ d.key = "other-delict" } := by
  simp [OriginalReservedLataeExcommunicationByCanon1378p1, original1378ReviewedForBatch008, original1378AbsolutionForBatch008]

-- Revised c1378 §1: voluntary act/omission in a held capacity,
-- subsidiarity for the same conduct, and gravity-selected response.
def abuse1378ForBatch008 (capacity : AbusedEcclesiasticalCapacityByCanon1378p1)
    (kind : AbuseConductByCanon1378p1) (held abuse outside known reviewed : Bool) : EcclesiasticalAbuseByCanon1378p1 where
  offender := ⟨"offender"⟩
  delict := ⟨"delict"⟩
  conduct := ⟨"conduct"⟩
  conductKind := kind
  capacity := capacity
  actualHoldsEcclesiasticalCapacity := fun p a c => held = true ∧ p.key = "offender" ∧ a.key = "conduct" ∧ c = capacity
  actualVoluntaryAbuseOfCapacity := fun p d a k c => abuse = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct" ∧ k = kind ∧ c = capacity
  reviewedCaseNotAlreadyProvidedFor := fun p d a => outside = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct"
  knownCaseAlreadyProvidedFor := fun p d a => known = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct"
  reviewedGeneralPenaltyConditions := fun p d => reviewed = true ∧ p.key = "offender" ∧ d.key = "delict"
  actualHarmCausedByDelict := fun p d h => p.key = "offender" ∧ d.key = "delict" ∧ h.key = "harm"
  reviewedRepairLiabilityForHarm := fun p d h => p.key = "offender" ∧ d.key = "delict" ∧ h.key = "harm"
  actualReviewedSatisfactionOfRepairObligation := fun _ _ _ => False

def functionAbuse1378ForBatch008 :=
  abuse1378ForBatch008 (.function ⟨"function"⟩) .omission true true true false true

example : AbusePenaltyDutyByCanon1378p1
    (abuse1378ForBatch008 (.power ⟨"power"⟩) .act true true true false true) := by
  simp [AbusePenaltyDutyByCanon1378p1, AbuseTriggerByCanon1378p1, abuse1378ForBatch008]

example : AbusePenaltyDutyByCanon1378p1 functionAbuse1378ForBatch008 := by
  simp [AbusePenaltyDutyByCanon1378p1, AbuseTriggerByCanon1378p1, functionAbuse1378ForBatch008, abuse1378ForBatch008]

example : ¬ AbuseTriggerByCanon1378p1
    (abuse1378ForBatch008 (.office ⟨"office"⟩) .act false true true false true) := fun h => Bool.noConfusion h.1.1

example : ¬ AbuseTriggerByCanon1378p1
    (abuse1378ForBatch008 (.office ⟨"office"⟩) .omission true false true false true) := fun h => Bool.noConfusion h.2.1.1

example : ¬ AbuseTriggerByCanon1378p1
    (abuse1378ForBatch008 (.office ⟨"office"⟩) .act true true false false true) := fun h => Bool.noConfusion h.2.2.1.1

example : ¬ AbuseTriggerByCanon1378p1
    (abuse1378ForBatch008 (.office ⟨"office"⟩) .act true true true true true) :=
  canon1378p1_revised_abuse_trigger_excludes_cases_already_provided_for _ ⟨rfl,rfl,rfl,rfl⟩

example : ¬ AbuseTriggerByCanon1378p1
    { functionAbuse1378ForBatch008 with conduct := ⟨"other-conduct"⟩ } := by
  simp [AbuseTriggerByCanon1378p1, functionAbuse1378ForBatch008, abuse1378ForBatch008]

example : ¬ AbusePenaltyDutyByCanon1378p1
    (abuse1378ForBatch008 (.office ⟨"office"⟩) .act true true true false false) := fun h => Bool.noConfusion h.2.1

def abuse1378ResponseForBatch008 (kind : AbusePenaltyKindByCanon1378p1) (gravity imposed : Bool) : AbusePenaltyResponseByCanon1378p1 where
  facts := functionAbuse1378ForBatch008
  proposedPenalty := ⟨"penalty"⟩
  kind := kind
  selectionReview := {
    candidate := {
      offender := ⟨"offender"⟩, delict := ⟨"delict"⟩, selectedPenalty := ⟨"penalty"⟩
      qualifiedCompetentJudge := True, determination := .indeterminateNoOtherLawProvidingOtherwise
      selectedKind := AbusePenaltyClassByCanon1378p1 kind, selectedGraverPenalty := False
      selectedPerpetualPenalty := False
      gravityReviewedOffender := ⟨"offender"⟩, gravityReviewedDelict := ⟨"delict"⟩, gravityReviewedPenalty := ⟨"penalty"⟩
      gravityWhollyRequiresSelectedPenalty := True }
    proportionalityReviewedOffender := ⟨"offender"⟩, proportionalityReviewedDelict := ⟨"delict"⟩
    proportionalityReviewedPenalty := ⟨"penalty"⟩, proportionateToScandalCaused := True
    proportionateToGravityOfHarmCaused := True }
  censureReview := none
  reviewedOtherLawSelection := fun _ _ _ _ => False
  reviewedPenaltyApplicableAccordingToConductGravity := fun p d a k e _ =>
    gravity = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct" ∧ k = .omission ∧ e.key = "penalty"
  actualSelectedPenaltyImposed := fun p d e _ => imposed = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "penalty"

def functionDeprivation1378ForBatch008 (gravity imposed : Bool) :=
  abuse1378ResponseForBatch008 (.deprivationOfCapacity (.function ⟨"function"⟩)) gravity imposed

example : AbuseDeprivationOfSameCapacityRouteByCanon1378p1 (functionDeprivation1378ForBatch008 true false) := by
  simp [AbuseDeprivationOfSameCapacityRouteByCanon1378p1, AbusePenaltyRouteByCanon1378p1, AbusePenaltyShapeByCanon1378p1,
    AbusePenaltySelectionByCanon1378p1, AbuseCensureConditionByCanon1378p1, RevisedIndeterminateSelectionScreenByCanon1349,
    RevisedProportionalityReviewByCanon1349, functionDeprivation1378ForBatch008, abuse1378ResponseForBatch008,
    AbusePenaltyDutyByCanon1378p1, AbuseTriggerByCanon1378p1, functionAbuse1378ForBatch008, abuse1378ForBatch008]

example : AbusePenaltyDutyFulfilledByCanon1378p1
    (abuse1378ResponseForBatch008 (.otherExpiatory ⟨.ecclesiasticalFine,.fixedTerm⟩) true true) := by
  simp [AbusePenaltyDutyFulfilledByCanon1378p1, AbusePenaltyRouteByCanon1378p1, AbusePenaltyShapeByCanon1378p1,
    AbusePenaltySelectionByCanon1378p1, AbuseCensureConditionByCanon1378p1, RevisedIndeterminateSelectionScreenByCanon1349,
    RevisedProportionalityReviewByCanon1349, abuse1378ResponseForBatch008, AbusePenaltyDutyByCanon1378p1,
    AbuseTriggerByCanon1378p1, functionAbuse1378ForBatch008, abuse1378ForBatch008]

example : ¬ AbusePenaltyShapeByCanon1378p1
    (abuse1378ResponseForBatch008 (.deprivationOfCapacity (.function ⟨"other-function"⟩)) true true) := by
  simp [AbusePenaltyShapeByCanon1378p1, abuse1378ResponseForBatch008, functionAbuse1378ForBatch008, abuse1378ForBatch008]

example : ¬ AbusePenaltyShapeByCanon1378p1
    (abuse1378ResponseForBatch008 (.otherExpiatory ⟨.depriveDelegatedGovernancePower,.fixedTerm⟩) true true) := by
  simp [AbusePenaltyShapeByCanon1378p1, abuse1378ResponseForBatch008]

example : ¬ AbuseCensureConditionByCanon1378p1
    (abuse1378ResponseForBatch008 (.censure .interdict) true true) := by
  simp [AbuseCensureConditionByCanon1378p1, abuse1378ResponseForBatch008]

example : ¬ AbusePenaltySelectionByCanon1378p1
    { functionDeprivation1378ForBatch008 true true with proposedPenalty := ⟨"unreviewed-penalty"⟩ } := by
  simp [AbusePenaltySelectionByCanon1378p1, functionDeprivation1378ForBatch008, abuse1378ResponseForBatch008]

example : ¬ AbusePenaltyRouteByCanon1378p1 (functionDeprivation1378ForBatch008 false true) := fun h => Bool.noConfusion h.2.2.2.2.1

example : ¬ AbusePenaltyDutyFulfilledByCanon1378p1 (functionDeprivation1378ForBatch008 true false) := fun h => Bool.noConfusion h.2.1

example : OutstandingAbuseRepairObligationByCanon1378p1 functionAbuse1378ForBatch008 ⟨"harm"⟩ :=
  ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩,id⟩

example : ¬ AbuseRepairObligationByCanon1378p1 functionAbuse1378ForBatch008 ⟨"other-harm"⟩ := by
  simp [AbuseRepairObligationByCanon1378p1, functionAbuse1378ForBatch008, abuse1378ForBatch008]

-- Historical c1378 §2 heading uses vel without the revised etiam.
-- Status-specific general automatic conditions apply to the same conduct.
def original1378AutomaticForBatch008 (act : OriginalSacramentalActByCanon1378)
    (actual noncleric cleric interdict suspension exemption mitigation : Bool) : OriginalAutomaticCensureCaseByCanon1378p2 where
  facts := {
    offender := ⟨"offender"⟩, delict := ⟨"delict"⟩, actIdentity := ⟨"conduct"⟩, penitent := ⟨"penitent"⟩
    reviewedNotPromotedToPriestlyOrder := fun p a => p.key = "offender" ∧ a.key = "conduct"
    knownPromotedToPriestlyOrder := fun _ _ => False
    actualLiturgicalActOfEucharisticSacrificeAttempt := fun p d a => actual = true ∧
      act = .nonpriestAttemptsEucharisticSacrifice ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct"
    actualAbsolutionOrConfessionConduct := fun p d a q k => actual = true ∧
      act = k ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct" ∧ q.key = "penitent"
    reviewedUnableValidlyToAbsolve := fun p d a q => p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct" ∧ q.key = "penitent"
    reviewedValidCapacityGround := fun _ _ _ _ _ => False
    reviewedOutsideCanon1378p1 := fun p d a q => p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct" ∧ q.key = "penitent"
    knownCanon1378p1Case := fun _ _ _ _ => False }
  reviewedClericAtConduct := fun p a => cleric = true ∧ p.key = "offender" ∧ a.key = "conduct"
  reviewedNonclericAtConduct := fun p a => noncleric = true ∧ p.key = "offender" ∧ a.key = "conduct"
  reviewedOriginalAutomaticIncurrenceConditions := fun p d a k =>
    p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct" ∧
      match k with
      | .interdict => interdict = true
      | .suspension => suspension = true
  knownOriginalCanon1323Exemption := fun p d => exemption = true ∧ p.key = "offender" ∧ d.key = "delict"
  knownOriginalCanon1324p3Exclusion := fun p d => mitigation = true ∧ p.key = "offender" ∧ d.key = "delict"

def original1378EucharistForBatch008 (actual noncleric cleric interdict suspension exemption mitigation : Bool) :=
  original1378AutomaticForBatch008 .nonpriestAttemptsEucharisticSacrifice actual noncleric cleric interdict suspension exemption mitigation

example : OriginalAutomaticCensureRouteByCanon1378p2
    (original1378EucharistForBatch008 true true false true false false false) .interdict :=
  ⟨.eucharistCase ⟨⟨rfl,rfl⟩,id,⟨rfl,rfl,rfl,rfl,rfl⟩⟩, ⟨⟨rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩,
    ⟨rfl,rfl,rfl,rfl⟩, fun h => Bool.noConfusion h.1, fun h => Bool.noConfusion h.1⟩

example : OriginalAutomaticCensureRouteByCanon1378p2
    (original1378EucharistForBatch008 true false true false true false false) .suspension :=
  ⟨.eucharistCase ⟨⟨rfl,rfl⟩,id,⟨rfl,rfl,rfl,rfl,rfl⟩⟩, ⟨⟨rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩,
    ⟨rfl,rfl,rfl,rfl⟩, fun h => Bool.noConfusion h.1, fun h => Bool.noConfusion h.1⟩

example : OriginalAutomaticCensureRouteByCanon1378p2
    (original1378AutomaticForBatch008 .hearsSacramentalConfession true false true false true false false) .suspension :=
  ⟨.absolutionCase ⟨⟨⟨rfl,rfl,rfl,rfl⟩,id⟩,⟨⟨rfl,rfl,rfl,rfl⟩,fun _ => id⟩,Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩, ⟨⟨rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩,
    ⟨rfl,rfl,rfl,rfl⟩, fun h => Bool.noConfusion h.1, fun h => Bool.noConfusion h.1⟩

example : ¬ OriginalAutomaticCensureRouteByCanon1378p2
    (original1378EucharistForBatch008 true false true true true false false) .interdict :=
  canon1378p2_1983_clerical_status_selects_suspension_over_interdict _ ⟨rfl,rfl,rfl⟩

example : ¬ OriginalAutomaticCensureRouteByCanon1378p2
    (original1378EucharistForBatch008 true true false true true false false) .suspension :=
  fun h => Bool.noConfusion h.2.1.1.1

example : ¬ OriginalAutomaticCensureRouteByCanon1378p2
    (original1378EucharistForBatch008 true false false true true false false) .interdict :=
  fun h => Bool.noConfusion h.2.1.1.1

example : ¬ OriginalAutomaticCensureRouteByCanon1378p2
    (original1378EucharistForBatch008 true true true true true false false) .suspension :=
  fun h => h.2.1.2 ⟨rfl,rfl,rfl⟩

example : ¬ OriginalAutomaticCensureRouteByCanon1378p2
    (original1378EucharistForBatch008 false true false true false false false) .interdict := by
  intro h
  cases h.1 with
  | eucharistCase attempt => exact Bool.noConfusion attempt.2.2.1
  | absolutionCase offense =>
    exact offense.2.2.elim (fun attempt => Bool.noConfusion attempt.1)
      (fun hearing => Bool.noConfusion hearing.1)

example : ¬ OriginalAutomaticCensureRouteByCanon1378p2
    (original1378EucharistForBatch008 true true false false true false false) .interdict :=
  fun h => Bool.noConfusion h.2.2.1.2.2.2

example : ¬ OriginalAutomaticCensureRouteByCanon1378p2
    (original1378EucharistForBatch008 true true false true false true false) .interdict :=
  fun h => h.2.2.2.1 ⟨rfl,rfl,rfl⟩

example : ¬ OriginalAutomaticCensureRouteByCanon1378p2
    (original1378EucharistForBatch008 true false true false true false true) .suspension :=
  fun h => h.2.2.2.2 ⟨rfl,rfl,rfl⟩

example : ¬ OriginalAutomaticCensureRouteByCanon1378p2
    { original1378EucharistForBatch008 true true false true false false false with
      reviewedNonclericAtConduct := fun _ a => a.key = "other-conduct" } .interdict := by
  intro h
  exact (by decide : ("conduct" : String) ≠ "other-conduct") h.2.1.1

example : OriginalPenaltyByCanon1378
    (original1378EucharistForBatch008 true false false false false false false).facts .p2Offense := .eucharistCase ⟨⟨rfl,rfl⟩,id,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

-- Revised c1378 §2: causal culpable negligence with harm to another
-- or scandal, and a distinct just-penalty/actual repair consequence.
def negligent1378ForBatch008 (kind : AbuseConductByCanon1378p1)
    (capacity : AbusedEcclesiasticalCapacityByCanon1378p1) (victim : CanonLaw.Ontology.SubjectId)
    (held actual illicit negligent harm scandal reviewed : Bool) : NegligentEcclesiasticalAbuseByCanon1378p2 where
  offender := ⟨"offender"⟩
  delict := ⟨"delict"⟩
  conduct := ⟨"conduct"⟩
  conductKind := kind
  capacity := capacity
  actualHoldsEcclesiasticalCapacity := fun p a c => held = true ∧ p.key = "offender" ∧ a.key = "conduct" ∧ c = capacity
  actualActOrOmissionOfCapacity := fun p d a k c => actual = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct" ∧ k = kind ∧ c = capacity
  reviewedConductIllegitimate := fun p d a => illicit = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct"
  reviewedConductThroughCulpableNegligence := fun p d a => negligent = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct"
  actualHarmToSubjectFromConduct := fun p d a v h => harm = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct" ∧ v = victim ∧ h.key = "harm"
  actualScandalFromConduct := fun p d a e => scandal = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct" ∧ e.key = "scandal"
  reviewedGeneralPenaltyConditions := fun p d => reviewed = true ∧ p.key = "offender" ∧ d.key = "delict"
  reviewedRepairLiabilityForHarm := fun p d a v h => p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct" ∧ v = victim ∧ h.key = "harm"
  actualReviewedSatisfactionOfRepairObligation := fun _ _ _ _ _ => False

def negligent1378OfficeForBatch008 (harm scandal reviewed : Bool) :=
  negligent1378ForBatch008 .act (.office ⟨"office"⟩) (.physical ⟨"victim"⟩)
    true true true true harm scandal reviewed

example : NegligentAbusePenaltyDutyByCanon1378p2 (negligent1378OfficeForBatch008 true false true) := by
  refine ⟨⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,?_⟩,⟨rfl,rfl,rfl⟩⟩
  exact Or.inl ⟨.physical ⟨"victim"⟩,⟨"harm"⟩,by decide,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

example : NegligentAbusePenaltyDutyByCanon1378p2
    (negligent1378ForBatch008 .omission (.function ⟨"function"⟩) (.physical ⟨"victim"⟩)
      true true true true false true true) := by
  refine ⟨⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,?_⟩,⟨rfl,rfl,rfl⟩⟩
  exact Or.inr ⟨⟨"scandal"⟩,rfl,rfl,rfl,rfl,rfl⟩

example : ¬ NegligentAbuseTriggerByCanon1378p2 (negligent1378OfficeForBatch008 false false true) := by
  apply canon1378p2_no_damage_or_scandal_no_negligent_abuse_route
  · intro h
    obtain ⟨victim,harm,_,caused⟩ := h
    exact Bool.noConfusion caused.1
  · intro h
    obtain ⟨scandal,caused⟩ := h
    exact Bool.noConfusion caused.1

example : ¬ NegligentAbuseHarmToAnotherByCanon1378p2
    (negligent1378ForBatch008 .act (.power ⟨"power"⟩) (.physical ⟨"offender"⟩)
      true true true true true false true) := by
  intro h
  obtain ⟨victim,harm,distinct,caused⟩ := h
  exact distinct caused.2.2.2.2.1

example : ¬ NegligentAbuseTriggerByCanon1378p2
    (negligent1378ForBatch008 .act (.power ⟨"power"⟩) (.physical ⟨"victim"⟩)
      false true true true true true true) := fun h => Bool.noConfusion h.1.1

example : ¬ NegligentAbuseTriggerByCanon1378p2
    (negligent1378ForBatch008 .act (.power ⟨"power"⟩) (.physical ⟨"victim"⟩)
      true false true true true true true) := fun h => Bool.noConfusion h.2.1.1

example : ¬ NegligentAbuseTriggerByCanon1378p2
    (negligent1378ForBatch008 .act (.power ⟨"power"⟩) (.physical ⟨"victim"⟩)
      true true false true true true true) := fun h => Bool.noConfusion h.2.2.1.1

example : ¬ NegligentAbuseTriggerByCanon1378p2
    (negligent1378ForBatch008 .act (.power ⟨"power"⟩) (.physical ⟨"victim"⟩)
      true true true false true true true) := fun h => Bool.noConfusion h.2.2.2.1.1

example : ¬ NegligentAbuseScandalByCanon1378p2
    { negligent1378OfficeForBatch008 false true true with conduct := ⟨"other-conduct"⟩ } := by
  intro h
  obtain ⟨scandal,caused⟩ := h
  exact (by decide : ("other-conduct" : String) ≠ "conduct") caused.2.2.2.1

example : ¬ NegligentAbusePenaltyDutyByCanon1378p2 (negligent1378OfficeForBatch008 true true false) :=
  fun h => Bool.noConfusion h.2.1

def negligent1378PenaltyForBatch008 (kind : ExpiatoryPenaltyKindByCanon1336)
    (just imposed : Bool) : NegligentAbusePenaltyResponseByCanon1378p2 where
  facts := negligent1378OfficeForBatch008 true false true
  proposedPenalty := ⟨"penalty"⟩
  descriptor := ⟨kind,.fixedTerm⟩
  reviewedApplicableJustPenalty := fun p d a e k =>
    just = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct" ∧ e.key = "penalty" ∧ k.kind = kind
  actualSelectedPenaltyImposed := fun p d e k =>
    imposed = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "penalty" ∧ k.kind = kind

example : NegligentAbusePenaltyDutyFulfilledByCanon1378p2
    (negligent1378PenaltyForBatch008 .depriveOfficeOrFunction true true) := by
  refine ⟨⟨⟨⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,?_⟩,⟨rfl,rfl,rfl⟩⟩,
    by decide,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  exact Or.inl ⟨.physical ⟨"victim"⟩,⟨"harm"⟩,by decide,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ NegligentAbusePenaltyRouteByCanon1378p2
    (negligent1378PenaltyForBatch008 .dismissFromClericalState true true) := fun h => h.2.1 rfl

example : ¬ NegligentAbusePenaltyRouteByCanon1378p2
    (negligent1378PenaltyForBatch008 .ecclesiasticalFine false true) := fun h => Bool.noConfusion h.2.2.1

example : ¬ NegligentAbusePenaltyDutyFulfilledByCanon1378p2
    (negligent1378PenaltyForBatch008 .ecclesiasticalFine true false) := fun h => Bool.noConfusion h.2.1

example : OutstandingNegligentAbuseRepairObligationByCanon1378p2
    (negligent1378OfficeForBatch008 true false true) (.physical ⟨"victim"⟩) ⟨"harm"⟩ :=
  ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,id⟩

example : ¬ NegligentAbuseRepairObligationByCanon1378p2
    (negligent1378OfficeForBatch008 false true true) (.physical ⟨"victim"⟩) ⟨"harm"⟩ :=
  fun h => Bool.noConfusion h.1.1

-- Original c1378 §2 n.1: actual liturgical attempt by someone not
-- promoted to priestly order; clerical status remains a distinct heading fact.
def original1378EucharistFactsForBatch008 :=
  (original1378EucharistForBatch008 true false true false true false false).facts

example : OriginalNonpriestEucharisticAttemptByCanon1378p2i1 original1378EucharistFactsForBatch008 :=
  ⟨⟨rfl,rfl⟩,id,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : OriginalPenaltyByCanon1378 original1378EucharistFactsForBatch008 .p2Offense :=
  canon1378p2i1_1983_nonpriest_eucharistic_attempt_is_listed_offense _
    ⟨⟨rfl,rfl⟩,id,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ OriginalNonpriestEucharisticAttemptByCanon1378p2i1
    { original1378EucharistFactsForBatch008 with reviewedNotPromotedToPriestlyOrder := fun _ _ => False } :=
  fun h => h.1

example : ¬ OriginalNonpriestEucharisticAttemptByCanon1378p2i1
    { original1378EucharistFactsForBatch008 with knownPromotedToPriestlyOrder := fun _ _ => True } :=
  canon1378p2i1_1983_actual_priesthood_excludes_nonpriest_attempt_route _ True.intro

example : ¬ OriginalNonpriestEucharisticAttemptByCanon1378p2i1
    { original1378EucharistFactsForBatch008 with actualLiturgicalActOfEucharisticSacrificeAttempt := fun _ _ _ => False } :=
  fun h => h.2.2

example : ¬ OriginalNonpriestEucharisticAttemptByCanon1378p2i1
    { original1378EucharistFactsForBatch008 with delict := ⟨"other-delict"⟩ } := by
  intro h
  exact (by decide : ("other-delict" : String) ≠ "delict") h.2.2.2.2.2.1

example : ¬ OriginalNonpriestEucharisticAttemptByCanon1378p2i1
    { original1378EucharistFactsForBatch008 with
      actIdentity := ⟨"preparation"⟩
      reviewedNotPromotedToPriestlyOrder := fun _ _ => True } := by
  intro h
  exact (by decide : ("preparation" : String) ≠ "conduct") h.2.2.2.2.2.2

example : ¬ OriginalNonpriestEucharisticAttemptByCanon1378p2i1
    (original1378AutomaticForBatch008 .hearsSacramentalConfession true false true false true false false).facts := by
  intro h
  cases h.2.2.2.1

-- Historical c1378 §2 n.2: actual attempted absolution or hearing,
-- incapacity for the same penitent, and exclusion of known §1 case.
def original1378PenanceForBatch008 (kind : OriginalSacramentalActByCanon1378) (actual : Bool) :=
  (original1378AutomaticForBatch008 kind actual false true false true false false).facts

example : OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2
    (original1378PenanceForBatch008 .attemptsSacramentalAbsolution true) :=
  ⟨⟨⟨rfl,rfl,rfl,rfl⟩,id⟩,⟨⟨rfl,rfl,rfl,rfl⟩,fun _ => id⟩,Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

example : OriginalPenaltyByCanon1378
    (original1378PenanceForBatch008 .hearsSacramentalConfession true) .p2Offense :=
  canon1378p2i2_1983_incapacity_and_actual_conduct_outside_p1_is_listed_offense _
    ⟨⟨⟨rfl,rfl,rfl,rfl⟩,id⟩,⟨⟨rfl,rfl,rfl,rfl⟩,fun _ => id⟩,Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2
    (original1378PenanceForBatch008 .hearsSacramentalConfession false) := by
  intro h
  exact h.2.2.elim (fun attempt => Bool.noConfusion attempt.1) (fun hearing => Bool.noConfusion hearing.1)

example : ¬ OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2
    { original1378PenanceForBatch008 .attemptsSacramentalAbsolution true with reviewedUnableValidlyToAbsolve := fun _ _ _ _ => False } :=
  fun h => h.2.1.1

example : ¬ OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2
    { original1378PenanceForBatch008 .hearsSacramentalConfession true with reviewedOutsideCanon1378p1 := fun _ _ _ _ => False } :=
  fun h => h.1.1

example : ¬ OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2
    { original1378PenanceForBatch008 .attemptsSacramentalAbsolution true with knownCanon1378p1Case := fun _ _ _ _ => True } :=
  canon1378p2i2_1983_known_p1_case_excludes_incapacity_offense _ True.intro

example : ¬ OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2
    { original1378PenanceForBatch008 .attemptsSacramentalAbsolution true with
      reviewedValidCapacityGround := fun _ _ _ _ ground => ground = .dangerOfDeathByCanon976 } :=
  canon1378p2i2_1983_same_case_reviewed_capacity_excludes_offense _ .dangerOfDeathByCanon976 rfl

example : ¬ OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2
    { original1378PenanceForBatch008 .hearsSacramentalConfession true with
      reviewedValidCapacityGround := fun _ _ _ _ ground => ground = .suppliedFacultyByCanon144 } :=
  canon1378p2i2_1983_same_case_reviewed_capacity_excludes_offense _ .suppliedFacultyByCanon144 rfl

example : OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2
    { original1378PenanceForBatch008 .attemptsSacramentalAbsolution true with
      reviewedValidCapacityGround := fun _ _ _ q _ => q.key = "other-penitent" } := by
  refine ⟨⟨⟨rfl,rfl,rfl,rfl⟩,id⟩,⟨⟨rfl,rfl,rfl,rfl⟩,?_⟩,Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  exact fun _ => (by decide : ("penitent" : String) ≠ "other-penitent")

example : ¬ OriginalAbsolutionOrConfessionOffenseByCanon1378p2i2
    { original1378PenanceForBatch008 .hearsSacramentalConfession true with penitent := ⟨"other-penitent"⟩ } := by
  intro h
  exact (by decide : ("other-penitent" : String) ≠ "penitent") h.1.1.2.2.2

example : ¬ OriginalActualAbsolutionAttemptByCanon1378p2i2
    (original1378PenanceForBatch008 .hearsSacramentalConfession true) := by
  intro h
  cases h.2.1

-- Original c1378 §3: permission for a genuinely additional,
-- gravity-selected sanction on a §2 case; actual imposition stays separate.
def original1378AdditionalForBatch008 (kind : OriginalAdditionalPenaltyKindByCanon1378p3)
    (absoluteGravity reviewed imposed : Bool) : OriginalAdditionalPenaltyCaseByCanon1378p3 where
  facts := original1378EucharistFactsForBatch008
  originalAutomaticPenalty := ⟨"baseline"⟩
  proposedAdditionalPenalty := ⟨"additional"⟩
  kind := kind
  selectionReview := {
    offender := ⟨"offender"⟩, delict := ⟨"delict"⟩, selectedPenalty := ⟨"additional"⟩
    qualifiedCompetentJudge := True, determination := .indeterminateNoOtherLawProvidingOtherwise
    selectedKind := OriginalAdditionalPenaltyClassByCanon1378p3 kind, selectedGraverPenalty := False
    selectedPerpetualPenalty := False, gravityReviewedOffender := ⟨"offender"⟩
    gravityReviewedDelict := ⟨"delict"⟩, gravityReviewedPenalty := ⟨"additional"⟩
    gravityWhollyRequiresSelectedPenalty := absoluteGravity = true }
  censureReview := none
  reviewedOtherLawSelection := fun _ _ _ _ => False
  reviewedApplicableAdditionAccordingToDelictGravity := fun p d a e _ =>
    reviewed = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "conduct" ∧ e.key = "additional"
  actualSelectedAdditionalPenaltyImposed := fun p d e _ =>
    imposed = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "additional"

def original1378AdditionalExpiatoryForBatch008 (reviewed imposed : Bool) :=
  original1378AdditionalForBatch008 (.expiatory ⟨some .prohibitionOfExercise,false,.fixedTerm,true⟩)
    false reviewed imposed

def original1378AdditionalWarningForBatch008 (warned : Bool) : PassiveBriberyCensureReviewByCanon1377p1 where
  penalty := ⟨"additional"⟩
  warning := {
    offender := ⟨"offender"⟩, delict := ⟨"delict"⟩, warnedOffender := ⟨"offender"⟩, warnedDelict := ⟨"delict"⟩
    warningCount := 1, warnedToWithdrawFromContumacy := warned = true, qualifyingWarningAt := 10
    allowedRepentanceUntil := 11, impositionAt := 12, allottedTimeAdequateForRepentance := True }
  contumacy := {
    offender := ⟨"offender"⟩, delict := ⟨"delict"⟩, trulyRepentedOf := fun _ _ => False
    adequatelyRepairedHarmOf := fun _ _ => False, adequatelyRepairedScandalOf := fun _ _ => False
    seriouslyPromisedAdequateRepairOfHarmAndScandal := fun _ _ => False }
  reviewedContinuedContumacy := True

def original1378AdditionalExcommunicationForBatch008 (absoluteGravity warned : Bool) : OriginalAdditionalPenaltyCaseByCanon1378p3 :=
  { original1378AdditionalForBatch008 (.censure .excommunication) absoluteGravity true false with
    censureReview := some (original1378AdditionalWarningForBatch008 warned) }

example : OriginalAdditionalPenaltyPermittedByCanon1378p3 (original1378AdditionalExpiatoryForBatch008 true false) := by
  refine ⟨.eucharistCase ⟨⟨rfl,rfl⟩,id,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,by decide,?_,?_,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  · simp [OriginalAdditionalPenaltySelectionByCanon1378p3, OriginalIndeterminateSelectionScreenByCanon1349,
      OriginalAdditionalPenaltyClassByCanon1378p3, original1378AdditionalExpiatoryForBatch008, original1378AdditionalForBatch008,
      original1378EucharistFactsForBatch008, original1378EucharistForBatch008, original1378AutomaticForBatch008]
  · simp [OriginalAdditionalPenaltyKindConditionByCanon1378p3, OriginalExpiatoryPenaltyMayAffectOffenderByCanon1336p1,
      OriginalExpiatorySourcePermittedByCanon1336p1, original1378AdditionalExpiatoryForBatch008, original1378AdditionalForBatch008]

example : ¬ OriginalAdditionalPenaltyActuallyImposedByCanon1378p3 (original1378AdditionalExpiatoryForBatch008 true false) :=
  fun h => Bool.noConfusion h.2.1

example : OriginalAdditionalPenaltyPermittedByCanon1378p3
    (original1378AdditionalExcommunicationForBatch008 true true) := by
  refine ⟨.eucharistCase ⟨⟨rfl,rfl⟩,id,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,by decide,?_,?_,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  · simp [OriginalAdditionalPenaltySelectionByCanon1378p3, OriginalIndeterminateSelectionScreenByCanon1349,
      OriginalAbsoluteGravityReviewByCanon1349, AbsoluteGravityReviewByCanon1349, OriginalAdditionalPenaltyClassByCanon1378p3,
      original1378AdditionalExcommunicationForBatch008, original1378AdditionalForBatch008,
      original1378EucharistFactsForBatch008, original1378EucharistForBatch008, original1378AutomaticForBatch008]
  · refine ⟨original1378AdditionalWarningForBatch008 true,rfl,rfl,rfl,rfl,?_,rfl,rfl,True.intro,?_⟩
    · simp [CensureValidityRequirementByCanon1347, original1378AdditionalWarningForBatch008]
    · simp [ContumacyDepartedByCanon1347p2, original1378AdditionalWarningForBatch008]

example : ¬ OriginalAdditionalPenaltySelectionByCanon1378p3
    (original1378AdditionalExcommunicationForBatch008 false true) := by
  simp [OriginalAdditionalPenaltySelectionByCanon1378p3, OriginalIndeterminateSelectionScreenByCanon1349,
    OriginalAbsoluteGravityReviewByCanon1349, AbsoluteGravityReviewByCanon1349, OriginalAdditionalPenaltyClassByCanon1378p3,
    original1378AdditionalExcommunicationForBatch008, original1378AdditionalForBatch008]

example : ¬ OriginalAdditionalPenaltyKindConditionByCanon1378p3
    (original1378AdditionalExcommunicationForBatch008 true false) := by
  intro h
  obtain ⟨r,eqReview,_,_,_,warning,_,_,_,_⟩ := h
  have eq : r = original1378AdditionalWarningForBatch008 false := Option.some.inj eqReview.symm
  rw [eq] at warning
  exact Bool.noConfusion warning.2.2.2.1

example : ¬ OriginalAdditionalPenaltyPermittedByCanon1378p3
    (original1378AdditionalExpiatoryForBatch008 false true) := fun h => Bool.noConfusion h.2.2.2.2.1

example : ¬ OriginalAdditionalPenaltyPermittedByCanon1378p3
    { original1378AdditionalExpiatoryForBatch008 true true with originalAutomaticPenalty := ⟨"additional"⟩ } :=
  fun h => h.2.1 rfl

example : ¬ OriginalAdditionalPenaltySelectionByCanon1378p3
    { original1378AdditionalExpiatoryForBatch008 true true with proposedAdditionalPenalty := ⟨"other-penalty"⟩ } := by
  intro h
  exact (by decide : ("additional" : String) ≠ "other-penalty") (congrArg (fun e => e.key) h.2.2.1)

example : ¬ OriginalAdditionalPenaltyPermittedByCanon1378p3
    { original1378AdditionalExpiatoryForBatch008 true true with
      facts := (original1378EucharistForBatch008 false false true false true false false).facts } := by
  intro h
  cases h.1 with
  | eucharistCase attempt => exact Bool.noConfusion attempt.2.2.1
  | absolutionCase offense =>
    exact offense.2.2.elim (fun attempt => Bool.noConfusion attempt.1) (fun hearing => Bool.noConfusion hearing.1)

example : ¬ OriginalAdditionalPenaltyKindConditionByCanon1378p3
    (original1378AdditionalForBatch008 (.expiatory ⟨none,false,.fixedTerm,true⟩) true true true) := by
  simp [OriginalAdditionalPenaltyKindConditionByCanon1378p3, OriginalExpiatoryPenaltyMayAffectOffenderByCanon1336p1,
    OriginalExpiatorySourcePermittedByCanon1336p1, original1378AdditionalForBatch008]

-- Original c1379 is residual to original c1378; an actual
-- administering simulation and its mandatory just penalty are distinct.
def original1379SimulationForBatch008 (sacrament : CanonLaw.Sacrament)
    (simulated outside reviewed just imposed : Bool) : OriginalSacramentSimulationByCanon1379 where
  offender := ⟨"offender"⟩
  delict := ⟨"delict"⟩
  simulationAct := ⟨"simulation"⟩
  sacrament := sacrament
  actualSimulationAsPersonAdministering := fun p d a s =>
    simulated = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "simulation" ∧ s = sacrament
  reviewedOutsideOriginalCanon1378 := fun p d a =>
    outside = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "simulation"
  knownOriginalCanon1378Case := fun _ _ _ _ => False
  reviewedGeneralPenaltyConditions := fun p d => reviewed = true ∧ p.key = "offender" ∧ d.key = "delict"
  reviewedApplicableJustPenalty := fun p d a e =>
    just = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "simulation" ∧ e.key = "penalty"
  actualSelectedPenaltyImposed := fun p d e => imposed = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "penalty"

example : OriginalJustPenaltyDutyByCanon1379 (original1379SimulationForBatch008 .baptism true true true true false) :=
  ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,fun _ => id⟩,⟨rfl,rfl,rfl⟩⟩

example : OriginalJustPenaltyDutyFulfilledByCanon1379
    (original1379SimulationForBatch008 .confirmation true true true true true) :=
  ⟨⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,fun _ => id⟩,⟨rfl,rfl,rfl⟩⟩,
    ⟨⟨"penalty"⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩

example : ¬ OriginalResidualSacramentSimulationByCanon1379
    (original1379SimulationForBatch008 .baptism false true true true true) := fun h => Bool.noConfusion h.1.1

example : ¬ OriginalResidualSacramentSimulationByCanon1379
    (original1379SimulationForBatch008 .baptism true false true true true) := fun h => Bool.noConfusion h.2.1.1

example : ¬ OriginalResidualSacramentSimulationByCanon1379
    { original1379SimulationForBatch008 .eucharist true true true true true with
      knownOriginalCanon1378Case := fun p d a k =>
        p.key = "offender" ∧ d.key = "delict" ∧ a.key = "simulation" ∧ k = .nonpriestEucharisticAttempt } :=
  canon1379_1983_known_same_canon1378_case_excludes_residual_route _ .nonpriestEucharisticAttempt ⟨rfl,rfl,rfl,rfl⟩

example : OriginalResidualSacramentSimulationByCanon1379
    { original1379SimulationForBatch008 .baptism true true true true true with
      knownOriginalCanon1378Case := fun _ _ a _ => a.key = "other-act" } :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,fun _ => (by decide : ("simulation" : String) ≠ "other-act")⟩

example : ¬ OriginalResidualSacramentSimulationByCanon1379
    { original1379SimulationForBatch008 .baptism true true true true true with sacrament := .confirmation } := by
  intro h
  cases h.1.2.2.2.2

example : ¬ OriginalJustPenaltyDutyByCanon1379 (original1379SimulationForBatch008 .baptism true true false true true) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ OriginalJustPenaltyDutyFulfilledByCanon1379
    (original1379SimulationForBatch008 .baptism true true true true false) := by
  intro h
  obtain ⟨penalty, _,imposed⟩ := h.2
  exact Bool.noConfusion imposed.1

example : ¬ OriginalJustPenaltyDutyFulfilledByCanon1379
    { original1379SimulationForBatch008 .baptism true true true true true with
      actualSelectedPenaltyImposed := fun _ _ e => e.key = "unreviewed" } := by
  intro h
  obtain ⟨penalty,reviewed,imposed⟩ := h.2
  exact (by decide : ("penalty" : String) ≠ "unreviewed") (reviewed.2.2.2.2.symm.trans imposed)

-- Revised c1379 §1 heading: source-bounded cumulative and
-- status-specific readings on the same act, with no default.
def revised1379HeadingForBatch008 (conduct : RevisedListedSacramentalConductByCanon1379p1)
    (reading : Option RevisedCensureReadingByCanon1379p1)
    (actual noncleric cleric interdict suspension exemption mitigation : Bool) : RevisedAutomaticCensureCaseByCanon1379p1 where
  offender := ⟨"offender"⟩
  delict := ⟨"delict"⟩
  act := ⟨"act"⟩
  conduct := conduct
  reading := reading
  reviewedActualListedOffense := fun p d a c => actual = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act" ∧ c = conduct
  reviewedClericAtConduct := fun p a => cleric = true ∧ p.key = "offender" ∧ a.key = "act"
  reviewedNonclericAtConduct := fun p a => noncleric = true ∧ p.key = "offender" ∧ a.key = "act"
  reviewedRevisedAutomaticIncurrenceConditions := fun p d a k =>
    p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act" ∧
      match k with
      | .interdict => interdict = true
      | .suspension => suspension = true
  knownRevisedCanon1323Exemption := fun p d => exemption = true ∧ p.key = "offender" ∧ d.key = "delict"
  knownRevisedCanon1324p3Exclusion := fun p d => mitigation = true ∧ p.key = "offender" ∧ d.key = "delict"

def revised1379ClericForBatch008 (reading : Option RevisedCensureReadingByCanon1379p1) :=
  revised1379HeadingForBatch008 .nonpriestEucharisticAttempt reading true false true true true false false

example : RevisedAutomaticCensureRouteByCanon1379p1 (revised1379ClericForBatch008 (some .cumulativeForCleric)) .interdict ∧
    RevisedAutomaticCensureRouteByCanon1379p1 (revised1379ClericForBatch008 (some .cumulativeForCleric)) .suspension :=
  canon1379p1_2021_cumulative_reading_supports_both_reviewed_clerical_censures _ rfl
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,fun h => Bool.noConfusion h.1⟩
    ⟨rfl,rfl,rfl⟩ (fun h => Bool.noConfusion h.1) ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩

example : RevisedAutomaticCensureRouteByCanon1379p1 (revised1379ClericForBatch008 (some .statusSpecific)) .suspension :=
  canon1379p1_2021_status_specific_reading_supports_reviewed_censure _ .suspension rfl
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,fun h => Bool.noConfusion h.1⟩
    ⟨⟨rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩ ⟨rfl,rfl,rfl,rfl⟩

example : ¬ RevisedAutomaticCensureRouteByCanon1379p1 (revised1379ClericForBatch008 (some .statusSpecific)) .interdict :=
  canon1379p1_2021_status_specific_reading_excludes_clerical_interdict _ rfl ⟨rfl,rfl,rfl⟩

example : ¬ RevisedAutomaticCensureRouteByCanon1379p1 (revised1379ClericForBatch008 none) .interdict :=
  canon1379p1_2021_no_reviewed_reading_no_automatic_censure_route _ rfl .interdict

example : ¬ RevisedAutomaticCensureRouteByCanon1379p1 (revised1379ClericForBatch008 none) .suspension :=
  canon1379p1_2021_no_reviewed_reading_no_automatic_censure_route _ rfl .suspension

example : RevisedAutomaticCensureRouteByCanon1379p1
    (revised1379HeadingForBatch008 .attemptedIncapableAbsolution (some .statusSpecific)
      true true false true true false false) .interdict :=
  ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,fun h => Bool.noConfusion h.1⟩,
    ⟨rfl,rfl,rfl,rfl⟩,.statusSpecific,rfl,⟨rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩

example : RevisedAutomaticCensureRouteByCanon1379p1
    (revised1379HeadingForBatch008 .incapableConfessionHearing (some .cumulativeForCleric)
      true true false true true false false) .interdict :=
  ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,fun h => Bool.noConfusion h.1⟩,
    ⟨rfl,rfl,rfl,rfl⟩,.cumulativeForCleric,rfl,True.intro⟩

example : ¬ RevisedAutomaticCensureRouteByCanon1379p1
    (revised1379HeadingForBatch008 .incapableConfessionHearing (some .cumulativeForCleric)
      true true false true true false false) .suspension := by
  intro h
  obtain ⟨reading,_,status⟩ := h.2.2
  exact Bool.noConfusion status.1.1

example : ¬ RevisedAutomaticCensureRouteByCanon1379p1
    (revised1379HeadingForBatch008 .nonpriestEucharisticAttempt (some .cumulativeForCleric)
      true false true true false false false) .suspension :=
  fun h => Bool.noConfusion h.2.1.2.2.2

example : ¬ RevisedAutomaticCensureRouteByCanon1379p1
    (revised1379HeadingForBatch008 .nonpriestEucharisticAttempt (some .statusSpecific)
      true false false true true false false) .interdict := by
  intro h
  obtain ⟨reading,same,status⟩ := h.2.2
  have eq : reading = .statusSpecific := (Option.some.inj same).symm
  rw [eq] at status
  exact Bool.noConfusion status.1.1

example : ¬ RevisedAutomaticCensureRouteByCanon1379p1
    (revised1379HeadingForBatch008 .nonpriestEucharisticAttempt (some .cumulativeForCleric)
      true true true true true false false) .suspension := by
  intro h
  obtain ⟨reading,_,status⟩ := h.2.2
  exact status.2 ⟨rfl,rfl,rfl⟩

example : ¬ RevisedAutomaticCensureRouteByCanon1379p1
    (revised1379HeadingForBatch008 .incapableConfessionHearing (some .statusSpecific)
      true true false true false true false) .interdict :=
  fun h => h.1.2.1 ⟨rfl,rfl,rfl⟩

example : ¬ RevisedAutomaticCensureRouteByCanon1379p1
    (revised1379HeadingForBatch008 .attemptedIncapableAbsolution (some .cumulativeForCleric)
      true false true true true false true) .suspension :=
  fun h => h.1.2.2 ⟨rfl,rfl,rfl⟩

example : ¬ RevisedAutomaticCensureRouteByCanon1379p1
    (revised1379HeadingForBatch008 .attemptedIncapableAbsolution (some .cumulativeForCleric)
      false false true true true false false) .suspension :=
  fun h => Bool.noConfusion h.1.1.1

example : ¬ RevisedAutomaticCensureRouteByCanon1379p1
    { revised1379ClericForBatch008 (some .cumulativeForCleric) with act := ⟨"other-act"⟩ } .interdict := by
  intro h
  exact (by decide : ("other-act" : String) ≠ "act") h.1.1.2.2.2.1

def revised1379EucharistForBatch008 (notPromoted promoted attempt : Bool) : RevisedNonpriestEucharisticAttemptByCanon1379p1i1 where
  offender := ⟨"offender"⟩
  delict := ⟨"delict"⟩
  act := ⟨"act"⟩
  reviewedNotPromotedToPriestlyOrder := fun p a => notPromoted = true ∧ p.key = "offender" ∧ a.key = "act"
  knownPromotedToPriestlyOrder := fun p a => promoted = true ∧ p.key = "offender" ∧ a.key = "act"
  actualLiturgicalEucharisticSacrificeAttempt := fun p d a => attempt = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act"

example : RevisedEucharisticAttemptByCanon1379p1i1 (revised1379EucharistForBatch008 true false true) :=
  ⟨⟨rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,⟨rfl,rfl,rfl,rfl⟩⟩

example : ¬ RevisedEucharisticAttemptByCanon1379p1i1 (revised1379EucharistForBatch008 true true true) :=
  canon1379p1i1_2021_established_priesthood_excludes_nonpriest_attempt _ ⟨rfl,rfl,rfl⟩

example : ¬ RevisedEucharisticAttemptByCanon1379p1i1 (revised1379EucharistForBatch008 false false true) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ RevisedEucharisticAttemptByCanon1379p1i1 (revised1379EucharistForBatch008 true false false) :=
  fun h => Bool.noConfusion h.2.2.1

example : ¬ RevisedEucharisticAttemptByCanon1379p1i1
    { revised1379EucharistForBatch008 true false true with act := ⟨"preparation"⟩ } := by
  simp [RevisedEucharisticAttemptByCanon1379p1i1,revised1379EucharistForBatch008]

example : RevisedEucharisticAttemptCensureRouteByCanon1379p1i1
    (revised1379EucharistForBatch008 true false true)
    (revised1379ClericForBatch008 (some .statusSpecific)) .suspension := by
  refine ⟨rfl,rfl,rfl,rfl,⟨⟨rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,⟨rfl,rfl,rfl,rfl⟩⟩,?_⟩
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,fun h => Bool.noConfusion h.1⟩,
    ⟨rfl,rfl,rfl,rfl⟩,.statusSpecific,rfl,⟨rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩

example : ¬ RevisedEucharisticAttemptCensureRouteByCanon1379p1i1
    (revised1379EucharistForBatch008 true false true)
    (revised1379ClericForBatch008 none) .suspension :=
  fun h => canon1379p1_2021_no_reviewed_reading_no_automatic_censure_route _ rfl _ h.2.2.2.2.2

example : ¬ RevisedEucharisticAttemptCensureRouteByCanon1379p1i1
    (revised1379EucharistForBatch008 true false true)
    { revised1379ClericForBatch008 (some .cumulativeForCleric) with delict := ⟨"different-delict"⟩ } .interdict := by
  intro h
  exact (by decide : ("delict" : String) ≠ "different-delict") (congrArg (fun d => d.key) h.2.1)

def revised1379PenanceForBatch008 (attempt hearing outside specific incapable : Bool) :
    RevisedIncapablePenanceFactsByCanon1379p1i2 where
  offender := ⟨"offender"⟩
  delict := ⟨"delict"⟩
  act := ⟨"act"⟩
  penitent := ⟨"penitent"⟩
  actualAbsolutionAttempt := fun p d a q => attempt = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act" ∧ q.key = "penitent"
  actualSacramentalConfessionHeard := fun p d a q => hearing = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act" ∧ q.key = "penitent"
  reviewedUnableValidlyToAbsolve := fun p d a q => incapable = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act" ∧ q.key = "penitent"
  reviewedValidCapacityGround := fun _ _ _ _ _ => False
  reviewedOutsideCanon1384 := fun p d a q => outside = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act" ∧ q.key = "penitent"
  knownCanon1384Case := fun p d a q => specific = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act" ∧ q.key = "penitent"

example : RevisedIncapablePenanceOffenseByCanon1379p1i2 (revised1379PenanceForBatch008 true false true false true) .attemptedIncapableAbsolution :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,⟨rfl,rfl,rfl,rfl,rfl⟩,fun _ => id,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : RevisedIncapablePenanceOffenseByCanon1379p1i2 (revised1379PenanceForBatch008 false true true false true) .incapableConfessionHearing :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,⟨rfl,rfl,rfl,rfl,rfl⟩,fun _ => id,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ RevisedIncapablePenanceOffenseByCanon1379p1i2 (revised1379PenanceForBatch008 false true true false true) .attemptedIncapableAbsolution :=
  fun h => Bool.noConfusion h.2.2.2.2.1

example : ¬ RevisedIncapablePenanceOffenseByCanon1379p1i2 (revised1379PenanceForBatch008 true true true false true) .nonpriestEucharisticAttempt :=
  fun h => h.2.2.2.2

example : ¬ RevisedIncapablePenanceOffenseByCanon1379p1i2 (revised1379PenanceForBatch008 true true false false true) .incapableConfessionHearing :=
  fun h => Bool.noConfusion h.1.1

example : ¬ RevisedIncapablePenanceOffenseByCanon1379p1i2 (revised1379PenanceForBatch008 true true true true true) .incapableConfessionHearing :=
  canon1379p1i2_2021_known_canon1384_case_excludes_penance_route _ _ ⟨rfl,rfl,rfl,rfl,rfl⟩

example : ¬ RevisedIncapablePenanceOffenseByCanon1379p1i2 (revised1379PenanceForBatch008 true true true false false) .incapableConfessionHearing :=
  fun h => Bool.noConfusion h.2.2.1.1

example : ¬ RevisedIncapablePenanceOffenseByCanon1379p1i2
    { revised1379PenanceForBatch008 true false true false true with
      reviewedValidCapacityGround := fun _ _ _ _ g => g = .dangerOfDeathByCanon976 } .attemptedIncapableAbsolution :=
  canon1379p1i2_2021_same_case_reviewed_capacity_excludes_incapacity_offense _ _ .dangerOfDeathByCanon976 rfl

example : ¬ RevisedIncapablePenanceOffenseByCanon1379p1i2
    { revised1379PenanceForBatch008 false true true false true with
      reviewedValidCapacityGround := fun _ _ _ _ g => g = .suppliedFacultyByCanon144 } .incapableConfessionHearing :=
  canon1379p1i2_2021_same_case_reviewed_capacity_excludes_incapacity_offense _ _ .suppliedFacultyByCanon144 rfl

example : RevisedIncapablePenanceOffenseByCanon1379p1i2
    { revised1379PenanceForBatch008 false true true false true with
      reviewedValidCapacityGround := fun _ _ _ q _ => q.key = "other-penitent" } .incapableConfessionHearing :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,⟨rfl,rfl,rfl,rfl,rfl⟩,
    fun _ => (by decide : ("penitent" : String) ≠ "other-penitent"),⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : RevisedIncapablePenanceCensureRouteByCanon1379p1i2 (revised1379PenanceForBatch008 false true true false true)
    (revised1379HeadingForBatch008 .incapableConfessionHearing (some .statusSpecific)
      true true false true false false false) .interdict := by
  refine ⟨rfl,rfl,rfl,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,⟨rfl,rfl,rfl,rfl,rfl⟩,fun _ => id,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,?_⟩
  exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,fun h => Bool.noConfusion h.1⟩,
    ⟨rfl,rfl,rfl,rfl⟩,.statusSpecific,rfl,⟨rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩

example : ¬ RevisedIncapablePenanceCensureRouteByCanon1379p1i2 (revised1379PenanceForBatch008 false true true false true)
    (revised1379ClericForBatch008 (some .cumulativeForCleric)) .interdict :=
  fun h => h.2.2.2.1.2.2.2.2

def revised1379AdditionalForBatch008 (kind : RevisedAdditionalSacramentalPenaltyKindByCanon1379p2)
    (reviewed baseline imposed : Bool) : RevisedAdditionalSacramentalPenaltyCaseByCanon1379p2 where
  facts := revised1379ClericForBatch008 none
  proposedPenalty := ⟨"additional"⟩
  kind := kind
  selectionReview := {
    candidate := {
      offender := ⟨"offender"⟩, delict := ⟨"delict"⟩, selectedPenalty := ⟨"additional"⟩
      qualifiedCompetentJudge := True, determination := .indeterminateNoOtherLawProvidingOtherwise
      selectedKind := RevisedAdditionalSacramentalPenaltyClassByCanon1379p2 kind, selectedGraverPenalty := False
      selectedPerpetualPenalty := False
      gravityReviewedOffender := ⟨"offender"⟩, gravityReviewedDelict := ⟨"delict"⟩, gravityReviewedPenalty := ⟨"additional"⟩
      gravityWhollyRequiresSelectedPenalty := False }
    proportionalityReviewedOffender := ⟨"offender"⟩, proportionalityReviewedDelict := ⟨"delict"⟩
    proportionalityReviewedPenalty := ⟨"additional"⟩, proportionateToScandalCaused := True
    proportionateToGravityOfHarmCaused := True }
  censureReview := none
  reviewedSeparateAdditionalSanction := fun p d e => p.key = "offender" ∧ d.key = "delict" ∧ e.key = "additional"
  knownBaselineAutomaticSanction := fun p d e => baseline = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "additional"
  reviewedOtherLawSelection := fun _ _ _ _ => False
  reviewedApplicableAdditionAccordingToDelictGravity := fun p d a e _ =>
    reviewed = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act" ∧ e.key = "additional"
  actualSelectedAdditionalPenaltyImposed := fun p d e _ =>
    imposed = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "additional"

def revised1379AdditionalFineForBatch008 (reviewed baseline imposed : Bool) :=
  revised1379AdditionalForBatch008 (.expiatory ⟨.ecclesiasticalFine,.fixedTerm⟩) reviewed baseline imposed

example : Canon1379p2AdditionalPenaltyRoute (revised1379AdditionalFineForBatch008 true false false) := by
  simp [Canon1379p2AdditionalPenaltyRoute, RevisedAdditionalSacramentalPenaltySelectionByCanon1379p2,
    RevisedAdditionalSacramentalPenaltyKindConditionByCanon1379p2, RevisedIndeterminateSelectionScreenByCanon1349,
    RevisedProportionalityReviewByCanon1349, revised1379AdditionalFineForBatch008, revised1379AdditionalForBatch008,
    revised1379ClericForBatch008, revised1379HeadingForBatch008]

example : ¬ RevisedAdditionalSacramentalPenaltyActuallyImposedByCanon1379p2 (revised1379AdditionalFineForBatch008 true false false) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ Canon1379p2AdditionalPenaltyRoute (revised1379AdditionalFineForBatch008 true true true) :=
  fun h => h.2.2.1 ⟨rfl,rfl,rfl,rfl⟩

example : ¬ Canon1379p2AdditionalPenaltyRoute (revised1379AdditionalFineForBatch008 false false true) :=
  fun h => Bool.noConfusion h.2.2.2.2.2.1

example : ¬ Canon1379p2AdditionalPenaltyRoute
    { revised1379AdditionalFineForBatch008 true false true with
      facts := revised1379HeadingForBatch008 .nonpriestEucharisticAttempt none false false true false false false false } :=
  fun h => Bool.noConfusion h.1.1

example : ¬ RevisedAdditionalSacramentalPenaltyKindConditionByCanon1379p2
    (revised1379AdditionalForBatch008 (.censure .excommunication) true false true) := by
  simp [RevisedAdditionalSacramentalPenaltyKindConditionByCanon1379p2,revised1379AdditionalForBatch008]

example : Canon1379p2AdditionalPenaltyRoute
    { revised1379AdditionalForBatch008 (.censure .excommunication) true false false with
      censureReview := some (original1378AdditionalWarningForBatch008 true) } := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1,?_,?_,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  · simp [RevisedAdditionalSacramentalPenaltySelectionByCanon1379p2, RevisedIndeterminateSelectionScreenByCanon1349,
      RevisedProportionalityReviewByCanon1349, revised1379AdditionalForBatch008, revised1379ClericForBatch008, revised1379HeadingForBatch008]
  · refine ⟨original1378AdditionalWarningForBatch008 true,rfl,rfl,rfl,rfl,?_,rfl,rfl,True.intro,?_⟩
    · simp [CensureValidityRequirementByCanon1347,original1378AdditionalWarningForBatch008]
    · simp [ContumacyDepartedByCanon1347p2,original1378AdditionalWarningForBatch008]

example : ¬ RevisedAdditionalSacramentalPenaltySelectionByCanon1379p2
    { revised1379AdditionalFineForBatch008 true false true with proposedPenalty := ⟨"other-penalty"⟩ } := by
  intro h
  exact (by decide : ("additional" : String) ≠ "other-penalty") (congrArg (fun e => e.key) h.2.2.1)

def attemptedOrdination1379ForBatch008 (order : SacredOrderDegreeByCanon1379p3)
    (woman confer receive giverReview recipientReview giverExempt recipientMitigating imposed : Bool) : AttemptedOrdinationCaseByCanon1379p3 where
  conferrer := ⟨"conferrer"⟩
  recipient := ⟨"recipient"⟩
  conferrerDelict := ⟨"conferrer-delict"⟩
  recipientDelict := ⟨"recipient-delict"⟩
  act := ⟨"act"⟩
  order := order
  reviewedRecipientIsWoman := fun p a => woman = true ∧ p.key = "recipient" ∧ a.key = "act"
  actualAttemptToConferOrder := fun p d a r o => confer = true ∧ p.key = "conferrer" ∧ d.key = "conferrer-delict" ∧ a.key = "act" ∧ r.key = "recipient" ∧ o = order
  actualAttemptToReceiveOrder := fun p d a r o => receive = true ∧ p.key = "recipient" ∧ d.key = "recipient-delict" ∧ a.key = "act" ∧ r.key = "conferrer" ∧ o = order
  reviewedAutomaticIncurrenceConditions := fun p d a => a.key = "act" ∧
    ((giverReview = true ∧ p.key = "conferrer" ∧ d.key = "conferrer-delict") ∨
     (recipientReview = true ∧ p.key = "recipient" ∧ d.key = "recipient-delict"))
  knownRevisedCanon1323Exemption := fun p d => giverExempt = true ∧ p.key = "conferrer" ∧ d.key = "conferrer-delict"
  knownRevisedCanon1324p3Exclusion := fun p d => recipientMitigating = true ∧ p.key = "recipient" ∧ d.key = "recipient-delict"
  reviewedOffenderCleric := fun p a => p.key = "conferrer" ∧ a.key = "act"
  knownOffenderNoncleric := fun p a => p.key = "recipient" ∧ a.key = "act"
  reviewedApplicableDismissal := fun p d a => p.key = "conferrer" ∧ d.key = "conferrer-delict" ∧ a.key = "act"
  actualDismissalImposed := fun p d a => imposed = true ∧ p.key = "conferrer" ∧ d.key = "conferrer-delict" ∧ a.key = "act"

example : ReservedLataeExcommunicationRouteByCanon1379p3
    (attemptedOrdination1379ForBatch008 .diaconate true true false true false false false false) .conferrer := by
  simp [ReservedLataeExcommunicationRouteByCanon1379p3, ReservedOrderOffenseByCanon1379p3,
    AttemptedOrdinationPartyIdentityByCanon1379p3,attemptedOrdination1379ForBatch008]

example : ReservedLataeExcommunicationRouteByCanon1379p3
    (attemptedOrdination1379ForBatch008 .episcopate true false true false true false false false) .recipient := by
  simp [ReservedLataeExcommunicationRouteByCanon1379p3, ReservedOrderOffenseByCanon1379p3,
    AttemptedOrdinationPartyIdentityByCanon1379p3,attemptedOrdination1379ForBatch008]

example : ¬ ReservedOrderOffenseByCanon1379p3
    (attemptedOrdination1379ForBatch008 .presbyterate false true true true true false false false) .conferrer :=
  fun h => Bool.noConfusion h.1.1

example : ¬ ReservedOrderOffenseByCanon1379p3
    (attemptedOrdination1379ForBatch008 .presbyterate true true false true true false false false) .recipient :=
  fun h => Bool.noConfusion h.2.1

example : ¬ ReservedLataeExcommunicationRouteByCanon1379p3
    (attemptedOrdination1379ForBatch008 .presbyterate true true true true false false false false) .recipient := by
  simp [ReservedLataeExcommunicationRouteByCanon1379p3, ReservedOrderOffenseByCanon1379p3,
    AttemptedOrdinationPartyIdentityByCanon1379p3,attemptedOrdination1379ForBatch008]

example : ¬ ReservedLataeExcommunicationRouteByCanon1379p3
    (attemptedOrdination1379ForBatch008 .presbyterate true true true true true true false false) .conferrer :=
  fun h => h.2.2.1 ⟨rfl,rfl,rfl⟩

example : ¬ ReservedLataeExcommunicationRouteByCanon1379p3
    (attemptedOrdination1379ForBatch008 .presbyterate true true true true true false true false) .recipient :=
  fun h => h.2.2.2 ⟨rfl,rfl,rfl⟩

example : AttemptedOrdinationDismissalPermittedByCanon1379p3
    (attemptedOrdination1379ForBatch008 .presbyterate true true true true true false false false) .conferrer := by
  simp [AttemptedOrdinationDismissalPermittedByCanon1379p3, ReservedOrderOffenseByCanon1379p3,
    AttemptedOrdinationPartyIdentityByCanon1379p3,attemptedOrdination1379ForBatch008]

example : ¬ AttemptedOrdinationDismissalPermittedByCanon1379p3
    (attemptedOrdination1379ForBatch008 .presbyterate true true true true true false false true) .recipient := by
  simp [AttemptedOrdinationDismissalPermittedByCanon1379p3, ReservedOrderOffenseByCanon1379p3,
    AttemptedOrdinationPartyIdentityByCanon1379p3,attemptedOrdination1379ForBatch008]

example : ¬ AttemptedOrdinationDismissalActuallyImposedByCanon1379p3
    (attemptedOrdination1379ForBatch008 .presbyterate true true true true true false false false) .conferrer :=
  fun h => Bool.noConfusion h.2.1

example : ¬ ReservedOrderOffenseByCanon1379p3
    { attemptedOrdination1379ForBatch008 .diaconate true true true true true false false false with order := .episcopate } .recipient := by
  intro h
  cases h.2.2.2.2.2.2

def prohibited1379ForBatch008 (actual deliberate prohibited exception reviewed : Bool) : ProhibitedRecipientAdministrationByCanon1379p4 where
  minister := ⟨"minister"⟩
  recipient := ⟨"recipient"⟩
  delict := ⟨"delict"⟩
  administration := ⟨"act"⟩
  sacrament := .penance
  actualSacramentAdministration := fun m d a p s => actual = true ∧ m.key = "minister" ∧ d.key = "delict" ∧ a.key = "act" ∧ p.key = "recipient" ∧ s = .penance
  actualDeliberateAdministrationKnowingProhibition := fun m d a p s => deliberate = true ∧ m.key = "minister" ∧ d.key = "delict" ∧ a.key = "act" ∧ p.key = "recipient" ∧ s = .penance
  reviewedEffectiveProhibitionOnReceipt := fun p a s => prohibited = true ∧ p.key = "recipient" ∧ a.key = "act" ∧ s = .penance
  knownApplicableException := fun m a p s => exception = true ∧ m.key = "minister" ∧ a.key = "act" ∧ p.key = "recipient" ∧ s = .penance
  reviewedGeneralPenaltyConditions := fun m d => reviewed = true ∧ m.key = "minister" ∧ d.key = "delict"

example : ProhibitedRecipientSuspensionDutyByCanon1379p4 (prohibited1379ForBatch008 true true true false true) := by
  simp [ProhibitedRecipientSuspensionDutyByCanon1379p4,DeliberateProhibitedRecipientOffenseByCanon1379p4,prohibited1379ForBatch008]

example : ¬ DeliberateProhibitedRecipientOffenseByCanon1379p4 (prohibited1379ForBatch008 false true true false true) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ DeliberateProhibitedRecipientOffenseByCanon1379p4 (prohibited1379ForBatch008 true false true false true) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ DeliberateProhibitedRecipientOffenseByCanon1379p4 (prohibited1379ForBatch008 true true false false true) :=
  fun h => Bool.noConfusion h.2.2.1.1

example : ¬ DeliberateProhibitedRecipientOffenseByCanon1379p4 (prohibited1379ForBatch008 true true true true true) :=
  fun h => h.2.2.2 ⟨rfl,rfl,rfl,rfl,rfl⟩

example : ¬ DeliberateProhibitedRecipientOffenseByCanon1379p4
    { prohibited1379ForBatch008 true true true false true with reviewedEffectiveProhibitionOnReceipt := fun p _ _ => p.key = "other-recipient" } := by
  simp [DeliberateProhibitedRecipientOffenseByCanon1379p4,prohibited1379ForBatch008]

def prohibited1379ResponseForBatch008 (kind : ExpiatoryPenaltyKindByCanon1336) (suspended added : Bool) : ProhibitedRecipientPenaltyResponseByCanon1379p4 where
  facts := prohibited1379ForBatch008 true true true false true
  suspension := ⟨"suspension"⟩
  additional := ⟨"additional"⟩
  additionalDescriptor := ⟨kind,.fixedTerm⟩
  reviewedApplicableSuspension := fun m d s => m.key = "minister" ∧ d.key = "delict" ∧ s.key = "suspension"
  actualSuspensionImposed := fun m d s => suspended = true ∧ m.key = "minister" ∧ d.key = "delict" ∧ s.key = "suspension"
  reviewedApplicableAdditionalPenalty := fun m d s a k =>
    m.key = "minister" ∧ d.key = "delict" ∧ s.key = "suspension" ∧ a.key = "additional" ∧ k.kind = kind
  actualAdditionalPenaltyImposedWithSuspension := fun m d s a k =>
    added = true ∧ m.key = "minister" ∧ d.key = "delict" ∧ s.key = "suspension" ∧ a.key = "additional" ∧ k.kind = kind

example : ProhibitedRecipientAdditionalPenaltyPermittedByCanon1379p4
    (prohibited1379ResponseForBatch008 .ecclesiasticalFine false false) := by
  simp [ProhibitedRecipientAdditionalPenaltyPermittedByCanon1379p4,ProhibitedRecipientSuspensionRouteByCanon1379p4,
    ProhibitedRecipientSuspensionDutyByCanon1379p4,DeliberateProhibitedRecipientOffenseByCanon1379p4,
    prohibited1379ResponseForBatch008,prohibited1379ForBatch008]

example : ProhibitedRecipientAdditionalPenaltyActuallyImposedByCanon1379p4
    (prohibited1379ResponseForBatch008 .prohibitResidence true true) := by
  simp [ProhibitedRecipientAdditionalPenaltyActuallyImposedByCanon1379p4,
    ProhibitedRecipientAdditionalPenaltyPermittedByCanon1379p4,ProhibitedRecipientSuspensionDutyFulfilledByCanon1379p4,
    ProhibitedRecipientSuspensionRouteByCanon1379p4,ProhibitedRecipientSuspensionDutyByCanon1379p4,
    DeliberateProhibitedRecipientOffenseByCanon1379p4,prohibited1379ResponseForBatch008,prohibited1379ForBatch008]

example : ¬ ProhibitedRecipientAdditionalPenaltyActuallyImposedByCanon1379p4
    (prohibited1379ResponseForBatch008 .ecclesiasticalFine false true) := fun h => Bool.noConfusion h.2.1.2.1

example : ¬ ProhibitedRecipientAdditionalPenaltyPermittedByCanon1379p4
    (prohibited1379ResponseForBatch008 .dismissFromClericalState true true) := fun h => h.2.2.1 rfl

example : ¬ ProhibitedRecipientAdditionalPenaltyPermittedByCanon1379p4
    { prohibited1379ResponseForBatch008 .ecclesiasticalFine true true with additional := ⟨"suspension"⟩ } :=
  fun h => h.2.1 rfl

def revised1379SimulationForBatch008 (actual outside reviewed imposed : Bool) : RevisedSacramentSimulationByCanon1379p5 where
  offender := ⟨"offender"⟩
  delict := ⟨"delict"⟩
  simulationAct := ⟨"act"⟩
  sacrament := .baptism
  actualSimulationAsPersonAdministering := fun p d a s =>
    actual = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act" ∧ s = .baptism
  reviewedOutsideListedCases := fun p d a => outside = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act"
  knownSpecificCase := fun _ _ _ _ => False
  reviewedGeneralPenaltyConditions := fun p d => reviewed = true ∧ p.key = "offender" ∧ d.key = "delict"
  reviewedApplicableJustPenalty := fun p d a e => p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act" ∧ e.key = "penalty"
  actualSelectedPenaltyImposed := fun p d e => imposed = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "penalty"

example : RevisedSimulationJustPenaltyDutyByCanon1379p5 (revised1379SimulationForBatch008 true true true false) :=
  ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,fun _ => id⟩,⟨rfl,rfl,rfl⟩⟩

example : RevisedSimulationJustPenaltyFulfilledByCanon1379p5 (revised1379SimulationForBatch008 true true true true) :=
  ⟨⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,fun _ => id⟩,⟨rfl,rfl,rfl⟩⟩,
    ⟨⟨"penalty"⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩

example : ¬ SimulatedSacramentOffenseByCanon1379p5 (revised1379SimulationForBatch008 false true true true) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ SimulatedSacramentOffenseByCanon1379p5 (revised1379SimulationForBatch008 true false true true) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ SimulatedSacramentOffenseByCanon1379p5
    { revised1379SimulationForBatch008 true true true true with knownSpecificCase := fun _ _ _ kind => kind = .accompliceAbsolution } :=
  canon1379p5_2021_known_specific_same_act_excludes_residual_simulation _ .accompliceAbsolution rfl

example : ¬ SimulatedSacramentOffenseByCanon1379p5
    { revised1379SimulationForBatch008 true true true true with knownSpecificCase := fun _ _ _ kind => kind = .prohibitedAdministration } :=
  canon1379p5_2021_known_specific_same_act_excludes_residual_simulation _ .prohibitedAdministration rfl

example : ¬ SimulatedSacramentOffenseByCanon1379p5
    { revised1379SimulationForBatch008 true true true true with knownSpecificCase := fun _ _ _ kind => kind = .eucharisticAttempt } :=
  canon1379p5_2021_known_specific_same_act_excludes_residual_simulation _ .eucharisticAttempt rfl

example : SimulatedSacramentOffenseByCanon1379p5
    { revised1379SimulationForBatch008 true true true true with knownSpecificCase := fun _ _ a _ => a.key = "other-act" } :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,fun _ => (by decide : ("act" : String) ≠ "other-act")⟩

example : ¬ RevisedSimulationJustPenaltyFulfilledByCanon1379p5 (revised1379SimulationForBatch008 true true true false) := by
  intro h
  obtain ⟨e,_,imposed⟩ := h.2
  exact Bool.noConfusion imposed.1

def simony1380FactsForBatch008 (role : SacramentalSimonyRole) (actual classified : Bool) : SacramentalSimonyFacts where
  offender := ⟨"person"⟩
  delict := ⟨"delict"⟩
  act := ⟨"act"⟩
  sacrament := .baptism
  role := role
  actualCelebrationOrReception := fun p a s r =>
    actual = true ∧ p.key = "person" ∧ a.key = "act" ∧ s = .baptism ∧ r = role
  reviewedActThroughSimony := fun p d a s r =>
    classified = true ∧ p.key = "person" ∧ d.key = "delict" ∧ a.key = "act" ∧ s = .baptism ∧ r = role

def originalSimony1380ForBatch008
    (role : SacramentalSimonyRole) (actual classified cleric imposed : Bool) : OriginalSimonyByCanon1380 where
  facts := simony1380FactsForBatch008 role actual classified
  reviewedGeneralPenaltyConditions := fun p d => p.key = "person" ∧ d.key = "delict"
  reviewedCleric := fun p => cleric = true ∧ p.key = "person"
  reviewedApplicableCensure := fun p d e _ => p.key = "person" ∧ d.key = "delict" ∧ e.key = "censure"
  actualCensureImposed := fun p d e k =>
    imposed = true ∧ p.key = "person" ∧ d.key = "delict" ∧ e.key = "censure" ∧ k = .interdict

example : OriginalInterdictOrSuspensionDutyByCanon1380
    (originalSimony1380ForBatch008 .celebrant true true false false) := by
  simp [OriginalInterdictOrSuspensionDutyByCanon1380,SimoniacalSacramentalConduct,
    originalSimony1380ForBatch008,simony1380FactsForBatch008]

example : OriginalSimonyCensureRouteByCanon1380
    (originalSimony1380ForBatch008 .recipient true true true false) ⟨"censure"⟩ .suspension := by
  simp [OriginalSimonyCensureRouteByCanon1380,OriginalInterdictOrSuspensionDutyByCanon1380,
    SimoniacalSacramentalConduct,originalSimony1380ForBatch008,simony1380FactsForBatch008]

example : OriginalSimonyCensureDutyFulfilledByCanon1380
    (originalSimony1380ForBatch008 .recipient true true false true) := by
  refine ⟨⟨"censure"⟩,.interdict,?_⟩
  simp [OriginalSimonyCensureRouteByCanon1380,OriginalInterdictOrSuspensionDutyByCanon1380,
    SimoniacalSacramentalConduct,originalSimony1380ForBatch008,simony1380FactsForBatch008]

example : ¬ OriginalInterdictOrSuspensionDutyByCanon1380
    (originalSimony1380ForBatch008 .recipient true false true true) := fun h => Bool.noConfusion h.1.2.1

example : ¬ OriginalInterdictOrSuspensionDutyByCanon1380
    (originalSimony1380ForBatch008 .celebrant false true true true) := fun h => Bool.noConfusion h.1.1.1

example : ¬ OriginalSimonyCensureRouteByCanon1380
    (originalSimony1380ForBatch008 .recipient true true false false) ⟨"censure"⟩ .suspension :=
  fun h => Bool.noConfusion (canon1380_1983_suspension_route_requires_reviewed_cleric _ _ h).1

example : ¬ OriginalSimonyCensureRouteByCanon1380
    (originalSimony1380ForBatch008 .celebrant true true true true) ⟨"censure"⟩ .excommunication := by
  intro h
  rcases h.2.1 with interdict | suspension
  · cases interdict
  · cases suspension.1

example : ¬ OriginalSimonyCensureDutyFulfilledByCanon1380
    (originalSimony1380ForBatch008 .recipient true true true false) := fun ⟨_,_,_,h⟩ => Bool.noConfusion h.1

example : ¬ SimoniacalSacramentalConduct
    { simony1380FactsForBatch008 .recipient true true with act := ⟨"other-act"⟩ } :=
  fun h => (by decide : ("other-act" : String) ≠ "act") h.1.2.2.1

def simony1380RevisedForBatch008 (role : SacramentalSimonyRole) (actual classified imposed : Bool) :
    SimonyPenaltyResponseByCanon1380 where
  facts := simony1380FactsForBatch008 role actual classified
  reviewedGeneralPenaltyConditions := fun p d => p.key = "person" ∧ d.key = "delict"
  reviewedApplicablePenalty := fun p d e _ => p.key = "person" ∧ d.key = "delict" ∧ e.key = "penalty"
  actualPenaltyImposed := fun p d e _ => imposed = true ∧ p.key = "person" ∧ d.key = "delict" ∧ e.key = "penalty"

example : RevisedSimonyPenaltyRouteByCanon1380
    (simony1380RevisedForBatch008 .celebrant true true false) ⟨"penalty"⟩ .interdict := by
  simp [RevisedSimonyPenaltyRouteByCanon1380,RevisedSimonyPenaltyClassByCanon1380,
    PunishmentRequiredByCanon1380,SimoniacalSacramentalConduct,simony1380RevisedForBatch008,simony1380FactsForBatch008]

example : RevisedSimonyPenaltyRouteByCanon1380
    (simony1380RevisedForBatch008 .recipient true true false) ⟨"penalty"⟩ .suspension := by
  simp [RevisedSimonyPenaltyRouteByCanon1380,RevisedSimonyPenaltyClassByCanon1380,
    PunishmentRequiredByCanon1380,SimoniacalSacramentalConduct,simony1380RevisedForBatch008,simony1380FactsForBatch008]

example : RevisedSimonyPenaltyRouteByCanon1380
    (simony1380RevisedForBatch008 .celebrant true true false) ⟨"penalty"⟩
    (.expiatory ⟨.ecclesiasticalFine,.fixedTerm⟩) := by
  simp [RevisedSimonyPenaltyRouteByCanon1380,RevisedSimonyPenaltyClassByCanon1380,
    PunishmentRequiredByCanon1380,SimoniacalSacramentalConduct,simony1380RevisedForBatch008,simony1380FactsForBatch008]

example : RevisedSimonyPenaltyDutyFulfilledByCanon1380 (simony1380RevisedForBatch008 .recipient true true true) := by
  refine ⟨⟨"penalty"⟩,.expiatory ⟨.depriveEcclesiasticalRemuneration,.fixedTerm⟩,?_⟩
  simp [RevisedSimonyPenaltyRouteByCanon1380,RevisedSimonyPenaltyClassByCanon1380,
    PunishmentRequiredByCanon1380,SimoniacalSacramentalConduct,simony1380RevisedForBatch008,simony1380FactsForBatch008]

example : ¬ RevisedSimonyPenaltyRouteByCanon1380 (simony1380RevisedForBatch008 .celebrant true true true)
    ⟨"penalty"⟩ (.expiatory ⟨.dismissFromClericalState,.indeterminateTerm⟩) :=
  canon1380_2021_section_five_excluded_from_simony_penalty_route _ _ _

example : ¬ RevisedSimonyPenaltyDutyFulfilledByCanon1380 (simony1380RevisedForBatch008 .celebrant true true false) :=
  fun ⟨_,_,_,h⟩ => Bool.noConfusion h.1

example : ¬ PunishmentRequiredByCanon1380 (simony1380RevisedForBatch008 .recipient true false true) :=
  fun h => Bool.noConfusion h.1.2.1

example : ¬ RevisedSimonyPenaltyRouteByCanon1380
    (simony1380RevisedForBatch008 .celebrant true true true) ⟨"different"⟩ .interdict :=
  fun h => (by decide : ("different" : String) ≠ "penalty") h.2.2.2.2

def communication1381ForBatch008 (participated prohibited permitted reviewed imposed : Bool) :
    SacredCommunicationPenaltyResponseByCanon1381 where
  facts := {
    offender := ⟨"person"⟩
    delict := ⟨"delict"⟩
    act := ⟨"sacramental-act"⟩
    actualCommunicatioInSacris := fun p a => participated = true ∧ p.key = "person" ∧ a.key = "sacramental-act"
    reviewedAsProhibited := fun p d a =>
      prohibited = true ∧ p.key = "person" ∧ d.key = "delict" ∧ a.key = "sacramental-act"
    knownApplicablePermission := fun p a => permitted = true ∧ p.key = "person" ∧ a.key = "sacramental-act" }
  reviewedGeneralPenaltyConditions := fun p d => reviewed = true ∧ p.key = "person" ∧ d.key = "delict"
  reviewedApplicableJustPenalty := fun p d e => p.key = "person" ∧ d.key = "delict" ∧ e.key = "just-penalty"
  actualPenaltyImposed := fun p d e =>
    imposed = true ∧ p.key = "person" ∧ d.key = "delict" ∧ e.key = "just-penalty"

example : JustPenaltyRequiredByCanon1381 (communication1381ForBatch008 true true false true false) :=
  ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,fun permission => Bool.noConfusion permission.1⟩,⟨rfl,rfl,rfl⟩⟩

example : JustPenaltyDutyFulfilledByCanon1381 (communication1381ForBatch008 true true false true true) :=
  ⟨⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,fun permission => Bool.noConfusion permission.1⟩,⟨rfl,rfl,rfl⟩⟩,
    ⟨⟨"just-penalty"⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩

example : ¬ PenalTriggerByCanon1381 (communication1381ForBatch008 true true true true true).facts :=
  canon1381_2021_known_permission_for_same_participation_excludes_offense _ ⟨rfl,rfl,rfl⟩

example : ¬ PenalTriggerByCanon1381 (communication1381ForBatch008 false true false true true).facts :=
  fun h => Bool.noConfusion h.1.1

example : ¬ PenalTriggerByCanon1381 (communication1381ForBatch008 true false false true true).facts :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ JustPenaltyRequiredByCanon1381 (communication1381ForBatch008 true true false false true) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ JustPenaltyDutyFulfilledByCanon1381 (communication1381ForBatch008 true true false true false) :=
  fun ⟨_,_,_,h⟩ => Bool.noConfusion h.1

example : PenalTriggerByCanon1381
    { (communication1381ForBatch008 true true false true true).facts with
        knownApplicablePermission := fun _ a => a.key = "different-act" } :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,by decide⟩

example : ¬ JustPenaltyDutyFulfilledByCanon1381
    { communication1381ForBatch008 true true false true true with
       actualPenaltyImposed := fun _ _ e => e.key = "different-penalty" } := by
  intro h
  obtain ⟨penalty, reviewed, actual⟩ := h.2
  exact (by decide : ("just-penalty" : String) ≠ "different-penalty") (reviewed.2.2.symm.trans actual)

def occupation1381ForBatch008 (officeExists occupied illegitimate reviewed imposed : Bool) :
    OriginalOfficeUsurpationCaseByCanon1381p1 where
  offender := ⟨"occupant"⟩
  delict := ⟨"delict"⟩
  usurpationAct := ⟨"occupation"⟩
  office := ⟨"ecclesiastical-office"⟩
  actualEcclesiasticalOffice := fun o => officeExists = true ∧ o.key = "ecclesiastical-office"
  actualOccupation := fun p a o =>
    occupied = true ∧ p.key = "occupant" ∧ a.key = "occupation" ∧ o.key = "ecclesiastical-office"
  reviewedIllegitimateOccupation := fun p d a o =>
    illegitimate = true ∧ p.key = "occupant" ∧ d.key = "delict" ∧ a.key = "occupation" ∧ o.key = "ecclesiastical-office"
  reviewedGeneralPenaltyConditions := fun p d => reviewed = true ∧ p.key = "occupant" ∧ d.key = "delict"
  reviewedApplicableJustPenalty := fun p d e => p.key = "occupant" ∧ d.key = "delict" ∧ e.key = "penalty"
  actualPenaltyImposed := fun p d e =>
    imposed = true ∧ p.key = "occupant" ∧ d.key = "delict" ∧ e.key = "penalty"

example : OriginalJustPenaltyDutyByCanon1381p1 (occupation1381ForBatch008 true true true true false) :=
  ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl⟩⟩

example : OriginalJustPenaltyDutyFulfilledByCanon1381p1 (occupation1381ForBatch008 true true true true true) :=
  ⟨⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl⟩⟩,
    ⟨⟨"penalty"⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩

example : ¬ OriginalOfficeUsurpationOffenseByCanon1381p1 (occupation1381ForBatch008 true false true true true) :=
  canon1381p1_1983_absent_actual_occupation_blocks_usurpation _ (fun h => Bool.noConfusion h.1)

example : ¬ OriginalOfficeUsurpationOffenseByCanon1381p1 (occupation1381ForBatch008 false true true true true) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ OriginalOfficeUsurpationOffenseByCanon1381p1 (occupation1381ForBatch008 true true false true true) :=
  fun h => Bool.noConfusion h.2.2.1

example : ¬ OriginalOfficeUsurpationOffenseByCanon1381p1
    { occupation1381ForBatch008 true true true true true with office := ⟨"other-office"⟩ } :=
  fun h => (by decide : ("other-office" : String) ≠ "ecclesiastical-office") h.1.2

example : ¬ OriginalJustPenaltyDutyByCanon1381p1 (occupation1381ForBatch008 true true true false true) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ OriginalJustPenaltyDutyFulfilledByCanon1381p1 (occupation1381ForBatch008 true true true true false) :=
  fun ⟨_,_,_,h⟩ => Bool.noConfusion h.1

def retention1381ForBatch008
    (deprived ceased actual legitimate imposed : Bool) (loss held : Nat) : OriginalFunctionRetentionCaseByCanon1381p2 where
  offender := ⟨"holder"⟩
  delict := ⟨"delict"⟩
  function := ⟨"function"⟩
  lossEvent := ⟨"loss"⟩
  lossEffectiveAt := ⟨loss⟩
  retainedAt := ⟨held⟩
  actualEcclesiasticalFunction := fun f => f.key = "function"
  actualPriorHolding := fun p f e => p.key = "holder" ∧ f.key = "function" ∧ e.key = "loss"
  effectiveDeprivation := fun p f e t =>
    deprived = true ∧ p.key = "holder" ∧ f.key = "function" ∧ e.key = "loss" ∧ t.tick = loss
  effectiveCessation := fun p f e t =>
    ceased = true ∧ p.key = "holder" ∧ f.key = "function" ∧ e.key = "loss" ∧ t.tick = loss
  actualRetention := fun p d f t =>
    actual = true ∧ p.key = "holder" ∧ d.key = "delict" ∧ f.key = "function" ∧ t.tick = held
  reviewedIllegitimateRetention := fun p d f t =>
    legitimate = false ∧ p.key = "holder" ∧ d.key = "delict" ∧ f.key = "function" ∧ t.tick = held
  reviewedGeneralPenaltyConditions := fun p d => p.key = "holder" ∧ d.key = "delict"
  reviewedApplicableJustPenalty := fun p d e => p.key = "holder" ∧ d.key = "delict" ∧ e.key = "penalty"
  actualPenaltyImposed := fun p d e =>
    imposed = true ∧ p.key = "holder" ∧ d.key = "delict" ∧ e.key = "penalty"

example : OriginalJustPenaltyDutyByCanon1381p2 (retention1381ForBatch008 true false true false false 10 11) := by
  simp [OriginalJustPenaltyDutyByCanon1381p2,OriginalUsurpationEquivalentByCanon1381p2,retention1381ForBatch008]

example : OriginalJustPenaltyDutyFulfilledByCanon1381p2
    (retention1381ForBatch008 false true true false true 10 11) := by
  refine ⟨?_,⟨"penalty"⟩,?_,?_⟩ <;>
    simp [OriginalJustPenaltyDutyByCanon1381p2,OriginalUsurpationEquivalentByCanon1381p2,retention1381ForBatch008]

example : ¬ OriginalUsurpationEquivalentByCanon1381p2
    (retention1381ForBatch008 false false true false true 10 11) := by
  intro h
  rcases h.2.2.1 with deprivation | cessation
  · exact Bool.noConfusion deprivation.1
  · exact Bool.noConfusion cessation.1

example : ¬ OriginalUsurpationEquivalentByCanon1381p2
    (retention1381ForBatch008 true false true false true 10 10) :=
  fun h => Nat.lt_irrefl 10 (canon1381p2_1983_requires_retention_strictly_after_effective_loss _ h)

example : ¬ OriginalUsurpationEquivalentByCanon1381p2
    (retention1381ForBatch008 false true true false true 10 9) :=
  fun h => (by decide : ¬ 10 < 9) (canon1381p2_1983_requires_retention_strictly_after_effective_loss _ h)

example : ¬ OriginalUsurpationEquivalentByCanon1381p2
    (retention1381ForBatch008 true false false false true 10 11) :=
  fun h => Bool.noConfusion h.2.2.2.2.1.1

example : ¬ OriginalUsurpationEquivalentByCanon1381p2
    (retention1381ForBatch008 true false true true true 10 11) :=
  fun h => Bool.noConfusion h.2.2.2.2.2.1

example : ¬ OriginalUsurpationEquivalentByCanon1381p2
    { retention1381ForBatch008 true false true false true 10 11 with actualPriorHolding := fun _ _ _ => False } :=
  fun h => h.2.1

example : ¬ OriginalUsurpationEquivalentByCanon1381p2
    { retention1381ForBatch008 true false true false true 10 11 with
      effectiveDeprivation := fun _ f _ _ => f.key = "other-function" } := by
  intro h
  rcases h.2.2.1 with deprived | ceased
  · exact (by decide : ("function" : String) ≠ "other-function") deprived
  · exact Bool.noConfusion ceased.1

example : ¬ OriginalJustPenaltyDutyFulfilledByCanon1381p2 (retention1381ForBatch008 true false true false false 10 11) :=
  fun ⟨_,_,_,h⟩ => Bool.noConfusion h.1

def episcopal1382ForBatch008
    (consecrated minister absent known bishopReviewed recipientReviewed : Bool) :
    OriginalEpiscopalConsecrationByCanon1382 where
  bishop := ⟨"bishop"⟩
  recipient := ⟨"recipient"⟩
  consecration := ⟨"consecration"⟩
  bishopDelict := ⟨"bishop-delict"⟩
  recipientDelict := ⟨"recipient-delict"⟩
  reviewedConsecratingBishop := fun b e => minister = true ∧ b.key = "bishop" ∧ e.key = "consecration"
  actualEpiscopalConsecration := fun b r e =>
    consecrated = true ∧ b.key = "bishop" ∧ r.key = "recipient" ∧ e.key = "consecration"
  reviewedAbsenceOfPontificalMandate := fun b r e =>
    absent = true ∧ b.key = "bishop" ∧ r.key = "recipient" ∧ e.key = "consecration"
  knownApplicablePontificalMandate := fun b r e =>
    known = true ∧ b.key = "bishop" ∧ r.key = "recipient" ∧ e.key = "consecration"
  reviewedOriginalAutomaticPenaltyConditions := fun p d e role =>
    e.key = "consecration" ∧
      match role with
      | .consecratingBishop => bishopReviewed = true ∧ p.key = "bishop" ∧ d.key = "bishop-delict"
      | .consecratedRecipient => recipientReviewed = true ∧ p.key = "recipient" ∧ d.key = "recipient-delict"

example : OriginalReservedExcommunicationByCanon1382
    (episcopal1382ForBatch008 true true true false true false) .consecratingBishop := by
  simp [OriginalReservedExcommunicationByCanon1382,OriginalEpiscopalConsecrationParticipantIdentityByCanon1382,
    OriginalUnmandatedEpiscopalConsecrationByCanon1382,episcopal1382ForBatch008]

example : OriginalReservedExcommunicationByCanon1382
    (episcopal1382ForBatch008 true true true false false true) .consecratedRecipient := by
  simp [OriginalReservedExcommunicationByCanon1382,OriginalEpiscopalConsecrationParticipantIdentityByCanon1382,
    OriginalUnmandatedEpiscopalConsecrationByCanon1382,episcopal1382ForBatch008]

example : ¬ OriginalReservedExcommunicationByCanon1382
    (episcopal1382ForBatch008 true true true false true false) .consecratedRecipient :=
  fun h => Bool.noConfusion h.2.2.1

example : ¬ OriginalReservedExcommunicationByCanon1382
    (episcopal1382ForBatch008 true true true false false true) .consecratingBishop :=
  fun h => Bool.noConfusion h.2.2.1

example : ¬ OriginalReservedExcommunicationByCanon1382
    (episcopal1382ForBatch008 true true true true true true) .consecratingBishop :=
  canon1382_1983_known_same_mandate_excludes_local_automatic_route _ _ ⟨rfl,rfl,rfl,rfl⟩

example : ¬ OriginalReservedExcommunicationByCanon1382
    (episcopal1382ForBatch008 true true false false true true) .consecratedRecipient :=
  fun h => Bool.noConfusion h.1.2.2.2.1.1

example : ¬ OriginalUnmandatedEpiscopalConsecrationByCanon1382
    (episcopal1382ForBatch008 false true true false true true) :=
  fun h => Bool.noConfusion h.2.2.1.1

example : ¬ OriginalUnmandatedEpiscopalConsecrationByCanon1382
    (episcopal1382ForBatch008 true false true false true true) :=
  fun h => Bool.noConfusion h.2.1.1

example : OriginalUnmandatedEpiscopalConsecrationByCanon1382
    { episcopal1382ForBatch008 true true true true true true with
      knownApplicablePontificalMandate := fun _ _ e => e.key = "other-consecration" } :=
  ⟨by decide,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,by decide⟩

example : ¬ OriginalReservedExcommunicationByCanon1382
    { episcopal1382ForBatch008 true true true false true true with recipientDelict := ⟨"other-delict"⟩ }
    .consecratedRecipient :=
  fun h => (by decide : ("other-delict" : String) ≠ "recipient-delict") h.2.2.2.2

def species1382ForBatch008
    (consecrated discarded removed retained purpose broader contempt automatic : Bool) :
    RevisedConsecratedSpeciesCaseByCanon1382p1 where
  offender := ⟨"offender"⟩
  delict := ⟨"delict"⟩
  act := ⟨"act"⟩
  species := ⟨"species"⟩
  actualConsecratedSpecies := fun s => consecrated = true ∧ s.key = "species"
  actualDiscarding := fun p a s => discarded = true ∧ p.key = "offender" ∧ a.key = "act" ∧ s.key = "species"
  reviewedBroaderAbicereScope := fun p a => broader = true ∧ p.key = "offender" ∧ a.key = "act"
  actualVoluntaryAndGraveContempt := fun p a s =>
    contempt = true ∧ p.key = "offender" ∧ a.key = "act" ∧ s.key = "species"
  actualRemoval := fun p a s => removed = true ∧ p.key = "offender" ∧ a.key = "act" ∧ s.key = "species"
  actualRetention := fun p a s => retained = true ∧ p.key = "offender" ∧ a.key = "act" ∧ s.key = "species"
  actualSacrilegiousPurpose := fun p a s => purpose = true ∧ p.key = "offender" ∧ a.key = "act" ∧ s.key = "species"
  reviewedGeneralPenaltyConditions := fun p d a => p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act"
  reviewedAutomaticPenaltyConditions := fun p d a =>
    automatic = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ a.key = "act"

def species1382AdditionForBatch008 (cleric automatic imposed : Bool) (kind : SupplementalSpeciesPenaltyKindByCanon1367) :
    RevisedSpeciesAdditionalPenaltyByCanon1382p1 where
  facts := species1382ForBatch008 true true false false false false false automatic
  offenderIsCleric := fun p => cleric = true ∧ p.key = "offender"
  reservedPenalty := ⟨"reserved"⟩
  additionalPenalty := ⟨"addition"⟩
  additionalKind := kind
  reviewedApplicableAdditionalPenalty := fun p d e k =>
    p.key = "offender" ∧ d.key = "delict" ∧ e.key = "addition" ∧ k = kind
  actualAdditionalPenaltyImposed := fun p d e k =>
    imposed = true ∧ p.key = "offender" ∧ d.key = "delict" ∧ e.key = "addition" ∧ k = kind

example : RevisedReservedExcommunicationByCanon1382p1
    (species1382ForBatch008 true true false false false false false true) :=
  ⟨⟨⟨rfl,rfl⟩,Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩)⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

example : RevisedReservedExcommunicationByCanon1382p1
    (species1382ForBatch008 true false true false true false false true) :=
  ⟨⟨⟨rfl,rfl⟩,Or.inr ⟨Or.inl ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

example : RevisedReservedExcommunicationByCanon1382p1
    (species1382ForBatch008 true false false true true false false true) :=
  ⟨⟨⟨rfl,rfl⟩,Or.inr ⟨Or.inr ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

example : RevisedReservedExcommunicationByCanon1382p1
    (species1382ForBatch008 true false false false false true true true) :=
  ⟨⟨⟨rfl,rfl⟩,Or.inl (Or.inr ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩)⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

example : ¬ ReservedSpeciesOffenseByCanon1382p1
    (species1382ForBatch008 false true false false false true true true) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ ReservedSpeciesOffenseByCanon1382p1
    (species1382ForBatch008 true false true false false false false true) := by
  simp [ReservedSpeciesOffenseByCanon1382p1,RevisedAbicereScopeByCanon1382p1,species1382ForBatch008]

example : ¬ ReservedSpeciesOffenseByCanon1382p1
    (species1382ForBatch008 true false false true false false false true) := by
  simp [ReservedSpeciesOffenseByCanon1382p1,RevisedAbicereScopeByCanon1382p1,species1382ForBatch008]

example : ¬ ReservedSpeciesOffenseByCanon1382p1
    (species1382ForBatch008 true false false false false false true true) := by
  simp [ReservedSpeciesOffenseByCanon1382p1,RevisedAbicereScopeByCanon1382p1,species1382ForBatch008]

example : ¬ ReservedSpeciesOffenseByCanon1382p1
    (species1382ForBatch008 true false false false false true false true) := by
  simp [ReservedSpeciesOffenseByCanon1382p1,RevisedAbicereScopeByCanon1382p1,species1382ForBatch008]

example : ¬ RevisedReservedExcommunicationByCanon1382p1
    (species1382ForBatch008 true true false false false false false false) :=
  fun h => Bool.noConfusion h.2.2.1

example : RevisedClericAdditionalPenaltyPermittedByCanon1382p1
    (species1382AdditionForBatch008 true false false .clericalDismissal) :=
  ⟨⟨⟨rfl,rfl⟩,Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩)⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,
    by decide,⟨rfl,rfl,rfl,rfl⟩⟩

example : RevisedClericAdditionalPenaltyActuallyImposedByCanon1382p1
    (species1382AdditionForBatch008 true true true .otherPenalty) :=
  ⟨⟨⟨⟨rfl,rfl⟩,Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩)⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,
    by decide,⟨rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : ¬ RevisedClericAdditionalPenaltyPermittedByCanon1382p1
    (species1382AdditionForBatch008 false true true .otherPenalty) :=
  fun h => Bool.noConfusion h.2.2.1.1

example : ¬ RevisedClericAdditionalPenaltyPermittedByCanon1382p1
    { species1382AdditionForBatch008 true true true .otherPenalty with additionalPenalty := ⟨"reserved"⟩ } :=
  fun h => h.2.2.2.1 rfl

example : ¬ RevisedClericAdditionalPenaltyActuallyImposedByCanon1382p1
    (species1382AdditionForBatch008 true true false .clericalDismissal) :=
  fun h => Bool.noConfusion h.2.1

end ComprehensiveSemantic.Worker3
