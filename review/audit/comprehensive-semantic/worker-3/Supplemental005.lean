import CanonLaw.Stage4.PenalLaw

namespace ComprehensiveSemantic.Worker3
open CanonLaw.Stage4.PenalLaw

-- c.1333 §2, c.1614 and c.54 §1: issued decision must concern the
-- actual suspension and its identified legally relevant effect event
-- must have taken place at or before the post-issuance governance act.

def sentenceReview (event : SuspensionDecisionEffectEventByCanon1333p2)
    (actPosition : Nat) : OriginalSuspensionGovernanceValidityCaseByCanon1333p2 :=
  ⟨⟨True, .law, True, True, .condemnatorySentence, True, 1, 5, actPosition, none, event⟩,
    True, True⟩

def decreeReview (event : SuspensionDecisionEffectEventByCanon1333p2)
    (entrusted : Option Bool) (actPosition : Nat) : RevisedSuspensionGovernanceValidityCaseByCanon1333p2 :=
  ⟨⟨True, .law, True, True, .declaratoryDecree, True, 1, 5, actPosition, entrusted, event⟩,
    True⟩

-- At publication the sentence has force, provided the act follows issuance.
example : OriginalCannotValidlyPlaceGovernanceActByCanon1333p2
    (sentenceReview (.sentencePublished 1 8) 8) :=
  canon1333p2_1983_governance_invalidity_needs_special_rule_and_sentence _
    True.intro
    ⟨True.intro, Or.inl rfl, True.intro, True.intro, True.intro, by decide,
      Or.inl rfl, rfl, by decide, by decide⟩
    (Or.inl rfl) True.intro

example : ¬ OriginalCannotValidlyPlaceGovernanceActByCanon1333p2
    (sentenceReview (.sentencePublished 1 8) 7) :=
  canon1333p2_1983_no_effect_event_no_incapacity_under_this_rule _ (by
    intro h
    have impossible : 8 ≤ 7 := h.2.2.2
    omega)

example : ¬ OriginalCannotValidlyPlaceGovernanceActByCanon1333p2
    (sentenceReview .unreviewed 9) :=
  canon1333p2_1983_no_effect_event_no_incapacity_under_this_rule _ id

example : ¬ OriginalCannotValidlyPlaceGovernanceActByCanon1333p2
    (sentenceReview (.sentencePublished 1 5) 5) :=
  canon1333p2_1983_before_or_at_sentence_no_incapacity_under_this_rule _ (by decide)

-- Execution produces the entrusted decree effect, including its exact instant.
example : RevisedCannotValidlyPlaceGovernanceActByCanon1333p2
    (decreeReview (.entrustedDecreeExecutedByAuthorizedExecutor 1 9) (some true) 9) :=
  canon1333p2_2021_special_rule_after_penalty_sentence_or_decree _
    ⟨True.intro, Or.inl rfl, True.intro, True.intro, True.intro, by decide,
      Or.inr rfl, rfl, rfl, by decide, by decide⟩
    (Or.inr (Or.inr (Or.inr rfl))) True.intro

example : RevisedCannotValidlyPlaceGovernanceActByCanon1333p2
    (decreeReview (.directDecreeMadeKnownToAddresseeByIssuerAuthority 1 9) (some false) 9) :=
  canon1333p2_2021_special_rule_after_penalty_sentence_or_decree _
    ⟨True.intro, Or.inl rfl, True.intro, True.intro, True.intro, by decide,
      Or.inr rfl, rfl, rfl, by decide, by decide⟩
    (Or.inr (Or.inr (Or.inr rfl))) True.intro

example : ¬ RevisedCannotValidlyPlaceGovernanceActByCanon1333p2
    (decreeReview (.directDecreeMadeKnownToAddresseeByIssuerAuthority 1 9) (some true) 10) :=
  canon1333p2_2021_no_effect_event_no_incapacity_under_this_rule _ (by
    intro h
    have impossible : some true = some false := h.2.1
    contradiction)

example : ¬ RevisedCannotValidlyPlaceGovernanceActByCanon1333p2
    (decreeReview (.entrustedDecreeExecutedByAuthorizedExecutor 2 9) (some true) 10) :=
  canon1333p2_2021_no_effect_event_no_incapacity_under_this_rule _ (by
    intro h
    have impossible : (2 : Nat) = 1 := h.2.2.1
    contradiction)

example : ¬ RevisedCannotValidlyPlaceGovernanceActByCanon1333p2
    (decreeReview (.entrustedDecreeExecutedByAuthorizedExecutor 1 9) (some true) 8) :=
  canon1333p2_2021_no_effect_event_no_incapacity_under_this_rule _ (by
    intro h
    have impossible : 9 ≤ 8 := h.2.2.2.2
    omega)

-- Original c.1321 §1 and revised §2 state the substantive threshold
-- independently of violation proof. Ex dolo and ex culpa are the supplied
-- source-level legal fault classifications, distinct from the omission rule.
open CanonLaw.Ontology

variable (actor : PhysicalPersonId) (norm : VersionId)

def graveCulpaAssessment (evidence : Prop) : OffenseAssessment :=
  ⟨actor, norm, True, True, evidence, True, False, True, False⟩

example : SubstantivePunishmentThresholdByOriginalCanon1321p1
    (graveCulpaAssessment actor norm False) :=
  ⟨⟨True.intro, True.intro⟩, True.intro, Or.inr True.intro⟩

example : SubstantivePunishmentThresholdByCanon1321p2
    (graveCulpaAssessment actor norm False) :=
  ⟨⟨True.intro, True.intro⟩, True.intro, Or.inr True.intro⟩

example : ¬ AdjudicativePunishmentScreenByOriginalCanon1321p1
    (graveCulpaAssessment actor norm False) :=
  canon1321p1_1983_no_violation_proof_blocks_separate_adjudicative_screen _ id

example : ¬ AdjudicativePunishmentScreenByCanon1321p2
    (graveCulpaAssessment actor norm False) :=
  canon1321p2_no_violation_proof_blocks_separate_adjudicative_screen _ id

example : AdjudicativePunishmentScreenByOriginalCanon1321p1
    (graveCulpaAssessment actor norm True) :=
  ⟨⟨⟨True.intro, True.intro⟩, True.intro, Or.inr True.intro⟩, True.intro⟩

example : AdjudicativePunishmentScreenByCanon1321p2
    (graveCulpaAssessment actor norm True) :=
  ⟨⟨⟨True.intro, True.intro⟩, True.intro, Or.inr True.intro⟩, True.intro⟩

example : SubstantivePunishmentThresholdByOriginalCanon1321p1
    ⟨actor, norm, True, True, True, True, True, False, False⟩ :=
  ⟨⟨True.intro, True.intro⟩, True.intro, Or.inl True.intro⟩

example : SubstantivePunishmentThresholdByCanon1321p2
    ⟨actor, norm, True, True, True, True, True, False, False⟩ :=
  ⟨⟨True.intro, True.intro⟩, True.intro, Or.inl True.intro⟩

example : ¬ SubstantivePunishmentThresholdByOriginalCanon1321p1
    ⟨actor, norm, True, True, True, False, False, True, False⟩ :=
  canon1321p1_1983_external_violation_without_grave_fault_below_threshold _ id

example : ¬ SubstantivePunishmentThresholdByCanon1321p2
    ⟨actor, norm, True, True, True, False, False, True, False⟩ :=
  canon1321p2_external_violation_without_grave_imputability_below_threshold _ id

example : ¬ SubstantivePunishmentThresholdByOriginalCanon1321p1
    ⟨actor, norm, False, True, True, True, True, False, False⟩ :=
  fun threshold => threshold.1.1

example : ¬ SubstantivePunishmentThresholdByCanon1321p2
    ⟨actor, norm, True, False, True, True, True, False, False⟩ :=
  fun threshold => threshold.1.2

example : ¬ SubstantivePunishmentThresholdByOriginalCanon1321p1
    ⟨actor, norm, True, True, True, True, False, False, False⟩ :=
  fun threshold => threshold.2.2.elim id id

example : ¬ SubstantivePunishmentThresholdByCanon1321p2
    ⟨actor, norm, True, True, True, True, False, False, False⟩ :=
  fun threshold => threshold.2.2.elim id id

-- c.1344 n.2 (2021): statute's disjunction and conditional broader Guide screen.
def c1344CivilUnrepairedForSupplemental005 : JudicialDiscretionByCanon1344 :=
  ⟨⟨True, true, fun _ => True, fun _ => True, none⟩, ⟨1, 2, False, False⟩,
    .notReviewed, ⟨1, 2, 1, 2, False, False, .inflictedHarmUnrepaired,
      1, 2, True, .sufficientlyPunished⟩,
    ⟨1, 2, 3, 4, 5, False, False, False, False, none, False, none⟩⟩

example : MayAbstainOrMitigateByCanon1344i2 c1344CivilUnrepairedForSupplemental005 :=
  canon1344i2_civil_punishment_is_a_separate_ground_for_mitigation _
    ⟨rfl, rfl, True.intro, Or.inl rfl⟩

example : ¬ RevisedMitigationUnderAdditionalReparationReadingByCanon1344i2
    c1344CivilUnrepairedForSupplemental005 := fun h => h.2.2.1

example : RevisedMitigationUnderAdditionalReparationReadingByCanon1344i2
    { c1344CivilUnrepairedForSupplemental005 with
      mitigationReview := ⟨1, 2, 1, 2, False, True, .inflictedHarmRepairedByOffender,
        1, 2, True, .sufficientlyPunished⟩ } :=
  ⟨Or.inr ⟨rfl, rfl, True.intro, Or.inl rfl⟩, rfl, True.intro, Or.inr rfl⟩

end ComprehensiveSemantic.Worker3
