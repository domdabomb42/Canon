import CanonLaw.Stage4.CanonicalOfficeProvision

/-! C.149 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. Qualities required
for an office, their expressly stated validity effect, a possible rescission,
and simony are separate. No defect is inferred from unknown evidence. -/
namespace CanonLaw.Stage4.OfficeSuitability

open CanonLaw.Ontology
open CanonLaw.Stage4.Offices

inductive QualitySource where
  | universalLaw (witness : WitnessId)
  | particularLaw (witness : WitnessId)
  | foundationLaw (witness : WitnessId)

structure SuitabilityCase where
  provision : OfficeProvision
  facts : CoherentFacts
  provisionAct : ActId
  provisionActFor : ActId → OfficeId → PhysicalPersonId → Prop
  identifiedProvision : provisionActFor provisionAct provision.office.identity
    provision.candidate
  assessmentTime : Instant
  inChurchCommunion : PhysicalPersonId → Instant → Prop
  sourceApplicable : QualitySource → ActId → OfficeId → Instant → Prop
  qualitySurveyComplete : Prop
  requiredQuality : QualitySource → OfficeId → String → Prop
  possessesQuality : PhysicalPersonId → String → Instant → Prop
  validityRequirementSurveyComplete : Prop
  expresslyRequiredForValidity : QualitySource → OfficeId → String → Prop
  expressValidityImpliesRequirement : ∀ source quality,
    expresslyRequiredForValidity source provision.office.identity quality →
      requiredQuality source provision.office.identity quality
  simonyInProvision : ActId → OfficeId → PhysicalPersonId → Instant → Prop

def ApplicableQualityRequirement (c : SuitabilityCase) (source : QualitySource)
    (quality : String) : Prop :=
  c.sourceApplicable source c.provisionAct c.provision.office.identity c.assessmentTime ∧
  c.requiredQuality source c.provision.office.identity quality

def AllRequiredQualitiesPresent (c : SuitabilityCase) : Prop :=
  c.qualitySurveyComplete ∧
  ∀ source quality, ApplicableQualityRequirement c source quality →
    c.possessesQuality c.provision.candidate quality c.assessmentTime

def PromotableByCanon149p1 (c : SuitabilityCase) : Prop :=
  c.inChurchCommunion c.provision.candidate c.assessmentTime ∧
    AllRequiredQualitiesPresent c

def ActualProvisionByCanon149 (c : SuitabilityCase) : Prop :=
  ∃ event, c.facts.actEvent c.provisionAct = some event ∧
    c.facts.facts.eventOccurred event c.assessmentTime

def ExpressValidityDefect (c : SuitabilityCase) : Prop :=
  ∃ source quality,
    ApplicableQualityRequirement c source quality ∧
    c.expresslyRequiredForValidity source c.provision.office.identity quality ∧
    ¬ c.possessesQuality c.provision.candidate quality c.assessmentTime

def NonexpressQualityDefect (c : SuitabilityCase) : Prop :=
  ∃ source quality,
    ApplicableQualityRequirement c source quality ∧
    ¬ c.expresslyRequiredForValidity source c.provision.office.identity quality ∧
    ¬ c.possessesQuality c.provision.candidate quality c.assessmentTime

inductive InvalidForExpressQualityDefectByCanon149p2
    (c : SuitabilityCase) : Prop where
  | express : ActualProvisionByCanon149 c → ExpressValidityDefect c →
      InvalidForExpressQualityDefectByCanon149p2 c

/-- A missing nonexpress quality allows rescission only when the actual relevant
provision is identified and the other applicable validity requirements are surveyed. -/
def RescindableForNonexpressDefectByCanon149p2
    (c : SuitabilityCase) : Prop :=
  ActualProvisionByCanon149 c ∧ NonexpressQualityDefect c ∧
  c.qualitySurveyComplete ∧ c.validityRequirementSurveyComplete ∧ ¬ ExpressValidityDefect c

inductive ValidAgainstNonexpressQualityDefectByCanon149p2
    (c : SuitabilityCase) : Prop where
  | nonexpressOnly : RescindableForNonexpressDefectByCanon149p2 c →
      ValidAgainstNonexpressQualityDefectByCanon149p2 c

structure RescissionCase where
  suitability : SuitabilityCase
  decision : ActId
  decisionActor : SubjectId
  decisionTime : Instant
  competentAuthorityDecreeRescinds : ActId → ActId → SubjectId → OfficeId → PhysicalPersonId → Instant → Prop
  administrativeTribunalSentenceRescinds : ActId → ActId → SubjectId → OfficeId → PhysicalPersonId → Instant → Prop

def ActualRescissionDecision (c : RescissionCase) : Prop :=
  (∃ event, c.suitability.facts.actEvent c.decision = some event ∧
    c.suitability.facts.facts.eventOccurred event c.decisionTime) ∧
  c.suitability.facts.facts.participant c.decision c.decisionActor .actor ∧
  c.suitability.assessmentTime.tick ≤ c.decisionTime.tick

inductive RescissionRouteByCanon149p2 (c : RescissionCase) : Prop where
  | competentDecree :
      RescindableForNonexpressDefectByCanon149p2 c.suitability →
      ActualRescissionDecision c →
      c.competentAuthorityDecreeRescinds c.decision c.suitability.provisionAct c.decisionActor
        c.suitability.provision.office.identity c.suitability.provision.candidate c.decisionTime →
      RescissionRouteByCanon149p2 c
  | tribunalSentence :
      RescindableForNonexpressDefectByCanon149p2 c.suitability →
      ActualRescissionDecision c →
      c.administrativeTribunalSentenceRescinds c.decision c.suitability.provisionAct c.decisionActor
        c.suitability.provision.office.identity c.suitability.provision.candidate c.decisionTime →
      RescissionRouteByCanon149p2 c

inductive InvalidForSimonyByCanon149p3
    (c : SuitabilityCase) : Prop where
  | simony : ActualProvisionByCanon149 c →
      c.simonyInProvision c.provisionAct c.provision.office.identity
        c.provision.candidate c.assessmentTime →
      InvalidForSimonyByCanon149p3 c

theorem missing_expressly_validity_required_quality_invalidates
    (c : SuitabilityCase) (source : QualitySource) (quality : String)
    (provision : ActualProvisionByCanon149 c)
    (required : ApplicableQualityRequirement c source quality)
    (express : c.expresslyRequiredForValidity source
      c.provision.office.identity quality)
    (absent : ¬ c.possessesQuality c.provision.candidate quality c.assessmentTime) :
    InvalidForExpressQualityDefectByCanon149p2 c :=
  .express provision ⟨source, quality, required, express, absent⟩

theorem nonexpress_defect_with_no_express_defect_is_rescindable
    (c : SuitabilityCase)
    (actual : ActualProvisionByCanon149 c)
    (nonexpress : NonexpressQualityDefect c)
    (survey : c.qualitySurveyComplete)
    (validitySurvey : c.validityRequirementSurveyComplete)
    (noExpress : ¬ ExpressValidityDefect c) :
    RescindableForNonexpressDefectByCanon149p2 c :=
  ⟨actual,nonexpress,survey,validitySurvey,noExpress⟩

theorem nonexpress_defect_is_valid_against_this_defect_but_rescindable
    (c : SuitabilityCase)
    (actual : ActualProvisionByCanon149 c)
    (nonexpress : NonexpressQualityDefect c)
    (survey : c.qualitySurveyComplete)
    (validitySurvey : c.validityRequirementSurveyComplete)
    (noExpress : ¬ ExpressValidityDefect c) :
    ValidAgainstNonexpressQualityDefectByCanon149p2 c ∧
      RescindableForNonexpressDefectByCanon149p2 c :=
  let route := nonexpress_defect_with_no_express_defect_is_rescindable
    c actual nonexpress survey validitySurvey noExpress
  ⟨.nonexpressOnly route,route⟩

theorem express_invalidity_and_nonexpress_rescission_routes_are_disjoint
    (c : SuitabilityCase)
    (invalid : InvalidForExpressQualityDefectByCanon149p2 c) :
    ¬ RescindableForNonexpressDefectByCanon149p2 c := by
  intro rescindable
  cases invalid with
  | express _ defect => exact rescindable.2.2.2.2 defect

theorem competent_decree_can_rescind_nonexpress_quality_defect
    (c : RescissionCase)
    (defect : RescindableForNonexpressDefectByCanon149p2 c.suitability)
    (actual : ActualRescissionDecision c)
    (decree : c.competentAuthorityDecreeRescinds c.decision c.suitability.provisionAct c.decisionActor
      c.suitability.provision.office.identity c.suitability.provision.candidate c.decisionTime) :
    RescissionRouteByCanon149p2 c :=
  .competentDecree defect actual decree

theorem simoniacal_provision_invalid_independently_of_qualities
    (c : SuitabilityCase)
    (actual : ActualProvisionByCanon149 c)
    (simony : c.simonyInProvision c.provisionAct c.provision.office.identity
      c.provision.candidate c.assessmentTime)
    (_allQualities : AllRequiredQualitiesPresent c) :
    InvalidForSimonyByCanon149p3 c :=
  .simony actual simony

theorem missing_communion_blocks_promotion
    (c : SuitabilityCase)
    (notCommunion : ¬ c.inChurchCommunion c.provision.candidate c.assessmentTime) :
    ¬ PromotableByCanon149p1 c := by
  intro promotable
  exact notCommunion promotable.1

end CanonLaw.Stage4.OfficeSuitability
