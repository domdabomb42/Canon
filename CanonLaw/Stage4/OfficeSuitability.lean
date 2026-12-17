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
  provisionAct : ActId
  provisionActFor : ActId → OfficeId → PhysicalPersonId → Prop
  identifiedProvision : provisionActFor provisionAct provision.office.identity
    provision.candidate
  assessmentTime : Instant
  inChurchCommunion : PhysicalPersonId → Instant → Prop
  requiredQuality : QualitySource → OfficeId → String → Prop
  possessesQuality : PhysicalPersonId → String → Instant → Prop
  expresslyRequiredForValidity : QualitySource → OfficeId → String → Prop
  simonyInProvision : ActId → Prop

def AllRequiredQualitiesPresent (c : SuitabilityCase) : Prop :=
  ∀ source quality,
    c.requiredQuality source c.provision.office.identity quality →
      c.possessesQuality c.provision.candidate quality c.assessmentTime

def PromotableByCanon149p1 (c : SuitabilityCase) : Prop :=
  c.inChurchCommunion c.provision.candidate c.assessmentTime ∧
    AllRequiredQualitiesPresent c

def ExpressValidityDefect (c : SuitabilityCase) : Prop :=
  ∃ source quality,
    c.requiredQuality source c.provision.office.identity quality ∧
    c.expresslyRequiredForValidity source c.provision.office.identity quality ∧
    ¬ c.possessesQuality c.provision.candidate quality c.assessmentTime

def NonexpressQualityDefect (c : SuitabilityCase) : Prop :=
  ∃ source quality,
    c.requiredQuality source c.provision.office.identity quality ∧
    ¬ c.expresslyRequiredForValidity source c.provision.office.identity quality ∧
    ¬ c.possessesQuality c.provision.candidate quality c.assessmentTime

inductive InvalidForExpressQualityDefectByCanon149p2
    (c : SuitabilityCase) : Prop where
  | express : ExpressValidityDefect c →
      InvalidForExpressQualityDefectByCanon149p2 c

/-- With no express validity defect, a missing nonexpress quality permits
rescission; this is not a claim that every other validity condition holds. -/
def RescindableForNonexpressDefectByCanon149p2
    (c : SuitabilityCase) : Prop :=
  NonexpressQualityDefect c ∧ ¬ ExpressValidityDefect c

inductive ValidAgainstNonexpressQualityDefectByCanon149p2
    (c : SuitabilityCase) : Prop where
  | nonexpressOnly :
      NonexpressQualityDefect c →
      ¬ ExpressValidityDefect c →
      ValidAgainstNonexpressQualityDefectByCanon149p2 c

structure RescissionCase where
  suitability : SuitabilityCase
  decision : ActId
  competentAuthorityDecree : ActId → OfficeId → Prop
  administrativeTribunalSentence : ActId → OfficeId → Prop

inductive RescissionRouteByCanon149p2 (c : RescissionCase) : Prop where
  | competentDecree :
      RescindableForNonexpressDefectByCanon149p2 c.suitability →
      c.competentAuthorityDecree c.decision
        c.suitability.provision.office.identity →
      RescissionRouteByCanon149p2 c
  | tribunalSentence :
      RescindableForNonexpressDefectByCanon149p2 c.suitability →
      c.administrativeTribunalSentence c.decision
        c.suitability.provision.office.identity →
      RescissionRouteByCanon149p2 c

inductive InvalidForSimonyByCanon149p3
    (c : SuitabilityCase) : Prop where
  | simony : c.simonyInProvision c.provisionAct →
      InvalidForSimonyByCanon149p3 c

theorem missing_expressly_validity_required_quality_invalidates
    (c : SuitabilityCase) (source : QualitySource) (quality : String)
    (required : c.requiredQuality source c.provision.office.identity quality)
    (express : c.expresslyRequiredForValidity source
      c.provision.office.identity quality)
    (absent : ¬ c.possessesQuality c.provision.candidate quality c.assessmentTime) :
    InvalidForExpressQualityDefectByCanon149p2 c :=
  .express ⟨source, quality, required, express, absent⟩

theorem nonexpress_defect_with_no_express_defect_is_rescindable
    (c : SuitabilityCase)
    (nonexpress : NonexpressQualityDefect c)
    (noExpress : ¬ ExpressValidityDefect c) :
    RescindableForNonexpressDefectByCanon149p2 c :=
  ⟨nonexpress, noExpress⟩

theorem nonexpress_defect_is_valid_against_this_defect_but_rescindable
    (c : SuitabilityCase)
    (nonexpress : NonexpressQualityDefect c)
    (noExpress : ¬ ExpressValidityDefect c) :
    ValidAgainstNonexpressQualityDefectByCanon149p2 c ∧
      RescindableForNonexpressDefectByCanon149p2 c :=
  ⟨.nonexpressOnly nonexpress noExpress, ⟨nonexpress, noExpress⟩⟩

theorem express_invalidity_and_nonexpress_rescission_routes_are_disjoint
    (c : SuitabilityCase)
    (invalid : InvalidForExpressQualityDefectByCanon149p2 c) :
    ¬ RescindableForNonexpressDefectByCanon149p2 c := by
  intro rescindable
  cases invalid with
  | express defect => exact rescindable.2 defect

theorem competent_decree_can_rescind_nonexpress_quality_defect
    (c : RescissionCase)
    (defect : RescindableForNonexpressDefectByCanon149p2 c.suitability)
    (decree : c.competentAuthorityDecree c.decision
      c.suitability.provision.office.identity) :
    RescissionRouteByCanon149p2 c :=
  .competentDecree defect decree

theorem simoniacal_provision_invalid_independently_of_qualities
    (c : SuitabilityCase)
    (simony : c.simonyInProvision c.provisionAct)
    (_allQualities : AllRequiredQualitiesPresent c) :
    InvalidForSimonyByCanon149p3 c :=
  .simony simony

theorem missing_communion_blocks_promotion
    (c : SuitabilityCase)
    (notCommunion : ¬ c.inChurchCommunion c.provision.candidate c.assessmentTime) :
    ¬ PromotableByCanon149p1 c := by
  intro promotable
  exact notCommunion promotable.1

end CanonLaw.Stage4.OfficeSuitability
