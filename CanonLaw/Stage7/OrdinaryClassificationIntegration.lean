import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookI.Canon134
import CanonLaw.BookII.Canon368

/-! Stage 7 Book I/II bridge for one identified jurisdiction. An equivalent
Church head is an ordinary category under c.134 §1; c.368's particular-Church
analogy is separately gated by contrary indication. -/
namespace CanonLaw.Stage7.OrdinaryClassificationIntegration

open CanonLaw.Ontology

structure ChurchJurisdictionCase where
  jurisdiction : JurisdictionId
  event : EventId
  pope : Bool
  diocesanBishop : Bool
  equivalentChurchHead : Bool
  generalOrdinaryExecutive : Bool
  majorSuperiorPontificalClerical : Bool
  ownMembers : Bool
  superiorOrdinaryExecutive : Bool
  contraryIndication : Bool

def OrdinaryByCanon134 (c : ChurchJurisdictionCase) : Bool :=
  CanonLaw.BookI.Canon134.ordinaryClassification
    c.pope c.diocesanBishop c.equivalentChurchHead
    c.generalOrdinaryExecutive c.majorSuperiorPontificalClerical
    c.ownMembers c.superiorOrdinaryExecutive

def ParticularChurchAnalogueByCanon368 (c : ChurchJurisdictionCase) : Bool :=
  CanonLaw.BookII.Canon368.particularChurchAnalogue
    c.equivalentChurchHead c.contraryIndication

/-- With an equivalent Church head and no contrary indication, the same
jurisdiction satisfies both c.134 ordinary classification and c.368's
particular-Church analogy. -/
theorem equivalent_head_positive_joint_classification
    (c : ChurchJurisdictionCase)
    (equivalent : c.equivalentChurchHead = true)
    (noContrary : c.contraryIndication = false) :
    OrdinaryByCanon134 c = true ∧
      ParticularChurchAnalogueByCanon368 c = true := by
  constructor
  · simp [OrdinaryByCanon134,
      CanonLaw.BookI.Canon134.ordinaryClassification, equivalent]
  · simp [ParticularChurchAnalogueByCanon368,
      CanonLaw.BookII.Canon368.particularChurchAnalogue, equivalent,
      noContrary]

/-- A contrary indication blocks c.368's default analogy without erasing the
c.134 ordinary classification of the same equivalent Church head. -/
theorem contrary_indication_blocks_only_default_analogy
    (c : ChurchJurisdictionCase)
    (equivalent : c.equivalentChurchHead = true)
    (contrary : c.contraryIndication = true) :
    OrdinaryByCanon134 c = true ∧
      ParticularChurchAnalogueByCanon368 c = false := by
  constructor
  · simp [OrdinaryByCanon134,
      CanonLaw.BookI.Canon134.ordinaryClassification, equivalent]
  · simp [ParticularChurchAnalogueByCanon368,
      CanonLaw.BookII.Canon368.particularChurchAnalogue, equivalent,
      contrary]

/-- Concrete joint classification case. -/
theorem equivalent_head_positive_case :
    let c : ChurchJurisdictionCase := {
      jurisdiction := ⟨"church-jurisdiction-1"⟩
      event := ⟨"classification-event-1"⟩
      pope := false
      diocesanBishop := false
      equivalentChurchHead := true
      generalOrdinaryExecutive := false
      majorSuperiorPontificalClerical := false
      ownMembers := false
      superiorOrdinaryExecutive := false
      contraryIndication := false
    }
    OrdinaryByCanon134 c = true ∧
      ParticularChurchAnalogueByCanon368 c = true := by
  decide

end CanonLaw.Stage7.OrdinaryClassificationIntegration
