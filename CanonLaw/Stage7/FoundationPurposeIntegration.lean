import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookI.Canon114
import CanonLaw.BookV.Canon1303

/-! Stage 7 Book I/V bridge for one proposed autonomous foundation. The
c.114 ecclesial-purpose gate supplies c.1303's `purposeUnder114p2` input;
competent erection as a juridic person remains an explicit separate fact. -/
namespace CanonLaw.Stage7.FoundationPurposeIntegration

open CanonLaw.Ontology

structure FoundationPurposeCase where
  foundation : JuridicPersonId
  erection : EventId
  aggregateOfThings : Bool
  ecclesialMission : Bool
  transcendsIndividuals : Bool
  piety : Bool
  apostolate : Bool
  charity : Bool
  competentErectionAsJuridicPerson : Bool

def EcclesialPurposeByCanon114 (c : FoundationPurposeCase) : Bool :=
  CanonLaw.BookI.Canon114.ecclesialPurposeGate c.aggregateOfThings
    c.ecclesialMission c.transcendsIndividuals c.piety c.apostolate c.charity

def AutonomousFoundationClassByCanon1303
    (c : FoundationPurposeCase) : Bool :=
  CanonLaw.BookV.Canon1303.autonomousFoundationClass c.aggregateOfThings
    (EcclesialPurposeByCanon114 c) c.competentErectionAsJuridicPerson

/-- The c.114 ecclesial-purpose predicate supplies the c.1303 purpose input
for the same proposed foundation, conditional on an explicit competent-
erection fact. -/
theorem canon114_purpose_derives_canon1303_purpose_input
    (c : FoundationPurposeCase)
    (aggregate : c.aggregateOfThings = true)
    (mission : c.ecclesialMission = true)
    (transcendent : c.transcendsIndividuals = true)
    (pious : c.piety = true)
    (erected : c.competentErectionAsJuridicPerson = true) :
    EcclesialPurposeByCanon114 c = true ∧
      AutonomousFoundationClassByCanon1303 c = true := by
  simp [EcclesialPurposeByCanon114,
    CanonLaw.BookI.Canon114.ecclesialPurposeGate,
    AutonomousFoundationClassByCanon1303,
    CanonLaw.BookV.Canon1303.autonomousFoundationClass, aggregate,
    mission, transcendent, pious, erected]

/-- Competent erection alone does not classify an aggregate as an autonomous
foundation when the c.114 ecclesial-purpose gate fails. -/
theorem competent_erection_without_ecclesial_purpose_is_insufficient
    (c : FoundationPurposeCase)
    (aggregate : c.aggregateOfThings = true)
    (mission : c.ecclesialMission = true)
    (notTranscendent : c.transcendsIndividuals = false)
    (erected : c.competentErectionAsJuridicPerson = true) :
    EcclesialPurposeByCanon114 c = false ∧
      AutonomousFoundationClassByCanon1303 c = false := by
  simp [EcclesialPurposeByCanon114,
    CanonLaw.BookI.Canon114.ecclesialPurposeGate,
    AutonomousFoundationClassByCanon1303,
    CanonLaw.BookV.Canon1303.autonomousFoundationClass, aggregate,
    mission, notTranscendent, erected]

/-- Concrete purpose and erection witness. -/
theorem autonomous_foundation_positive_case :
    let c : FoundationPurposeCase := {
      foundation := ⟨"foundation-1"⟩
      erection := ⟨"foundation-erection-1"⟩
      aggregateOfThings := true
      ecclesialMission := true
      transcendsIndividuals := true
      piety := true
      apostolate := false
      charity := false
      competentErectionAsJuridicPerson := true
    }
    EcclesialPurposeByCanon114 c = true ∧
      AutonomousFoundationClassByCanon1303 c = true := by
  decide

end CanonLaw.Stage7.FoundationPurposeIntegration
