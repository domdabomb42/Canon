import CanonLaw.Stage4.AdministrativeActs

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
cc.48–49. These definitions identify a particular administrative decision
and a personal directive; they make no claim that an unsupported directive is
legitimate. -/
namespace CanonLaw.Stage4.DecreesAndPrecepts

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

inductive DecreeContent where
  | decision (matter : String)
  | provision (matter : String)

structure DecreeCase where
  act : SingularAct
  isDecree : IsSingularDecreeKind act
  executiveAuthorityAt : SubjectId → Instant → Prop
  naturallyPresupposesPetition : ActId → Prop
  caseId : String
  particularCase : String → Prop
  particular : particularCase caseId
  content : DecreeContent
  contentOf : ActId → String → DecreeContent → Prop
  actualContent : contentOf act.identity caseId content
  accordingToLaw : ActId → Prop
  lawfullyIssued : accordingToLaw act.identity

def Canon48SingularDecree (c : DecreeCase) : Prop :=
  c.act.issuerCompetent ∧ IsSingularDecreeKind c.act ∧
  c.particularCase c.caseId ∧
  c.contentOf c.act.identity c.caseId c.content ∧
  c.accordingToLaw c.act.identity ∧
  c.executiveAuthorityAt c.act.issuer c.act.issuedAt ∧
  ¬ c.naturallyPresupposesPetition c.act.identity

theorem competent_particular_decision_is_canon48_decree (c : DecreeCase)
    (competent : c.act.issuerCompetent)
    (executive : c.executiveAuthorityAt c.act.issuer c.act.issuedAt)
    (notPresupposed : ¬ c.naturallyPresupposesPetition c.act.identity) :
    Canon48SingularDecree c :=
  ⟨competent, c.isDecree, c.particular, c.actualContent, c.lawfullyIssued,
    executive, notPresupposed⟩

theorem incompetent_issuer_does_not_meet_canon48 (c : DecreeCase)
    (incompetent : ¬ c.act.issuerCompetent) :
    ¬ Canon48SingularDecree c := by
  intro h
  exact incompetent h.1

inductive DirectedConduct where | doAct | omitAct

/-- A c.49 precept is a particular decree with identified addressees,
conduct and an objective binding relation. The norm urged may be an
observance of law, but c.49 does not require that every precept be such an
observance. -/
structure PreceptCase where
  decree : DecreeCase
  addressees : List SubjectId
  nonempty : addressees ≠ []
  distinct : addressees.Nodup
  conduct : DirectedConduct
  object : String
  objectSpecific : String → Prop
  specific : objectSpecific object
  directlyEnjoined : ActId → SubjectId → DirectedConduct → String → Prop
  enjoinsEach : ∀ p ∈ addressees,
    directlyEnjoined decree.act.identity p conduct object
  legitimate : ActId → Prop
  legitimation : legitimate decree.act.identity
  urgesLawObservance : Prop

def Canon49SingularPrecept (c : PreceptCase) : Prop :=
  Canon48SingularDecree c.decree ∧
  (∀ p, p ∈ c.addressees ↔
    c.directlyEnjoined c.decree.act.identity p c.conduct c.object) ∧
  c.objectSpecific c.object ∧ c.legitimate c.decree.act.identity

theorem lawful_precept_is_particular_decree (c : PreceptCase)
    (competent : c.decree.act.issuerCompetent)
    (executive : c.decree.executiveAuthorityAt c.decree.act.issuer c.decree.act.issuedAt)
    (notPresupposed : ¬ c.decree.naturallyPresupposesPetition c.decree.act.identity)
    (onlyListed : ∀ p, c.directlyEnjoined c.decree.act.identity p c.conduct c.object →
      p ∈ c.addressees) :
    Canon49SingularPrecept c ∧ Canon48SingularDecree c.decree := by
  have decree := competent_particular_decision_is_canon48_decree c.decree competent executive notPresupposed
  exact ⟨⟨decree, fun p => ⟨c.enjoinsEach p, onlyListed p⟩,
    c.specific, c.legitimation⟩, decree⟩

theorem precept_applies_only_to_recorded_addressees (c : PreceptCase)
    (qualified : Canon49SingularPrecept c)
    (p : SubjectId) (notListed : p ∉ c.addressees) :
    ¬ c.directlyEnjoined c.decree.act.identity p c.conduct c.object :=
  fun enjoined => notListed ((qualified.2.1 p).2 enjoined)

end CanonLaw.Stage4.DecreesAndPrecepts
