import CanonLaw.Stage4.Offices
import CanonLaw.Sources.Identity

/-! Cc.148 and 154, local witness in
`data/processed/reconciled-candidate-inventory.json`. Institutional
competence, factual possession, vacancy by law, declarations and writings
remain distinct. -/
namespace CanonLaw.Stage4.OfficeAuthorityAndPossession

open CanonLaw.Ontology
open CanonLaw.Stage4.Offices

structure OfficeStructuralAuthority where
  provision : OfficeProvision
  mayErect : SubjectId → OfficeId → Prop
  mayChange : SubjectId → OfficeId → Prop
  maySuppress : SubjectId → OfficeId → Prop
  selectedException : Option WitnessId
  expresslyAssignsProvisionElsewhere : WitnessId → OfficeId → Prop
  exceptionSurveyComplete : Prop

def HasCanon148Exception (c : OfficeStructuralAuthority) : Prop :=
  ∃ witness, c.selectedException = some witness ∧
    c.expresslyAssignsProvisionElsewhere witness c.provision.office.identity

inductive CompetentToProvideByCanon148
    (c : OfficeStructuralAuthority) : Prop where
  | structuralAuthority :
      c.mayErect c.provision.authority c.provision.office.identity →
      c.mayChange c.provision.authority c.provision.office.identity →
      c.maySuppress c.provision.authority c.provision.office.identity →
      c.exceptionSurveyComplete →
      ¬ HasCanon148Exception c →
      CompetentToProvideByCanon148 c

theorem structural_authority_without_exception_may_provide
    (c : OfficeStructuralAuthority)
    (erect : c.mayErect c.provision.authority c.provision.office.identity)
    (change : c.mayChange c.provision.authority c.provision.office.identity)
    (suppress : c.maySuppress c.provision.authority c.provision.office.identity)
    (survey : c.exceptionSurveyComplete)
    (noException : ¬ HasCanon148Exception c) :
    CompetentToProvideByCanon148 c :=
  .structuralAuthority erect change suppress survey noException

theorem express_other_provision_blocks_canon148_default
    (c : OfficeStructuralAuthority)
    (exception : HasCanon148Exception c) :
    ¬ CompetentToProvideByCanon148 c := by
  intro competent
  cases competent with
  | structuralAuthority _ _ _ _ noException => exact noException exception

structure IllegitimatePossessionCase where
  provision : OfficeProvision
  vacantByLaw : OfficeId → Prop
  identifiedVacancy : vacantByLaw provision.office.identity
  vacancyCoherent : vacantByLaw provision.office.identity → provision.officeVacant
  possessor : PhysicalPersonId
  possesses : PhysicalPersonId → OfficeId → Prop
  actualPossession : possesses possessor provision.office.identity
  legitimatePossession : PhysicalPersonId → OfficeId → Prop
  illegitimate : ¬ legitimatePossession possessor provision.office.identity
  declaration : ActId
  properlyDeclaresIllegitimate : ActId → PhysicalPersonId → OfficeId → Prop
  conferralLetter : String
  letterOf : String → OfficeId → PhysicalPersonId → Prop
  mentionsDeclaration : String → ActId → Prop

/-- C.154's additional route permits provision despite factual occupation
only after the illegitimacy has been properly declared and the declaration
has been mentioned in the identified conferral letter. -/
inductive MayConferDespitePossessionByCanon154
    (c : IllegitimatePossessionCase) : Prop where
  | declaredAndMentioned :
      c.properlyDeclaresIllegitimate c.declaration c.possessor
        c.provision.office.identity →
      c.letterOf c.conferralLetter c.provision.office.identity
        c.provision.candidate →
      c.mentionsDeclaration c.conferralLetter c.declaration →
      MayConferDespitePossessionByCanon154 c

theorem lawful_vacancy_and_documented_declaration_allow_conferral
    (c : IllegitimatePossessionCase)
    (declaration : c.properlyDeclaresIllegitimate c.declaration
      c.possessor c.provision.office.identity)
    (letter : c.letterOf c.conferralLetter c.provision.office.identity
      c.provision.candidate)
    (mentioned : c.mentionsDeclaration c.conferralLetter c.declaration) :
    MayConferDespitePossessionByCanon154 c :=
  .declaredAndMentioned declaration letter mentioned

theorem absent_declaration_mention_blocks_canon154_route
    (c : IllegitimatePossessionCase)
    (notMentioned : ¬ c.mentionsDeclaration
      c.conferralLetter c.declaration) :
    ¬ MayConferDespitePossessionByCanon154 c := by
  intro permission
  cases permission with
  | declaredAndMentioned _ _ mentioned => exact notMentioned mentioned

theorem legal_vacancy_survives_illegitimate_factual_possession
    (c : IllegitimatePossessionCase) : c.provision.officeVacant :=
  c.vacancyCoherent c.identifiedVacancy

end CanonLaw.Stage4.OfficeAuthorityAndPossession
