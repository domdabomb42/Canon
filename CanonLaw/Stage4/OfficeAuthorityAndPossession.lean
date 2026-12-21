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
  proposedProvision : ActId
  assessment : Instant
  mayErect : SubjectId → OfficeId → Instant → Prop
  mayChange : SubjectId → OfficeId → Instant → Prop
  maySuppress : SubjectId → OfficeId → Instant → Prop
  selectedException : Option WitnessId
  applicableProvisionLaw : WitnessId → ActId → SubjectId → OfficeId → Instant → Prop
  establishesOtherwise : WitnessId → ActId → SubjectId → OfficeId → Prop
  exceptionSurveyComplete : Prop

def HasCanon148Exception (c : OfficeStructuralAuthority) : Prop :=
  ∃ witness,
    c.applicableProvisionLaw witness c.proposedProvision c.provision.authority
      c.provision.office.identity c.assessment ∧
    c.establishesOtherwise witness c.proposedProvision c.provision.authority
      c.provision.office.identity

inductive CompetentToProvideByCanon148
    (c : OfficeStructuralAuthority) : Prop where
  | structuralAuthority :
      c.mayErect c.provision.authority c.provision.office.identity c.assessment →
      c.mayChange c.provision.authority c.provision.office.identity c.assessment →
      c.maySuppress c.provision.authority c.provision.office.identity c.assessment →
      c.exceptionSurveyComplete →
      ¬ HasCanon148Exception c →
      CompetentToProvideByCanon148 c

theorem structural_authority_without_exception_may_provide
    (c : OfficeStructuralAuthority)
    (erect : c.mayErect c.provision.authority c.provision.office.identity c.assessment)
    (change : c.mayChange c.provision.authority c.provision.office.identity c.assessment)
    (suppress : c.maySuppress c.provision.authority c.provision.office.identity c.assessment)
    (survey : c.exceptionSurveyComplete)
    (noException : ¬ HasCanon148Exception c) :
    CompetentToProvideByCanon148 c :=
  .structuralAuthority erect change suppress survey noException

theorem applicable_other_provision_blocks_canon148_default
    (c : OfficeStructuralAuthority)
    (exception : HasCanon148Exception c) :
    ¬ CompetentToProvideByCanon148 c := by
  intro competent
  cases competent with
  | structuralAuthority _ _ _ _ noException => exact noException exception

structure IllegitimatePossessionCase where
  provision : OfficeProvision
  facts : CoherentFacts
  proposedConferral : ActId
  conferralTime : Instant
  vacantByLaw : OfficeId → Instant → Prop
  identifiedVacancy : vacantByLaw provision.office.identity conferralTime
  vacancyCoherent : vacantByLaw provision.office.identity conferralTime → provision.officeVacant
  possessor : PhysicalPersonId
  possesses : PhysicalPersonId → OfficeId → Instant → Prop
  actualPossession : possesses possessor provision.office.identity conferralTime
  legitimatePossession : PhysicalPersonId → OfficeId → Instant → Prop
  illegitimate : ¬ legitimatePossession possessor provision.office.identity conferralTime
  declaration : ActId
  declarationEvent : Event
  declarationActor : SubjectId
  properDeclarationIssuedBy : ActId → SubjectId → PhysicalPersonId → OfficeId → Instant → Prop
  declarationEventLink : facts.actEvent declaration = some declarationEvent.id
  declarationOccurred : eventCoherent facts declarationEvent
  actualDeclarationActor : facts.facts.participant declaration declarationActor .actor
  declarationPrecedes : ActId → ActId → Prop
  conferralLetter : String
  letterOf : String → ActId → OfficeId → PhysicalPersonId → SubjectId → Prop
  mentionsDeclaration : String → ActId → Prop

def PriorDeclarationByCanon154 (c : IllegitimatePossessionCase) : Prop :=
  c.properDeclarationIssuedBy c.declaration c.declarationActor c.possessor
    c.provision.office.identity c.declarationEvent.occurredAt ∧
  c.declarationPrecedes c.declaration c.proposedConferral ∧
  c.declarationEvent.occurredAt.tick ≤ c.conferralTime.tick

/-- The permission concerns this proposed conferral and its letter; it does
not entail that conferral of the office actually occurred. -/
inductive MayConferDespitePossessionByCanon154
    (c : IllegitimatePossessionCase) : Prop where
  | declaredAndMentioned :
      PriorDeclarationByCanon154 c →
      c.letterOf c.conferralLetter c.proposedConferral c.provision.office.identity
        c.provision.candidate c.provision.authority →
      c.mentionsDeclaration c.conferralLetter c.declaration →
      MayConferDespitePossessionByCanon154 c

theorem lawful_vacancy_and_documented_declaration_allow_conferral
    (c : IllegitimatePossessionCase)
    (declaration : PriorDeclarationByCanon154 c)
    (letter : c.letterOf c.conferralLetter c.proposedConferral c.provision.office.identity
      c.provision.candidate c.provision.authority)
    (mentioned : c.mentionsDeclaration c.conferralLetter c.declaration) :
    MayConferDespitePossessionByCanon154 c :=
  .declaredAndMentioned declaration letter mentioned

theorem absent_declaration_mention_blocks_canon154_route
    (c : IllegitimatePossessionCase)
    (notMentioned : ¬ c.mentionsDeclaration c.conferralLetter c.declaration) :
    ¬ MayConferDespitePossessionByCanon154 c := by
  intro permission
  cases permission with
  | declaredAndMentioned _ _ mentioned => exact notMentioned mentioned

theorem legal_vacancy_survives_illegitimate_factual_possession
    (c : IllegitimatePossessionCase) : c.provision.officeVacant :=
  c.vacancyCoherent c.identifiedVacancy

end CanonLaw.Stage4.OfficeAuthorityAndPossession
