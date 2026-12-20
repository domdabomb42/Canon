import CanonLaw.Stage4.AdministrativeActs
import CanonLaw.Stage4.Governance

/-! Cc.64–65, local witness in
`data/processed/reconciled-candidate-inventory.json`. Identified denial and
grant events, authority roles, disclosure, reasons and consent are distinct.
These are specific invalidity and petition limits, not a general rescript
validity calculus. -/
namespace CanonLaw.Stage4.RescriptDenialHistory

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

structure FavorDenialRecord where
  favor : String
  beneficiary : SubjectId
  denialEvent : EventId
  deniedAt : Instant
  denier : SubjectId
  facts : CoherentFacts
  denialOccurred : facts.facts.eventOccurred denialEvent deniedAt
  deniesFavor : EventId → SubjectId → SubjectId → String → Prop
  actualDenial : deniesFavor denialEvent denier beneficiary favor

structure FavorDenialHistory extends FavorDenialRecord where
  grant : SingularAct
  grantToBeneficiary : grant.beneficiary = beneficiary
  denialBeforeGrant : deniedAt.tick < grant.issuedAt.tick
  grantsFavor : ActId → String → Prop
  proposedGrant : grantsFavor grant.identity favor

structure CurialDenialCase where
  history : FavorDenialHistory
  initialDicastery : InstitutionId
  denyingDicastery : InstitutionId
  grantInstitution : InstitutionId
  isRomanCuriaDicastery : InstitutionId → Prop
  deniedByDicastery : isRomanCuriaDicastery denyingDicastery
  initialIsDicastery : isRomanCuriaDicastery initialDicastery
  denierActsFor : SubjectId → InstitutionId → Prop
  identifiedDenier : denierActsFor history.denier denyingDicastery
  grantorActsFor : SubjectId → InstitutionId → Prop
  identifiedGrantor : grantorActsFor history.grant.issuer grantInstitution
  matterInitiatedAt : String → SubjectId → InstitutionId → Prop
  identifiedInitial : matterInitiatedAt history.favor history.beneficiary initialDicastery
  belowRomanPontiff : InstitutionId → Prop
  competentForGrant : InstitutionId → ActId → Prop
  assentedToOtherGrant : InstitutionId → ActId → Prop
  penitentiary : InstitutionId
  forum : Governance.Forum
  penitentiaryInternalFaculty : ActId → Prop

def PenitentiaryInternalException (c : CurialDenialCase) : Prop :=
  c.grantInstitution = c.penitentiary ∧ c.forum = .internal ∧
    c.penitentiaryInternalFaculty c.history.grant.identity

def CoveredOtherGrantor (c : CurialDenialCase) : Prop :=
  c.grantInstitution ≠ c.denyingDicastery ∧
    (c.isRomanCuriaDicastery c.grantInstitution ∨
      (c.belowRomanPontiff c.grantInstitution ∧
        c.competentForGrant c.grantInstitution c.history.grant.identity))

inductive InvalidByCanon64 (c : CurialDenialCase) : Prop where
  | unauthorizedOtherGrant :
      CoveredOtherGrantor c →
      ¬ c.assentedToOtherGrant c.initialDicastery c.history.grant.identity →
      ¬ PenitentiaryInternalException c →
      InvalidByCanon64 c

theorem other_lower_authority_without_initial_dicastery_assent_invalid
    (c : CurialDenialCase)
    (other : CoveredOtherGrantor c)
    (noAssent : ¬ c.assentedToOtherGrant
      c.initialDicastery c.history.grant.identity)
    (noException : ¬ PenitentiaryInternalException c) :
    InvalidByCanon64 c :=
  .unauthorizedOtherGrant other noAssent noException

theorem penitentiary_internal_exception_blocks_this_canon64_route
    (c : CurialDenialCase)
    (exception : PenitentiaryInternalException c) :
    ¬ InvalidByCanon64 c := by
  intro invalid
  cases invalid with
  | unauthorizedOtherGrant _ _ noException => exact noException exception

inductive LocalAuthorityRole where
  | diocesanBishop | vicarGeneral | episcopalVicar | otherOrdinary
  deriving DecidableEq

/-- A request after a denial can be considered before any further grant. -/
structure LocalPetitionCase where
  denial : FavorDenialRecord
  otherGrantor : SubjectId
  ownOrdinaryOf : SubjectId → SubjectId → Prop
  otherOrdinary : SubjectId → Prop
  petition : ActId
  mentionsDenial : ActId → EventId → Prop

structure LocalDenialCase where
  history : FavorDenialHistory
  denierRole : LocalAuthorityRole
  grantorRole : LocalAuthorityRole
  roleAt : SubjectId → LocalAuthorityRole → Instant → Prop
  denierHeldRole : roleAt history.denier denierRole history.deniedAt
  grantorHeldRole : roleAt history.grant.issuer grantorRole history.grant.issuedAt
  bishopOfAt : SubjectId → SubjectId → Instant → Prop
  ownOrdinaryOf : SubjectId → SubjectId → Prop
  otherOrdinary : SubjectId → Prop
  petition : ActId
  petitionsFrom : ActId → SubjectId → SubjectId → String → Prop
  actualPetition : petitionsFrom petition history.grant.issuer history.beneficiary history.favor
  petitionAt : Instant
  denialBeforePetition : history.deniedAt.tick < petitionAt.tick
  petitionBeforeGrant : petitionAt.tick ≤ history.grant.issuedAt.tick
  mentionsDenial : ActId → EventId → Prop
  denialMentionedBeforeGrant : ActId → EventId → Prop
  petitionMentionCounts : mentionsDenial petition history.denialEvent →
    denialMentionedBeforeGrant history.grant.identity history.denialEvent
  obtainedDenialReasonsBeforeGrant : SubjectId → SubjectId → EventId → ActId → Prop
  bishopConsentsBeforeGrant : SubjectId → ActId → Prop

def LocalDenialCase.petitionCase (c : LocalDenialCase) : LocalPetitionCase :=
  { denial := c.history.toFavorDenialRecord
    otherGrantor := c.history.grant.issuer
    ownOrdinaryOf := c.ownOrdinaryOf
    otherOrdinary := c.otherOrdinary
    petition := c.petition
    mentionsDenial := c.mentionsDenial }

def VicarRole : LocalAuthorityRole → Prop
  | .vicarGeneral | .episcopalVicar => True
  | _ => False

/-- P.1 distinguishes the petition disclosure duty from the additional
reasons prerequisite for a grant after disclosure. -/
def Canon65p1PetitionAllowed (c : LocalPetitionCase) : Prop :=
  c.ownOrdinaryOf c.denial.beneficiary c.denial.denier ∧
    c.otherOrdinary c.otherGrantor ∧
    c.denial.denier ≠ c.otherGrantor ∧
    c.mentionsDenial c.petition c.denial.denialEvent

def Canon65p1GrantPrerequisites (c : LocalDenialCase) : Prop :=
  Canon65p1PetitionAllowed c.petitionCase ∧
    c.obtainedDenialReasonsBeforeGrant c.history.grant.issuer c.history.denier c.history.denialEvent
      c.history.grant.identity

theorem own_ordinary_denial_must_be_mentioned_in_new_petition
    (c : LocalPetitionCase)
    (allowed : Canon65p1PetitionAllowed c) :
    c.mentionsDenial c.petition c.denial.denialEvent :=
  allowed.2.2.2

theorem disclosed_denial_without_reasons_does_not_permit_grant
    (c : LocalDenialCase)
    (noReasons : ¬ c.obtainedDenialReasonsBeforeGrant
      c.history.grant.issuer c.history.denier c.history.denialEvent c.history.grant.identity) :
    ¬ Canon65p1GrantPrerequisites c := by
  intro grant
  exact noReasons grant.2

def SameBishopAtRelevantTimes (c : LocalDenialCase) : Prop :=
  ∃ bishop, c.bishopOfAt c.history.denier bishop c.history.deniedAt ∧
    c.bishopOfAt c.history.grant.issuer bishop c.history.grant.issuedAt

inductive InvalidByCanon65p2 (c : LocalDenialCase) : Prop where
  | otherVicar :
      VicarRole c.denierRole → VicarRole c.grantorRole →
      c.history.denier ≠ c.history.grant.issuer →
      SameBishopAtRelevantTimes c →
      InvalidByCanon65p2 c

theorem another_vicar_of_same_bishop_cannot_grant_even_with_reasons
    (c : LocalDenialCase)
    (denierVicar : VicarRole c.denierRole)
    (grantorVicar : VicarRole c.grantorRole)
    (different : c.history.denier ≠ c.history.grant.issuer)
    (same : SameBishopAtRelevantTimes c)
    (_reasons : c.obtainedDenialReasonsBeforeGrant
      c.history.grant.issuer c.history.denier c.history.denialEvent c.history.grant.identity) :
    InvalidByCanon65p2 c :=
  .otherVicar denierVicar grantorVicar different same

inductive InvalidByCanon65p3 (c : LocalDenialCase) : Prop where
  | vicarToBishopUndisclosed :
      VicarRole c.denierRole →
      c.grantorRole = .diocesanBishop →
      c.bishopOfAt c.history.denier c.history.grant.issuer c.history.deniedAt →
      ¬ c.denialMentionedBeforeGrant c.history.grant.identity c.history.denialEvent →
      InvalidByCanon65p3 c
  | bishopToVicarWithoutConsent :
      c.denierRole = .diocesanBishop →
      VicarRole c.grantorRole →
      c.bishopOfAt c.history.grant.issuer c.history.denier c.history.grant.issuedAt →
      ¬ c.bishopConsentsBeforeGrant c.history.denier c.history.grant.identity →
      InvalidByCanon65p3 c

theorem undisclosed_vicar_denial_invalidates_later_bishop_grant
    (c : LocalDenialCase)
    (vicar : VicarRole c.denierRole)
    (bishop : c.grantorRole = .diocesanBishop)
    (ofBishop : c.bishopOfAt c.history.denier c.history.grant.issuer c.history.deniedAt)
    (notMentioned : ¬ c.denialMentionedBeforeGrant c.history.grant.identity c.history.denialEvent) :
    InvalidByCanon65p3 c :=
  .vicarToBishopUndisclosed vicar bishop ofBishop notMentioned

theorem bishop_denial_needs_consent_for_vicar_grant_even_if_disclosed
    (c : LocalDenialCase)
    (bishop : c.denierRole = .diocesanBishop)
    (vicar : VicarRole c.grantorRole)
    (ofBishop : c.bishopOfAt c.history.grant.issuer c.history.denier c.history.grant.issuedAt)
    (noConsent : ¬ c.bishopConsentsBeforeGrant c.history.denier c.history.grant.identity)
    (_mentioned : c.denialMentionedBeforeGrant c.history.grant.identity c.history.denialEvent) :
    InvalidByCanon65p3 c :=
  .bishopToVicarWithoutConsent bishop vicar ofBishop noConsent

end CanonLaw.Stage4.RescriptDenialHistory
