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

structure FavorDenialHistory where
  favor : String
  beneficiary : SubjectId
  denialEvent : EventId
  deniedAt : Instant
  denier : SubjectId
  grant : SingularAct
  grantToBeneficiary : grant.beneficiary = beneficiary
  denialBeforeGrant : deniedAt.tick < grant.issuedAt.tick
  facts : CoherentFacts
  denialOccurred : facts.facts.eventOccurred denialEvent deniedAt
  deniesFavor : EventId → SubjectId → String → Prop
  actualDenial : deniesFavor denialEvent denier favor
  grantsFavor : ActId → String → Prop
  proposedGrant : grantsFavor grant.identity favor

structure CurialDenialCase where
  history : FavorDenialHistory
  initialDicastery : InstitutionId
  denyingDicastery : InstitutionId
  grantInstitution : InstitutionId
  isDicastery : InstitutionId → Prop
  deniedByDicastery : isDicastery denyingDicastery
  denierActsFor : SubjectId → InstitutionId → Prop
  identifiedDenier : denierActsFor history.denier denyingDicastery
  grantorActsFor : SubjectId → InstitutionId → Prop
  identifiedGrantor : grantorActsFor history.grant.issuer grantInstitution
  matterInitiatedAt : String → InstitutionId → Prop
  identifiedInitial : matterInitiatedAt history.favor initialDicastery
  belowRomanPontiff : InstitutionId → Prop
  assentedToOtherGrant : InstitutionId → ActId → Prop
  penitentiary : InstitutionId
  forum : Governance.Forum

def PenitentiaryInternalException (c : CurialDenialCase) : Prop :=
  c.grantInstitution = c.penitentiary ∧ c.forum = .internal

def CoveredOtherGrantor (c : CurialDenialCase) : Prop :=
  c.grantInstitution ≠ c.denyingDicastery ∧
    (c.isDicastery c.grantInstitution ∨
      c.belowRomanPontiff c.grantInstitution)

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

structure LocalDenialCase where
  history : FavorDenialHistory
  denierRole : LocalAuthorityRole
  grantorRole : LocalAuthorityRole
  bishopOf : SubjectId → SubjectId → Prop
  sameBishop : SubjectId → SubjectId → Prop
  ownOrdinaryOf : SubjectId → SubjectId → Prop
  otherOrdinary : SubjectId → Prop
  petition : ActId
  petitionsFrom : ActId → SubjectId → Prop
  actualPetition : petitionsFrom petition history.grant.issuer
  mentionsDenial : ActId → EventId → Prop
  obtainedDenialReasons : SubjectId → EventId → Prop
  bishopConsents : SubjectId → ActId → Prop

def VicarRole : LocalAuthorityRole → Prop
  | .vicarGeneral | .episcopalVicar => True
  | _ => False

/-- P.1 distinguishes the petition disclosure duty from the additional
reasons prerequisite for a grant after disclosure. -/
def Canon65p1PetitionAllowed (c : LocalDenialCase) : Prop :=
  c.ownOrdinaryOf c.history.beneficiary c.history.denier ∧
    c.otherOrdinary c.history.grant.issuer ∧
    c.history.denier ≠ c.history.grant.issuer ∧
    c.mentionsDenial c.petition c.history.denialEvent

def Canon65p1GrantPrerequisites (c : LocalDenialCase) : Prop :=
  Canon65p1PetitionAllowed c ∧
    c.obtainedDenialReasons c.history.grant.issuer c.history.denialEvent

theorem own_ordinary_denial_must_be_mentioned_in_new_petition
    (c : LocalDenialCase)
    (allowed : Canon65p1PetitionAllowed c) :
    c.mentionsDenial c.petition c.history.denialEvent :=
  allowed.2.2.2

theorem disclosed_denial_without_reasons_does_not_permit_grant
    (c : LocalDenialCase)
    (noReasons : ¬ c.obtainedDenialReasons
      c.history.grant.issuer c.history.denialEvent) :
    ¬ Canon65p1GrantPrerequisites c := by
  intro grant
  exact noReasons grant.2

inductive InvalidByCanon65p2 (c : LocalDenialCase) : Prop where
  | otherVicar :
      VicarRole c.denierRole → VicarRole c.grantorRole →
      c.history.denier ≠ c.history.grant.issuer →
      c.sameBishop c.history.denier c.history.grant.issuer →
      InvalidByCanon65p2 c

theorem another_vicar_of_same_bishop_cannot_grant_even_with_reasons
    (c : LocalDenialCase)
    (denierVicar : VicarRole c.denierRole)
    (grantorVicar : VicarRole c.grantorRole)
    (different : c.history.denier ≠ c.history.grant.issuer)
    (same : c.sameBishop c.history.denier c.history.grant.issuer)
    (_reasons : c.obtainedDenialReasons
      c.history.grant.issuer c.history.denialEvent) :
    InvalidByCanon65p2 c :=
  .otherVicar denierVicar grantorVicar different same

inductive InvalidByCanon65p3 (c : LocalDenialCase) : Prop where
  | vicarToBishopUndisclosed :
      VicarRole c.denierRole →
      c.grantorRole = .diocesanBishop →
      c.bishopOf c.history.denier c.history.grant.issuer →
      ¬ c.mentionsDenial c.petition c.history.denialEvent →
      InvalidByCanon65p3 c
  | bishopToVicarWithoutConsent :
      c.denierRole = .diocesanBishop →
      VicarRole c.grantorRole →
      c.bishopOf c.history.grant.issuer c.history.denier →
      ¬ c.bishopConsents c.history.denier c.history.grant.identity →
      InvalidByCanon65p3 c

theorem undisclosed_vicar_denial_invalidates_later_bishop_grant
    (c : LocalDenialCase)
    (vicar : VicarRole c.denierRole)
    (bishop : c.grantorRole = .diocesanBishop)
    (ofBishop : c.bishopOf c.history.denier c.history.grant.issuer)
    (notMentioned : ¬ c.mentionsDenial c.petition c.history.denialEvent) :
    InvalidByCanon65p3 c :=
  .vicarToBishopUndisclosed vicar bishop ofBishop notMentioned

theorem bishop_denial_needs_consent_for_vicar_grant_even_if_disclosed
    (c : LocalDenialCase)
    (bishop : c.denierRole = .diocesanBishop)
    (vicar : VicarRole c.grantorRole)
    (ofBishop : c.bishopOf c.history.grant.issuer c.history.denier)
    (noConsent : ¬ c.bishopConsents c.history.denier c.history.grant.identity)
    (_mentioned : c.mentionsDenial c.petition c.history.denialEvent) :
    InvalidByCanon65p3 c :=
  .bishopToVicarWithoutConsent bishop vicar ofBishop noConsent

end CanonLaw.Stage4.RescriptDenialHistory
