import CanonLaw.Stage4.JuridicPersons
import CanonLaw.Stage4.Governance

/-! Book II, cc.482-491. Administrative records, ordinary and secret
archives, access, custody, copying rights, and historical records are distinct
legal duties. -/
namespace CanonLaw.Stage4.DiocesanArchives

structure DiocesanArchive where
  chancellorAppointed : Prop
  chancellorKeepsActs : Prop
  needViceChancellor : Prop
  viceChancellorAppointed : Prop
  chancellorIsNotaryAndSecretary : Prop
  viceChancellorIsNotaryAndSecretary : Prop
  curiaNotariesAuthenticity : Prop
  notaryImpeccableReputation : Prop
  notarySignatureAuthenticatesActs : Prop
  notaryAuthenticityScopeSpecified : Prop
  notaryWritesRequiredActsAndInstruments : Prop
  notaryCopiesConformToOriginal : Prop
  priestRequiredByReputationCase : Prop
  notaryIsPriestInReputationCase : Prop
  diocesanBishopRemovesNotary : Prop
  diocesanAdministratorRemovesNotary : Prop
  consultorsConsentToAdministratorRemoval : Prop
  notaryRemoved : Prop
  instrumentsRecordedFaithfully : Prop
  placeAndDateRecorded : Prop
  legitimateCopyRequest : Prop
  authenticCopyProvided : Prop
  diocesanAndParishDocumentsProtected : Prop
  archiveEstablishedInSafePlace : Prop
  inventoryAndSynopsisMaintained : Prop
  archiveLocked : Prop
  bishopOrChancellorHasKey : Prop
  permissionForEntry : Prop
  briefRemoval : Prop
  bishopOrChancellorConsentsToRemoval : Prop
  secretArchive : Prop
  onlyBishopHasSecretKey : Prop
  seeVacant : Prop
  trueNecessity : Prop
  administratorOpensSecretArchive : Prop
  documentsRemovedFromSecretArchive : Prop
  historicalArchiveMaintained : Prop
  valuableRecordsPreserved : Prop
  secretArchiveSecureCabinet : Prop
  secretDocumentsSafeguarded : Prop
  deceasedOrTenYearFinalConvictionCase : Prop
  criminalMoralsDocumentsDestroyedAnnually : Prop
  briefFactSummaryRetained : Prop
  definitiveSentenceTextRetained : Prop
  inventoriesInTwoCopies : Prop
  oneCopyInLocalArchive : Prop
  oneCopyInDiocesanArchive : Prop
  diocesanRulesGovernInspectionOrRemoval : Prop

def ChancellorByCanon482p1 (a : DiocesanArchive) : Prop := a.chancellorAppointed ∧ a.chancellorKeepsActs

def ViceChancellorByCanon482p2 (a : DiocesanArchive) : Prop :=
  a.needViceChancellor → a.viceChancellorAppointed

def ChancellorNotaryByCanon482p3 (a : DiocesanArchive) : Prop :=
  a.chancellorIsNotaryAndSecretary ∧
    (a.viceChancellorAppointed → a.viceChancellorIsNotaryAndSecretary)

def NotaryByCanon483p1 (a : DiocesanArchive) : Prop :=
  a.curiaNotariesAuthenticity ∧ a.notaryImpeccableReputation

def NotaryScopeByCanon483p1 (a : DiocesanArchive) : Prop :=
  a.notarySignatureAuthenticatesActs → a.notaryAuthenticityScopeSpecified

def RequiredNotarialActsByCanon484i1 (a : DiocesanArchive) : Prop :=
  a.notaryWritesRequiredActsAndInstruments

def ConformingNotarialCopiesByCanon484i3 (a : DiocesanArchive) : Prop :=
  a.legitimateCopyRequest → a.notaryCopiesConformToOriginal

def NotaryPriestByCanon483p2 (a : DiocesanArchive) : Prop :=
  a.priestRequiredByReputationCase → a.notaryIsPriestInReputationCase

def NotaryRemovalByCanon485 (a : DiocesanArchive) : Prop :=
  (a.diocesanBishopRemovesNotary → a.notaryRemoved) ∧
    (a.diocesanAdministratorRemovesNotary →
      a.consultorsConsentToAdministratorRemoval ∧ a.notaryRemoved)

def NotaryRecordByCanon484 (a : DiocesanArchive) : Prop :=
  a.instrumentsRecordedFaithfully ∧ a.placeAndDateRecorded

def CopyRightByCanon487p2 (a : DiocesanArchive) : Prop :=
  a.legitimateCopyRequest → a.authenticCopyProvided

def DiocesanArchiveCareByCanon486 (a : DiocesanArchive) : Prop :=
  a.diocesanAndParishDocumentsProtected ∧ a.archiveEstablishedInSafePlace ∧
    a.inventoryAndSynopsisMaintained

def OrdinaryArchiveAccessByCanon487p1 (a : DiocesanArchive) : Prop :=
  a.archiveLocked ∧ a.bishopOrChancellorHasKey ∧ a.permissionForEntry

def SecretArchiveCustodyByCanon489p1 (a : DiocesanArchive) : Prop :=
  a.secretArchiveSecureCabinet ∧ a.secretDocumentsSafeguarded

def CriminalArchiveRetentionByCanon489p2 (a : DiocesanArchive) : Prop :=
  a.deceasedOrTenYearFinalConvictionCase →
    (a.criminalMoralsDocumentsDestroyedAnnually ∧ a.briefFactSummaryRetained ∧ a.definitiveSentenceTextRetained)

def OrdinaryRemovalByCanon488 (a : DiocesanArchive) : Prop :=
  a.briefRemoval ∧ a.bishopOrChancellorConsentsToRemoval

def SecretArchiveCustodyByCanon490p1 (a : DiocesanArchive) : Prop := a.onlyBishopHasSecretKey

def SecretArchiveVacancyByCanon490p2 (a : DiocesanArchive) : Prop :=
  (a.seeVacant ∧ a.trueNecessity) → a.administratorOpensSecretArchive

def SecretDocumentRetentionByCanon490p3 (a : DiocesanArchive) : Prop :=
  ¬ a.documentsRemovedFromSecretArchive

def HistoricalArchiveByCanon491p2 (a : DiocesanArchive) : Prop :=
  a.historicalArchiveMaintained ∧ a.valuableRecordsPreserved

def DistributedInventoryByCanon491p1 (a : DiocesanArchive) : Prop :=
  a.inventoriesInTwoCopies ∧ a.oneCopyInLocalArchive ∧ a.oneCopyInDiocesanArchive

def InspectionAndRemovalByCanon491p3 (a : DiocesanArchive) : Prop :=
  a.diocesanRulesGovernInspectionOrRemoval

theorem canon482p1_chancellor_has_custody_duty_for_curial_acts
    (a : DiocesanArchive) (h : ChancellorByCanon482p1 a) :
    a.chancellorAppointed ∧ a.chancellorKeepsActs := h

theorem canon482p2_assistant_is_conditional_on_necessity
    (a : DiocesanArchive) (h : ViceChancellorByCanon482p2 a)
    (necessary : a.needViceChancellor) : a.viceChancellorAppointed := h necessary

theorem canon482p3_chancellor_and_appointed_deputy_are_notaries
    (a : DiocesanArchive) (h : ChancellorNotaryByCanon482p3 a)
    (deputy : a.viceChancellorAppointed) :
    a.chancellorIsNotaryAndSecretary ∧ a.viceChancellorIsNotaryAndSecretary := ⟨h.1, h.2 deputy⟩

theorem canon483p2_reputation_case_requires_priest_notary
    (a : DiocesanArchive) (h : NotaryPriestByCanon483p2 a)
    (case : a.priestRequiredByReputationCase) : a.notaryIsPriestInReputationCase := h case

theorem canon483p1_notary_signature_authenticity_has_defined_scope
    (a : DiocesanArchive) (h : NotaryScopeByCanon483p1 a)
    (authenticates : a.notarySignatureAuthenticatesActs) : a.notaryAuthenticityScopeSpecified := h authenticates

theorem canon484i1_required_acts_are_reduced_to_writing
    (a : DiocesanArchive) (h : RequiredNotarialActsByCanon484i1 a) :
    a.notaryWritesRequiredActsAndInstruments := h

theorem canon484i2_events_are_written_faithfully_with_place_and_date
    (a : DiocesanArchive) (h : NotaryRecordByCanon484 a) :
    a.instrumentsRecordedFaithfully ∧ a.placeAndDateRecorded := h

theorem canon484i3_legitimate_request_receives_copy_conforming_to_original
    (a : DiocesanArchive) (h : ConformingNotarialCopiesByCanon484i3 a)
    (request : a.legitimateCopyRequest) : a.notaryCopiesConformToOriginal := h request

theorem diocesan_administrator_cannot_remove_notary_without_consultors_consent
    (a : DiocesanArchive) (h : NotaryRemovalByCanon485 a)
    (noConsent : ¬ a.consultorsConsentToAdministratorRemoval) :
    ¬ a.diocesanAdministratorRemovesNotary := by
  intro administratorRemoves
  exact noConsent (h.2 administratorRemoves).1

theorem canon487p1_archive_is_locked_and_access_requires_permission
    (a : DiocesanArchive) (h : OrdinaryArchiveAccessByCanon487p1 a) :
    a.archiveLocked ∧ a.bishopOrChancellorHasKey ∧ a.permissionForEntry := h

theorem canon489p1_secret_documents_are_kept_in_secure_cabinet
    (a : DiocesanArchive) (h : SecretArchiveCustodyByCanon489p1 a) :
    a.secretArchiveSecureCabinet ∧ a.secretDocumentsSafeguarded := h

theorem canon489p2_preserves_summary_and_sentence_when_destroying_eligible_records
    (a : DiocesanArchive) (h : CriminalArchiveRetentionByCanon489p2 a)
    (eligible : a.deceasedOrTenYearFinalConvictionCase) :
    a.criminalMoralsDocumentsDestroyedAnnually ∧ a.briefFactSummaryRetained ∧ a.definitiveSentenceTextRetained := h eligible

theorem canon491p1_inventory_is_duplicated_across_local_and_diocesan_archives
    (a : DiocesanArchive) (h : DistributedInventoryByCanon491p1 a) :
    a.inventoriesInTwoCopies ∧ a.oneCopyInLocalArchive ∧ a.oneCopyInDiocesanArchive := h

theorem canon491p3_inspection_and_removal_follow_diocesan_norms
    (a : DiocesanArchive) (h : InspectionAndRemovalByCanon491p3 a) :
    a.diocesanRulesGovernInspectionOrRemoval := h

theorem notarial_instrument_records_content_place_and_date
    (a : DiocesanArchive) (h : NotaryRecordByCanon484 a) :
    a.instrumentsRecordedFaithfully ∧ a.placeAndDateRecorded := h

theorem legitimate_request_entitles_person_to_authentic_archive_copy
    (a : DiocesanArchive) (h : CopyRightByCanon487p2 a)
    (request : a.legitimateCopyRequest) : a.authenticCopyProvided := h request

theorem diocesan_archives_require_safe_custody_and_inventory
    (a : DiocesanArchive) (h : DiocesanArchiveCareByCanon486 a) :
    a.diocesanAndParishDocumentsProtected ∧ a.archiveEstablishedInSafePlace ∧
      a.inventoryAndSynopsisMaintained := h

theorem archive_removal_is_brief_and_requires_authorized_consent
    (a : DiocesanArchive) (h : OrdinaryRemovalByCanon488 a) :
    a.briefRemoval ∧ a.bishopOrChancellorConsentsToRemoval := h

theorem secret_archive_documents_are_not_removed
    (a : DiocesanArchive) (h : SecretDocumentRetentionByCanon490p3 a) :
    ¬ a.documentsRemovedFromSecretArchive := h

theorem canon490p1_only_bishop_holds_secret_archive_key
    (a : DiocesanArchive) (h : SecretArchiveCustodyByCanon490p1 a) : a.onlyBishopHasSecretKey := h

theorem canon490p2_vacant_see_opening_requires_true_necessity
    (a : DiocesanArchive) (h : SecretArchiveVacancyByCanon490p2 a)
    (vacant : a.seeVacant) (necessary : a.trueNecessity) : a.administratorOpensSecretArchive :=
  h ⟨vacant, necessary⟩

theorem diocese_preserves_valuable_records_in_historical_archive
    (a : DiocesanArchive) (h : HistoricalArchiveByCanon491p2 a) :
    a.historicalArchiveMaintained ∧ a.valuableRecordsPreserved := h

end CanonLaw.Stage4.DiocesanArchives
