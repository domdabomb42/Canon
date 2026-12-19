import CanonLaw.Stage4.FaithfulRights
import CanonLaw.Stage4.JuridicPersons

/-! Book II, cc.265-272. Canonical clerical status, incardination,
excardination, and temporary migration are modeled as distinct conditions and
effects. Validity, liceity, and permission are not identified. -/
namespace CanonLaw.Stage4.ClericalIncardination

open CanonLaw.Ontology
open CanonLaw.Stage4.JuridicPersons

inductive IncardinationChannel where
  | particularChurch | personalPrelature | consecratedInstitute
  | societyOfApostolicLife | publicClericalAssociation
  deriving DecidableEq, Repr

structure ClericalAttachmentCase where
  cleric : Prop
  channel : IncardinationChannel
  competentFacultyGranted : Prop
  associationFacultyFromApostolicSee : Prop
  attachedToChannel : Prop

def PermittedAttachmentByCanon265Archive (c : ClericalAttachmentCase) : Prop :=
  c.channel = .particularChurch ∨ c.channel = .personalPrelature ∨
    (c.channel = .consecratedInstitute ∧ c.competentFacultyGranted) ∨
    (c.channel = .societyOfApostolicLife ∧ c.competentFacultyGranted)

def PermittedAttachmentByCanon265Revised2022 (c : ClericalAttachmentCase) : Prop :=
  c.channel = .particularChurch ∨ c.channel = .personalPrelature ∨
    (c.channel = .consecratedInstitute ∧ c.competentFacultyGranted) ∨
    (c.channel = .societyOfApostolicLife ∧ c.competentFacultyGranted) ∨
    (c.channel = .publicClericalAssociation ∧ c.associationFacultyFromApostolicSee)

def IncardinatedClericByCanon265Archive (c : ClericalAttachmentCase) : Prop :=
  c.cleric → (PermittedAttachmentByCanon265Archive c ∧ c.attachedToChannel)

def IncardinatedClericByCanon265Revised2022 (c : ClericalAttachmentCase) : Prop :=
  c.cleric → (PermittedAttachmentByCanon265Revised2022 c ∧ c.attachedToChannel)

theorem archived_cleric_must_have_pre2022_attachment
    (c : ClericalAttachmentCase) (h : IncardinatedClericByCanon265Archive c)
    (cleric : c.cleric) : PermittedAttachmentByCanon265Archive c ∧ c.attachedToChannel :=
  h cleric

theorem revised_cleric_must_have_permitted_canonical_attachment
    (c : ClericalAttachmentCase) (h : IncardinatedClericByCanon265Revised2022 c)
    (cleric : c.cleric) : PermittedAttachmentByCanon265Revised2022 c ∧ c.attachedToChannel :=
  h cleric

theorem association_is_not_an_archived_canon265_channel
    (c : ClericalAttachmentCase)
    (association : c.channel = .publicClericalAssociation) :
    ¬ PermittedAttachmentByCanon265Archive c := by
  intro permitted
  rcases permitted with church | prelature | ⟨institute, _⟩ | ⟨society, _⟩
  · simp_all
  · simp_all
  · simp_all
  · simp_all

theorem revised_association_attachment_requires_apostolic_see_faculty
    (c : ClericalAttachmentCase) (h : PermittedAttachmentByCanon265Revised2022 c)
    (association : c.channel = .publicClericalAssociation) :
    c.associationFacultyFromApostolicSee := by
  rcases h with church | prelature | ⟨institute, _⟩ | ⟨society, _⟩ | ⟨_, faculty⟩
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · exact faculty

theorem revised_association_with_apostolic_faculty_is_permitted_channel
    (c : ClericalAttachmentCase)
    (association : c.channel = .publicClericalAssociation)
    (faculty : c.associationFacultyFromApostolicSee) :
    PermittedAttachmentByCanon265Revised2022 c :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨association, faculty⟩)))

inductive DiaconalIncardinationRoute where
  | particularChurchOrPrelature
  | perpetuallyProfessedInstitute
  | definitivelyIncorporatedSociety
  | secularInstituteParticularChurch
  | secularInstituteByApostolicGrant
  deriving DecidableEq, Repr

structure DiaconalStatusCase where
  receivedDiaconate : Prop
  advancedForServiceToParticularChurchOrPrelature : Prop
  perpetuallyProfessedReligious : Prop
  definitivelyIncorporatedSocietyMember : Prop
  societyConstitutionsSpecifyDifferentRoute : Prop
  secularInstituteMember : Prop
  apostolicSeeGrantForSecularInstitute : Prop
  becomesCleric : Prop
  targetIncardinationEstablished : Prop

def ParticularChurchRouteByCanon266p1 (c : DiaconalStatusCase) : Prop :=
  (c.receivedDiaconate ∧ c.advancedForServiceToParticularChurchOrPrelature) →
    (c.becomesCleric ∧ c.targetIncardinationEstablished)

def ReligiousInstituteRouteByCanon266p2 (c : DiaconalStatusCase) : Prop :=
  (c.receivedDiaconate ∧ c.perpetuallyProfessedReligious ∧
    ¬ c.societyConstitutionsSpecifyDifferentRoute) →
    (c.becomesCleric ∧ c.targetIncardinationEstablished)

def SocietyRouteByCanon266p2 (c : DiaconalStatusCase) : Prop :=
  (c.receivedDiaconate ∧ c.definitivelyIncorporatedSocietyMember ∧
    ¬ c.societyConstitutionsSpecifyDifferentRoute) →
    (c.becomesCleric ∧ c.targetIncardinationEstablished)

def SecularInstituteRouteByCanon266p3 (c : DiaconalStatusCase) : Prop :=
  (c.receivedDiaconate ∧ c.secularInstituteMember) →
    (c.becomesCleric ∧ (c.targetIncardinationEstablished ∨
      c.apostolicSeeGrantForSecularInstitute))

theorem diaconate_route_establishes_clerical_status_and_attachment
    (c : DiaconalStatusCase) (h : ParticularChurchRouteByCanon266p1 c)
    (received : c.receivedDiaconate)
    (advanced : c.advancedForServiceToParticularChurchOrPrelature) :
    c.becomesCleric ∧ c.targetIncardinationEstablished := h ⟨received, advanced⟩

theorem perpetual_profession_route_confers_clerical_status
    (c : DiaconalStatusCase) (h : ReligiousInstituteRouteByCanon266p2 c)
    (received : c.receivedDiaconate) (professed : c.perpetuallyProfessedReligious)
    (noDifferentConstitutionRoute : ¬ c.societyConstitutionsSpecifyDifferentRoute) :
    c.becomesCleric ∧ c.targetIncardinationEstablished :=
  h ⟨received, professed, noDifferentConstitutionRoute⟩

theorem definitive_society_incorporation_route_confers_attachment
    (c : DiaconalStatusCase) (h : SocietyRouteByCanon266p2 c)
    (received : c.receivedDiaconate) (incorporated : c.definitivelyIncorporatedSocietyMember)
    (noDifferentConstitutionRoute : ¬ c.societyConstitutionsSpecifyDifferentRoute) :
    c.becomesCleric ∧ c.targetIncardinationEstablished :=
  h ⟨received, incorporated, noDifferentConstitutionRoute⟩

theorem secular_institute_exception_requires_apostolic_grant
    (c : DiaconalStatusCase) (h : SecularInstituteRouteByCanon266p3 c)
    (received : c.receivedDiaconate) (member : c.secularInstituteMember)
    (notParticularChurchRoute : ¬ c.targetIncardinationEstablished) :
    c.apostolicSeeGrantForSecularInstitute := by
  have result := h ⟨received, member⟩
  rcases result.2 with ordinary | grant
  · exact False.elim (notParticularChurchRoute ordinary)
  · exact grant

structure TransferByLetters where
  alreadyIncardinated : Prop
  excardinationLetterSignedByOwnBishop : Prop
  incardinationLetterSignedByReceivingBishop : Prop
  seeksNewParticularChurch : Prop
  validlyTransferred : Prop

def ValidTransferByCanon267p1 (c : TransferByLetters) : Prop :=
  (c.alreadyIncardinated ∧ c.seeksNewParticularChurch ∧
    c.excardinationLetterSignedByOwnBishop ∧
    c.incardinationLetterSignedByReceivingBishop) → c.validlyTransferred

theorem transfer_validity_needs_both_signed_letters
    (c : TransferByLetters) (h : ValidTransferByCanon267p1 c)
    (already : c.alreadyIncardinated) (desires : c.seeksNewParticularChurch)
    (excardination : c.excardinationLetterSignedByOwnBishop)
    (incardination : c.incardinationLetterSignedByReceivingBishop) : c.validlyTransferred :=
  h ⟨already, desires, excardination, incardination⟩

structure TransferEffect where
  excardinationGranted : Prop
  newIncardinationObtained : Prop
  excardinationTakesEffect : Prop

def ExcardinationEffectByCanon267p2 (c : TransferEffect) : Prop :=
  c.excardinationTakesEffect → c.newIncardinationObtained

theorem excardination_alone_does_not_effect_transfer
    (c : TransferEffect) (h : ExcardinationEffectByCanon267p2 c)
    (noNewIncardination : ¬ c.newIncardinationObtained) :
    ¬ c.excardinationTakesEffect := fun effective => noNewIncardination (h effective)

structure AutomaticTransferCase where
  legitimateMove : Prop
  fiveYearsElapsed : Prop
  writtenDesireToBothBishops : Prop
  noWrittenOppositionWithinFourMonths : Prop
  incardinatedByLawItself : Prop

def AutomaticIncardinationByCanon268p1 (c : AutomaticTransferCase) : Prop :=
  (c.legitimateMove ∧ c.fiveYearsElapsed ∧ c.writtenDesireToBothBishops ∧
    c.noWrittenOppositionWithinFourMonths) → c.incardinatedByLawItself

theorem five_year_transfer_requires_notice_and_unopposed_window
    (c : AutomaticTransferCase) (h : AutomaticIncardinationByCanon268p1 c)
    (move : c.legitimateMove) (fiveYears : c.fiveYearsElapsed)
    (notified : c.writtenDesireToBothBishops)
    (unopposed : c.noWrittenOppositionWithinFourMonths) :
    c.incardinatedByLawItself := h ⟨move, fiveYears, notified, unopposed⟩

structure DefinitiveInstituteAdmission where
  perpetualOrDefinitiveAdmission : Prop
  incardinatedInSameInstituteOrSociety : Prop
  excardinatedFromParticularChurch : Prop

def ExcardinationByCanon268p2 (c : DefinitiveInstituteAdmission) : Prop :=
  (c.perpetualOrDefinitiveAdmission ∧
    c.incardinatedInSameInstituteOrSociety) → c.excardinatedFromParticularChurch

theorem institute_excardination_requires_same_entity_incardination
    (c : DefinitiveInstituteAdmission) (h : ExcardinationByCanon268p2 c)
    (admission : c.perpetualOrDefinitiveAdmission)
    (sameEntity : c.incardinatedInSameInstituteOrSociety) :
    c.excardinatedFromParticularChurch := h ⟨admission, sameEntity⟩

structure EpiscopalAdmissionCase where
  necessityOrAdvantageOfChurch : Prop
  decentSupportProvided : Prop
  lawfulExcardinationDocument : Prop
  testimonialsObtained : Prop
  writtenDedicationToNewChurch : Prop
  bishopMayIncardinate : Prop

def AdmissionConditionsByCanon269 (c : EpiscopalAdmissionCase) : Prop :=
  (c.necessityOrAdvantageOfChurch ∧ c.decentSupportProvided ∧
    c.lawfulExcardinationDocument ∧ c.testimonialsObtained ∧
    c.writtenDedicationToNewChurch) → c.bishopMayIncardinate

theorem receiving_bishop_requires_all_three_admission_checks
    (c : EpiscopalAdmissionCase) (h : AdmissionConditionsByCanon269 c)
    (need : c.necessityOrAdvantageOfChurch) (support : c.decentSupportProvided)
    (document : c.lawfulExcardinationDocument) (testimonials : c.testimonialsObtained)
    (dedication : c.writtenDedicationToNewChurch) : c.bishopMayIncardinate :=
  h ⟨need, support, document, testimonials, dedication⟩

structure ExcardinationLiceityCase where
  justCause : Prop
  licitlyGranted : Prop
  denialCauseEvident : Prop
  denialCauseGrave : Prop
  denialPermitted : Prop
  acceptingBishopExists : Prop
  clericBelievesWronged : Prop
  recoursePermitted : Prop

def GrantExcardinationByCanon270 (c : ExcardinationLiceityCase) : Prop :=
  c.licitlyGranted → c.justCause

def DenyExcardinationByCanon270 (c : ExcardinationLiceityCase) : Prop :=
  c.denialPermitted → (c.denialCauseEvident ∧ c.denialCauseGrave)

def ExcardinationRecourseByCanon270 (c : ExcardinationLiceityCase) : Prop :=
  (c.acceptingBishopExists ∧ c.clericBelievesWronged) → c.recoursePermitted

theorem licit_excardination_requires_just_cause
    (c : ExcardinationLiceityCase) (h : GrantExcardinationByCanon270 c)
    (granted : c.licitlyGranted) : c.justCause := h granted

theorem denial_requires_evident_and_grave_cause
    (c : ExcardinationLiceityCase) (h : DenyExcardinationByCanon270 c)
    (deny : c.denialPermitted) : c.denialCauseEvident ∧ c.denialCauseGrave := h deny

theorem wronged_cleric_with_accepting_bishop_can_recur
    (c : ExcardinationLiceityCase) (h : ExcardinationRecourseByCanon270 c)
    (accepting : c.acceptingBishopExists) (wronged : c.clericBelievesWronged) :
    c.recoursePermitted := h ⟨accepting, wronged⟩

structure ClericMigrationCase where
  graveClergyShortage : Prop
  clericPrepared : Prop
  clericSuitable : Prop
  ownChurchTrueNecessity : Prop
  requestsMigration : Prop
  writtenAgreementOnRightsAndDuties : Prop
  temporaryPermission : Prop
  remainsIncardinatedInOwnChurch : Prop
  returnsWithOriginalRights : Prop
  justCauseForRecall : Prop
  agreementsAndEquityObserved : Prop
  recalledOrResidencePermissionWithdrawn : Prop

def MigrationPermissionByCanon271p1 (c : ClericMigrationCase) : Prop :=
  (c.graveClergyShortage ∧ c.clericPrepared ∧ c.clericSuitable ∧
    c.requestsMigration ∧ ¬ c.ownChurchTrueNecessity) →
    c.writtenAgreementOnRightsAndDuties

theorem migration_agreement_must_allocate_rights_and_duties
    (c : ClericMigrationCase) (h : MigrationPermissionByCanon271p1 c)
    (shortage : c.graveClergyShortage) (prepared : c.clericPrepared)
    (suitable : c.clericSuitable) (requests : c.requestsMigration)
    (notNecessaryAtHome : ¬ c.ownChurchTrueNecessity) :
    c.writtenAgreementOnRightsAndDuties :=
  h ⟨shortage, prepared, suitable, requests, notNecessaryAtHome⟩

def TemporaryMigrationByCanon271p2 (c : ClericMigrationCase) : Prop :=
  c.temporaryPermission →
    (c.remainsIncardinatedInOwnChurch ∧ c.returnsWithOriginalRights)

def RecallMigrationByCanon271p3 (c : ClericMigrationCase) : Prop :=
  (c.justCauseForRecall ∧ c.agreementsAndEquityObserved) →
    c.recalledOrResidencePermissionWithdrawn

theorem temporary_migration_does_not_transfer_incardination
    (c : ClericMigrationCase) (h : TemporaryMigrationByCanon271p2 c)
    (permission : c.temporaryPermission) : c.remainsIncardinatedInOwnChurch :=
  (h permission).1

theorem recall_requires_cause_and_observance_of_agreement_and_equity
    (c : ClericMigrationCase) (h : RecallMigrationByCanon271p3 c)
    (cause : c.justCauseForRecall) (equity : c.agreementsAndEquityObserved) :
    c.recalledOrResidencePermissionWithdrawn := h ⟨cause, equity⟩

structure AdministratorIncardinationLimit where
  seeVacantForYear : Prop
  collegeOfConsultorsConsents : Prop
  administratorGrantsExcardination : Prop
  administratorGrantsIncardination : Prop
  administratorGrantsMigrationPermission : Prop

def AdministratorLimitByCanon272 (c : AdministratorIncardinationLimit) : Prop :=
  (c.administratorGrantsExcardination ∨
    (c.administratorGrantsIncardination ∨ c.administratorGrantsMigrationPermission)) →
    (c.seeVacantForYear ∧ c.collegeOfConsultorsConsents)

theorem diocesan_administrator_needs_year_vacancy_and_consent
    (c : AdministratorIncardinationLimit) (h : AdministratorLimitByCanon272 c)
    (act : c.administratorGrantsExcardination ∨
      (c.administratorGrantsIncardination ∨ c.administratorGrantsMigrationPermission)) :
    c.seeVacantForYear ∧ c.collegeOfConsultorsConsents := h act

end CanonLaw.Stage4.ClericalIncardination
