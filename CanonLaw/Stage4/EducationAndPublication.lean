import CanonLaw.Stage4.TeachingAuthority
import CanonLaw.Stage4.JuridicPersons

/-! Typed models for Book III's education, publication, and profession rules. -/
namespace CanonLaw.Stage4.EducationAndPublication

inductive EducationProvider where
  | parent | civilSociety | particularChurch | religiousInstitute
  | catholicSchool | catholicUniversity | ecclesiasticalUniversity
  deriving DecidableEq, Repr

structure EcclesialHigherEducationRight where
  churchMayEstablishAndGovernUniversities : Prop
  universitiesServeHumanLearningAndChurchMission : Prop

def EcclesialHigherEducationByCanon807 (u : EcclesialHigherEducationRight) : Prop :=
  u.churchMayEstablishAndGovernUniversities ∧
  u.universitiesServeHumanLearningAndChurchMission

theorem ecclesial_university_right_has_church_mission_purpose
    (u : EcclesialHigherEducationRight) (h : EcclesialHigherEducationByCanon807 u) :
    u.universitiesServeHumanLearningAndChurchMission := h.2

structure EcclesiasticalUniversityPurposeCase where
  universityOrFacultyForChurch : Prop
  teachesRevealedTruth : Prop
  cultivatesEcclesiasticalSciences : Prop

def EcclesiasticalUniversityPurpose (u : EcclesiasticalUniversityPurposeCase) : Prop :=
  u.universityOrFacultyForChurch ∧ u.teachesRevealedTruth ∧
  u.cultivatesEcclesiasticalSciences

theorem ecclesiastical_higher_institute_has_both_named_purposes
    (u : EcclesiasticalUniversityPurposeCase) (h : EcclesiasticalUniversityPurpose u) :
    u.teachesRevealedTruth ∧ u.cultivatesEcclesiasticalSciences := ⟨h.2.1, h.2.2⟩

structure ParentSchoolPlacement where
  catholicSchoolAvailable : Prop
  enrolledInCatholicSchool : Prop
  suitableAlternativeChosen : Prop

def ParentPlacementByCanon798 (p : ParentSchoolPlacement) : Prop :=
  (p.catholicSchoolAvailable → p.enrolledInCatholicSchool) ∧
  (¬ p.catholicSchoolAvailable → p.suitableAlternativeChosen)

theorem available_catholic_school_is_the_normative_placement
    (p : ParentSchoolPlacement) (rule : ParentPlacementByCanon798 p)
    (available : p.catholicSchoolAvailable) : p.enrolledInCatholicSchool := rule.1 available

theorem unavailable_catholic_school_requires_suitable_alternative
    (p : ParentSchoolPlacement) (rule : ParentPlacementByCanon798 p)
    (unavailable : ¬ p.catholicSchoolAvailable) : p.suitableAlternativeChosen := rule.2 unavailable

theorem failure_to_enroll_when_catholic_school_is_available_violates_model
    (p : ParentSchoolPlacement) (available : p.catholicSchoolAvailable)
    (notEnrolled : ¬ p.enrolledInCatholicSchool) : ¬ ParentPlacementByCanon798 p := by
  intro h
  exact notEnrolled (h.1 available)

structure SchoolAidToParents where
  school : Prop
  schoolAssistsParentsInEducation : Prop
  faithfulValueSchoolAsEducationalAid : Prop

def SchoolAidByCanon796 (s : SchoolAidToParents) : Prop :=
  s.school ∧ s.schoolAssistsParentsInEducation ∧ s.faithfulValueSchoolAsEducationalAid

theorem school_is_formalized_as_aid_to_parental_education
    (s : SchoolAidToParents) (h : SchoolAidByCanon796 s) :
    s.schoolAssistsParentsInEducation ∧ s.faithfulValueSchoolAsEducationalAid :=
  ⟨h.2.1, h.2.2⟩

structure EducationCase where
  provider : EducationProvider
  child : Prop
  parentalConsentOrChoice : Prop
  catholicFormationAvailable : Prop
  ecclesiasticalMission : Prop
  wholePersonFormation : Prop
  competentEcclesiasticalAuthority : Prop
  ecclesiasticalJuridicPerson : Prop
  catholicDoctrineBasis : Prop
  teacherCatholicCompetence : Prop
  competentAuthorityConsentToName : Prop
  diocesanOversight : Prop
  religionTeacherApproved : Prop
  particularLawRespected : Prop

def ParentEducationRightAndDuty (x : EducationCase) : Prop :=
  x.provider = .parent ∧ x.child ∧ x.parentalConsentOrChoice

def EcclesialEducationMission (x : EducationCase) : Prop :=
  x.provider = .particularChurch ∧ x.ecclesiasticalMission ∧
  x.wholePersonFormation

def CatholicSchoolStatus (x : EducationCase) : Prop :=
  x.provider = .catholicSchool ∧ x.competentEcclesiasticalAuthority ∧
  x.ecclesiasticalJuridicPerson ∧ x.catholicDoctrineBasis ∧
  x.teacherCatholicCompetence ∧ x.competentAuthorityConsentToName

def CatholicSchoolTitlePermitted (x : EducationCase) : Prop :=
  x.competentAuthorityConsentToName

def DiocesanSchoolSupervisionSatisfied (x : EducationCase) : Prop :=
  x.diocesanOversight ∧ x.religionTeacherApproved

structure EducationPolicy where
  parentalRightAndDuty : Prop
  civilAssistanceAvailable : Prop
  churchMissionToEducate : Prop
  pastorsEnsureCatholicEducationAccess : Prop
  integralPersonFormation : Prop
  supernaturalEndRespected : Prop
  schoolChoiceFree : Prop
  parentsCooperateWithTeachers : Prop
  catholicSchoolPreferredWhenAvailable : Prop
  catholicEducationInCivilLaw : Prop
  churchMayEstablishAndGovernSchools : Prop
  instituteEducationCharismPreserved : Prop
  diocesanProfessionalAndTechnicalSchools : Prop
  catholicSchoolPrinciplesAndTeacherCompetence : Prop
  religiousInstructionUnderChurchAuthority : Prop
  diocesanVisitAndOversight : Prop
  studentPastoralCare : Prop
  higherEducationAccessible : Prop
  parentsMaySelectSchool : Prop
  schoolTeacherCooperation : Prop
  faithfulSupportCatholicSchools : Prop
  civilLegislationSupportsChristianEducation : Prop
  churchSchoolEstablishmentRight : Prop
  religiousInstituteEducationMission : Prop
  missingChristianSchoolProvision : Prop
  conferencePromotesCatholicUniversities : Prop
  diocesanBishopProvidesCatholicSchoolWhenNeeded : Prop
  diocesanBishopProvidesTechnicalSchoolWhenUseful : Prop
  conferenceCanPromoteCatholicUniversity : Prop

def ParentalEducationGuarantee (e : EducationPolicy) : Prop :=
  e.parentalRightAndDuty ∧ e.civilAssistanceAvailable ∧ e.schoolChoiceFree ∧ e.parentsMaySelectSchool

def EcclesialEducationProvision (e : EducationPolicy) : Prop :=
  e.churchMissionToEducate ∧ e.pastorsEnsureCatholicEducationAccess ∧
  e.integralPersonFormation ∧ e.supernaturalEndRespected

def CatholicSchoolCooperation (e : EducationPolicy) : Prop :=
  e.parentsCooperateWithTeachers ∧ e.catholicSchoolPreferredWhenAvailable ∧
  e.catholicEducationInCivilLaw

def ChurchSchoolGovernance (e : EducationPolicy) : Prop :=
  e.churchMayEstablishAndGovernSchools ∧ e.instituteEducationCharismPreserved ∧
  e.diocesanProfessionalAndTechnicalSchools ∧ e.diocesanVisitAndOversight

def SchoolChoiceAndCooperation (e : EducationPolicy) : Prop :=
  e.parentsMaySelectSchool ∧ e.schoolTeacherCooperation

def CatholicSchoolSupportByFaithful (e : EducationPolicy) : Prop :=
  e.faithfulSupportCatholicSchools

def CivilEducationProtection (e : EducationPolicy) : Prop :=
  e.civilLegislationSupportsChristianEducation

def ChurchEstablishesSchools (e : EducationPolicy) : Prop :=
  e.churchSchoolEstablishmentRight

def ReligiousInstituteEducation (e : EducationPolicy) : Prop :=
  e.religiousInstituteEducationMission

def DiocesanSchoolGapResponse (e : EducationPolicy) : Prop :=
  e.missingChristianSchoolProvision ∧ e.diocesanBishopProvidesCatholicSchoolWhenNeeded ∧
  e.diocesanProfessionalAndTechnicalSchools ∧ e.diocesanBishopProvidesTechnicalSchoolWhenUseful

def ConferenceCatholicUniversityProvision (e : EducationPolicy) : Prop :=
  e.conferenceCanPromoteCatholicUniversity → e.conferencePromotesCatholicUniversities

theorem ecclesial_pastors_must_ensure_access_to_catholic_education
    (e : EducationPolicy) (h : EcclesialEducationProvision e) :
    e.pastorsEnsureCatholicEducationAccess := h.2.1

theorem parent_cooperation_and_school_choice_are_both_retained
    (e : EducationPolicy) (h : SchoolChoiceAndCooperation e) :
    e.parentsMaySelectSchool ∧ e.schoolTeacherCooperation := h

theorem catholic_school_support_is_a_faithful_responsibility
    (e : EducationPolicy) (h : CatholicSchoolSupportByFaithful e) :
    e.faithfulSupportCatholicSchools := h

theorem civil_legislation_should_protect_christian_formation
    (e : EducationPolicy) (h : CivilEducationProtection e) :
    e.civilLegislationSupportsChristianEducation := h

theorem church_school_right_is_distinct_from_school_title
    (e : EducationPolicy) (h : ChurchEstablishesSchools e) :
    e.churchSchoolEstablishmentRight := h

theorem religious_institute_education_mission_is_retained
    (e : EducationPolicy) (h : ReligiousInstituteEducation e) :
    e.religiousInstituteEducationMission := h

theorem diocesan_gap_response_includes_vocational_education
    (e : EducationPolicy) (h : DiocesanSchoolGapResponse e) :
    e.diocesanProfessionalAndTechnicalSchools ∧ e.diocesanBishopProvidesTechnicalSchoolWhenUseful :=
  ⟨h.2.2.1, h.2.2.2⟩

theorem diocesan_gap_response_includes_christian_school
    (e : EducationPolicy) (h : DiocesanSchoolGapResponse e) :
    e.missingChristianSchoolProvision ∧ e.diocesanBishopProvidesCatholicSchoolWhenNeeded :=
  ⟨h.1, h.2.1⟩

theorem conference_promotes_catholic_universities
    (e : EducationPolicy) (h : ConferenceCatholicUniversityProvision e)
    (can : e.conferenceCanPromoteCatholicUniversity) :
    e.conferencePromotesCatholicUniversities := h can

theorem parental_choice_is_not_erased_by_catholic_school_preference
    (e : EducationPolicy) (right : ParentalEducationGuarantee e) :
    e.schoolChoiceFree := right.2.2.1

theorem parent_school_choice_is_an_express_education_guarantee
    (e : EducationPolicy) (right : ParentalEducationGuarantee e) : e.parentsMaySelectSchool :=
  right.2.2.2

theorem ecclesial_education_includes_integral_and_supernatural_ends
    (e : EducationPolicy) (h : EcclesialEducationProvision e) :
    e.integralPersonFormation ∧ e.supernaturalEndRespected := ⟨h.2.2.1, h.2.2.2⟩

theorem school_governance_model_requires_visit_authority
    (e : EducationPolicy) (h : ChurchSchoolGovernance e) : e.diocesanVisitAndOversight :=
  h.2.2.2

structure ReligiousInstructionCase where
  school : Prop
  schoolIsNonCatholic : Prop
  religionCourse : Prop
  religiousInstructionThroughSocialMedia : Prop
  ecclesiasticalAuthoritySupervisesContent : Prop
  episcopalConferenceIssuesGeneralNorms : Prop
  diocesanBishopOrganizesAndOversees : Prop
  teacherDesignatedForReligionInstruction : Prop
  ordinaryEnsuresTeacherExcellence : Prop
  teacherHasCorrectDoctrine : Prop
  teacherWitnessesChristianLife : Prop
  teacherHasPedagogicalSkill : Prop
  teacherOfReligionInOrdinaryDiocese : Prop
  ordinaryHasRightToAppointOrApproveReligionTeacher : Prop
  religionOrMoralsRequireTeacherRemoval : Prop
  ordinaryHasRightToRemoveOrRequireRemoval : Prop

def ReligiousInstructionAuthorityByCanon804p1 (r : ReligiousInstructionCase) : Prop :=
  ((r.school ∧ r.religionCourse) ∨ r.religiousInstructionThroughSocialMedia) →
    (r.ecclesiasticalAuthoritySupervisesContent ∧ r.episcopalConferenceIssuesGeneralNorms ∧
      r.diocesanBishopOrganizesAndOversees)

def ReligionTeacherExcellenceByCanon804p2 (r : ReligiousInstructionCase) : Prop :=
  (r.school ∧ r.teacherDesignatedForReligionInstruction) →
    (r.ordinaryEnsuresTeacherExcellence ∧ r.teacherHasCorrectDoctrine ∧
      r.teacherWitnessesChristianLife ∧ r.teacherHasPedagogicalSkill)

def LocalOrdinaryTeacherCompetenceByCanon805 (r : ReligiousInstructionCase) : Prop :=
  r.teacherOfReligionInOrdinaryDiocese →
    (r.ordinaryHasRightToAppointOrApproveReligionTeacher ∧
      (r.religionOrMoralsRequireTeacherRemoval → r.ordinaryHasRightToRemoveOrRequireRemoval))

def ReligiousInstructionGovernance (r : ReligiousInstructionCase) : Prop :=
  ReligiousInstructionAuthorityByCanon804p1 r ∧ ReligionTeacherExcellenceByCanon804p2 r ∧
    LocalOrdinaryTeacherCompetenceByCanon805 r

theorem canon804p1_religious_instruction_under_ecclesial_control_and_norms
    (r : ReligiousInstructionCase) (rule : ReligiousInstructionAuthorityByCanon804p1 r)
    (scope : (r.school ∧ r.religionCourse) ∨ r.religiousInstructionThroughSocialMedia) :
    r.ecclesiasticalAuthoritySupervisesContent ∧ r.episcopalConferenceIssuesGeneralNorms ∧
      r.diocesanBishopOrganizesAndOversees := rule scope

theorem canon804p2_teacher_excellence_requires_doctrine_witness_and_pedagogy
    (r : ReligiousInstructionCase) (rule : ReligionTeacherExcellenceByCanon804p2 r)
    (school : r.school) (designated : r.teacherDesignatedForReligionInstruction) :
    r.ordinaryEnsuresTeacherExcellence ∧ r.teacherHasCorrectDoctrine ∧
      r.teacherWitnessesChristianLife ∧ r.teacherHasPedagogicalSkill := rule ⟨school, designated⟩

theorem canon805_local_ordinary_has_appointment_and_removal_competence
    (r : ReligiousInstructionCase) (rule : LocalOrdinaryTeacherCompetenceByCanon805 r)
    (teacher : r.teacherOfReligionInOrdinaryDiocese) :
    r.ordinaryHasRightToAppointOrApproveReligionTeacher ∧
      (r.religionOrMoralsRequireTeacherRemoval → r.ordinaryHasRightToRemoveOrRequireRemoval) :=
  rule teacher

structure AcademicCooperation where
  university : Prop
  ecclesiasticalAuthorityEncouragesCooperation : Prop
  exchangeOfResearchersAndStudents : Prop
  commonResearch : Prop
  academicFreedomWithinDoctrine : Prop
  conferenceOrBishopProvidesInstitutesWhenFeasible : Prop

def AcademicCooperationNorm (a : AcademicCooperation) : Prop :=
  a.university →
    (a.ecclesiasticalAuthorityEncouragesCooperation ∧
      a.exchangeOfResearchersAndStudents ∧ a.commonResearch ∧
      a.academicFreedomWithinDoctrine)

theorem academic_cooperation_does_not_imply_unrestricted_doctrine
    (a : AcademicCooperation) (rule : AcademicCooperationNorm a)
    (university : a.university) : a.academicFreedomWithinDoctrine :=
  (rule university).2.2.2

theorem interuniversity_norm_includes_exchange_and_common_research
    (a : AcademicCooperation) (rule : AcademicCooperationNorm a)
    (university : a.university) :
    a.exchangeOfResearchersAndStudents ∧ a.commonResearch := ⟨(rule university).2.1, (rule university).2.2.1⟩

inductive PrintedWork where
  | scripture | scriptureTranslation | liturgicalBook | prayerBook
  | catechism | catecheticalText | theologyOrReligion | ecclesiasticalActs
  | scriptureTreatise | theology | canonLaw | ecclesiasticalHistory
  | religiousOrMoralDiscipline
  | otherPublicWork
  deriving DecidableEq, Repr

structure CommunicationsCase where
  work : PrintedWork
  faithful : Prop
  publicDissemination : Prop
  pastorUsesCommunicationForMinistry : Prop
  faithfulInstructedOnDutyToSupport : Prop
  faithfulSupportsHumanDignityAndTruth : Prop
  integrityOfFaithOrMoralsAtStake : Prop
  bishopOrConferenceExercisesOversight : Prop
  ordinaryHasCompetenceByLaw : Prop
  bookLicenseNeededUnderCanon : Prop
  ordinaryGrantsOrWithholdsLicense : Prop
  periodicPublicationAttacksFaithOrMorals : Prop
  clericOrReligiousWrites : Prop
  graveOrJustReason : Prop
  localOrdinaryPermission : Prop
  usersSupportTruthJusticeAndCharity : Prop
  translationHasSoundExplanations : Prop
  translationPreparedEcumenically : Prop
  prayerBookHasOrdinaryLicense : Prop

def PastoralUseOfCommunications (c : CommunicationsCase) : Prop :=
  c.pastorUsesCommunicationForMinistry ∧ c.faithfulInstructedOnDutyToSupport ∧
  c.faithfulSupportsHumanDignityAndTruth

def EcclesialMediaOversight (c : CommunicationsCase) : Prop :=
  c.integrityOfFaithOrMoralsAtStake →
    (c.bishopOrConferenceExercisesOversight ∧ c.ordinaryHasCompetenceByLaw)

theorem threatened_faith_or_morals_requires_pastoral_oversight
    (c : CommunicationsCase) (rule : EcclesialMediaOversight c)
    (threat : c.integrityOfFaithOrMoralsAtStake) :
    c.bishopOrConferenceExercisesOversight ∧ c.ordinaryHasCompetenceByLaw := rule threat

def OrdinaryPublicationLicense (c : CommunicationsCase) : Prop :=
  c.bookLicenseNeededUnderCanon → c.ordinaryGrantsOrWithholdsLicense

theorem ordinary_controls_required_book_license
    (c : CommunicationsCase) (rule : OrdinaryPublicationLicense c)
    (required : c.bookLicenseNeededUnderCanon) : c.ordinaryGrantsOrWithholdsLicense := rule required

def ClericPeriodicalPermission (c : CommunicationsCase) : Prop :=
  c.periodicPublicationAttacksFaithOrMorals ∧ c.clericOrReligiousWrites →
    (c.graveOrJustReason ∧ c.localOrdinaryPermission)

def MediaUserResponsibility (c : CommunicationsCase) : Prop :=
  c.faithful → c.usersSupportTruthJusticeAndCharity

def PublicWritingScope (c : CommunicationsCase) : Prop :=
  c.publicDissemination → c.bookLicenseNeededUnderCanon

theorem public_writings_are_within_publication_rules
    (c : CommunicationsCase) (rule : PublicWritingScope c)
    (isPublic : c.publicDissemination) : c.bookLicenseNeededUnderCanon := rule isPublic

def ScriptureTranslationPreparation (c : CommunicationsCase) : Prop :=
  c.work = .scriptureTranslation →
    (c.translationHasSoundExplanations ∧ c.translationPreparedEcumenically)

def PrayerBookPublicationGate (c : CommunicationsCase) : Prop :=
  c.work = .prayerBook → c.prayerBookHasOrdinaryLicense

structure LiturgicalBookComplianceCase where
  liturgicalBookMatter : Prop
  canon838PrescriptionApplies : Prop
  canon838PrescriptionObserved : Prop

def Canon826p1Compliance (x : LiturgicalBookComplianceCase) : Prop :=
  x.liturgicalBookMatter →
    (x.canon838PrescriptionApplies → x.canon838PrescriptionObserved)

theorem liturgical_book_matter_observes_applicable_canon838_prescription
    (x : LiturgicalBookComplianceCase) (rule : Canon826p1Compliance x)
    (matter : x.liturgicalBookMatter) (applies : x.canon838PrescriptionApplies) :
    x.canon838PrescriptionObserved := rule matter applies

theorem pastoral_media_ministry_includes_faithful_cooperation
    (c : CommunicationsCase) (h : PastoralUseOfCommunications c) :
    c.faithfulInstructedOnDutyToSupport ∧ c.faithfulSupportsHumanDignityAndTruth :=
  ⟨h.2.1, h.2.2⟩

theorem hostile_periodical_permission_is_conditioned_by_reason_and_authority
    (c : CommunicationsCase) (rule : ClericPeriodicalPermission c)
    (attack : c.periodicPublicationAttacksFaithOrMorals)
    (author : c.clericOrReligiousWrites) :
    c.graveOrJustReason ∧ c.localOrdinaryPermission := rule ⟨attack, author⟩

theorem media_user_duty_is_conditional_on_faithful_user_status
    (c : CommunicationsCase) (rule : MediaUserResponsibility c)
    (faithful : c.faithful) : c.usersSupportTruthJusticeAndCharity := rule faithful

theorem scripture_translation_model_requires_both_quality_conditions
    (c : CommunicationsCase) (rule : ScriptureTranslationPreparation c)
    (translation : c.work = .scriptureTranslation) :
    c.translationHasSoundExplanations ∧ c.translationPreparedEcumenically :=
  rule translation

theorem prayer_book_publication_requires_local_ordinary_license
    (c : CommunicationsCase) (rule : PrayerBookPublicationGate c)
    (prayerBook : c.work = .prayerBook) : c.prayerBookHasOrdinaryLicense := rule prayerBook

theorem catholic_title_requires_competent_consent
    (x : EducationCase) (h : CatholicSchoolTitlePermitted x) :
    x.competentAuthorityConsentToName := h

theorem catholic_school_definition_requires_juridic_person_and_doctrinal_basis
    (x : EducationCase) (h : CatholicSchoolStatus x) :
    x.ecclesiasticalJuridicPerson ∧ x.catholicDoctrineBasis := ⟨h.2.2.1, h.2.2.2.1⟩

theorem catholic_school_status_includes_teacher_competence
    (x : EducationCase) (h : CatholicSchoolStatus x) : x.teacherCatholicCompetence :=
  h.2.2.2.2.1

theorem catholic_school_without_title_consent_is_not_modeled_as_named_catholic
    (x : EducationCase) (noConsent : ¬ x.competentAuthorityConsentToName) :
    ¬ CatholicSchoolStatus x := by
  intro h
  exact noConsent h.2.2.2.2.2

theorem oversight_does_not_follow_from_school_status_alone
    (x : EducationCase) (noOversight : ¬ x.diocesanOversight) :
    ¬ DiocesanSchoolSupervisionSatisfied x := by
  intro h
  exact noOversight h.1

theorem diocesan_school_supervision_has_oversight_and_teacher_approval
    (x : EducationCase) (h : DiocesanSchoolSupervisionSatisfied x) :
    x.diocesanOversight ∧ x.religionTeacherApproved := h

structure UniversityCase where
  provider : EducationProvider
  competentEcclesiasticalAuthority : Prop
  catholicIdentity : Prop
  catholicTitleUsed : Prop
  consentToTitle : Prop
  ecclesiasticalErectionByApostolicSee : Prop
  statutesApprovedByApostolicSee : Prop
  studyProgramApprovedByApostolicSee : Prop
  ecclesiasticalDegrees : Prop
  degreeAuthorityByApostolicSee : Prop
  theologicalTeachersMandated : Prop
  ecclesiasticalAuthorityMandate : Prop
  pastoralCareForStudents : Prop
  particularLawRespected : Prop
  catholicUniversity : Prop
  qualifiedProfessors : Prop
  professorAppointmentByCompetentAuthority : Prop
  academicFreedomWithinCatholicDoctrine : Prop
  theologicalFacultyOrInstitute : Prop
  suitableStudentsAdmitted : Prop
  conferenceProvidesHigherInstitutesWhenFeasible : Prop
  ecclesiasticalAuthorityCooperation : Prop
  bishopSupervisesCatholicUniversity : Prop
  theologyLecturesInCatholicUniversity : Prop
  ecclesiasticalUniversityNormsApplyToOtherInstitutes : Prop
  ecclesiasticalUniversityAppliesCanons810812813 : Prop
  studentsHaveRequiredAptitude : Prop
  bishopProvidesHigherInstitutesWhenFeasible : Prop
  theologicalLecturesTreatFaithOrMorals : Prop

def CatholicUniversityTitle (u : UniversityCase) : Prop :=
  u.provider = .catholicUniversity ∧ u.catholicIdentity ∧
  u.catholicTitleUsed ∧ u.consentToTitle

def EcclesiasticalUniversityValidlyErected (u : UniversityCase) : Prop :=
  u.provider = .ecclesiasticalUniversity ∧ u.ecclesiasticalErectionByApostolicSee ∧
  u.statutesApprovedByApostolicSee ∧ u.studyProgramApprovedByApostolicSee

def EcclesiasticalUniversityFormationPlan (u : UniversityCase) : Prop :=
  u.provider = .ecclesiasticalUniversity ∧ u.statutesApprovedByApostolicSee ∧
  u.studyProgramApprovedByApostolicSee

def EcclesiasticalDegreeAuthority (u : UniversityCase) : Prop :=
  u.ecclesiasticalDegrees ∧ u.degreeAuthorityByApostolicSee

def TheologyTeacherMandate (u : UniversityCase) : Prop :=
  u.theologicalTeachersMandated ∧ u.ecclesiasticalAuthorityMandate

def CatholicUniversityGovernance (u : UniversityCase) : Prop :=
  u.catholicUniversity ∧ u.qualifiedProfessors ∧
  u.professorAppointmentByCompetentAuthority ∧
  u.academicFreedomWithinCatholicDoctrine

def HigherTheologicalFormation (u : UniversityCase) : Prop :=
  u.theologicalFacultyOrInstitute ∧ u.suitableStudentsAdmitted

def InteruniversityCooperation (u : UniversityCase) : Prop :=
  u.ecclesiasticalAuthorityCooperation

def StudentPastoralCare (u : UniversityCase) : Prop := u.pastoralCareForStudents

def HigherInstituteProvisionWhenFeasible (u : UniversityCase) : Prop :=
  u.conferenceProvidesHigherInstitutesWhenFeasible ∧ u.bishopProvidesHigherInstitutesWhenFeasible

def OtherHigherInstituteRespectsParticularLaw (u : UniversityCase) : Prop :=
  u.particularLawRespected ∧ u.ecclesiasticalUniversityNormsApplyToOtherInstitutes

def BishopSupervisesCatholicUniversity (u : UniversityCase) : Prop :=
  u.bishopSupervisesCatholicUniversity

def TheologyLecturesInCatholicUniversity (u : UniversityCase) : Prop :=
  u.theologyLecturesInCatholicUniversity ∧ u.theologicalLecturesTreatFaithOrMorals

def EcclesiasticalUniversityObservesCatholicNorms (u : UniversityCase) : Prop :=
  u.ecclesiasticalUniversityAppliesCanons810812813

def SuitableStudentsForHigherStudy (u : UniversityCase) : Prop :=
  u.studentsHaveRequiredAptitude

structure HigherStudyCandidateByCanon819 where
  goodOfDioceseRequiresStudy : Prop
  goodOfInstituteRequiresStudy : Prop
  goodOfUniversalChurchRequiresStudy : Prop
  candidateIsYoungPerson : Prop
  candidateIsCleric : Prop
  candidateIsInstituteMember : Prop
  candidateOutstandingInCharacter : Prop
  candidateOutstandingInVirtue : Prop
  candidateOutstandingInTalent : Prop
  sentToEcclesiasticalUniversityOrFaculty : Prop

def HigherStudyDutyByCanon819 (u : HigherStudyCandidateByCanon819) : Prop :=
  (u.goodOfDioceseRequiresStudy \/ u.goodOfInstituteRequiresStudy \/
    u.goodOfUniversalChurchRequiresStudy) ->
    ((u.candidateIsYoungPerson \/ u.candidateIsCleric \/ u.candidateIsInstituteMember) /\
      u.candidateOutstandingInCharacter /\ u.candidateOutstandingInVirtue /\
      u.candidateOutstandingInTalent) ->
    u.sentToEcclesiasticalUniversityOrFaculty

theorem canon819_required_study_is_conditioned_on_church_good_and_listed_qualities
    (u : HigherStudyCandidateByCanon819) (h : HigherStudyDutyByCanon819 u)
    (good : u.goodOfDioceseRequiresStudy \/ u.goodOfInstituteRequiresStudy \/
      u.goodOfUniversalChurchRequiresStudy)
    (candidate : (u.candidateIsYoungPerson \/ u.candidateIsCleric \/
      u.candidateIsInstituteMember) /\ u.candidateOutstandingInCharacter /\
      u.candidateOutstandingInVirtue /\ u.candidateOutstandingInTalent) :
    u.sentToEcclesiasticalUniversityOrFaculty := h good candidate

theorem higher_institute_provision_is_conditioned_by_feasibility
    (u : UniversityCase) (h : HigherInstituteProvisionWhenFeasible u) :
    u.conferenceProvidesHigherInstitutesWhenFeasible ∧ u.bishopProvidesHigherInstitutesWhenFeasible := h

theorem interuniversity_cooperation_requires_ecclesiastical_support
    (u : UniversityCase) (h : InteruniversityCooperation u) :
    u.ecclesiasticalAuthorityCooperation := h

theorem other_higher_institute_retains_particular_law
    (u : UniversityCase) (h : OtherHigherInstituteRespectsParticularLaw u) :
    u.particularLawRespected := h.1

theorem other_higher_institute_applies_named_teaching_and_care_norms
    (u : UniversityCase) (h : OtherHigherInstituteRespectsParticularLaw u) :
    u.ecclesiasticalUniversityNormsApplyToOtherInstitutes := h.2

theorem bishops_have_oversight_of_catholic_universities
    (u : UniversityCase) (h : BishopSupervisesCatholicUniversity u) :
    u.bishopSupervisesCatholicUniversity := h

theorem theology_lectures_are_provided_in_catholic_universities
    (u : UniversityCase) (h : TheologyLecturesInCatholicUniversity u) :
    u.theologyLecturesInCatholicUniversity ∧ u.theologicalLecturesTreatFaithOrMorals := h

theorem ecclesiastical_university_observes_catholic_university_rules
    (u : UniversityCase) (h : EcclesiasticalUniversityObservesCatholicNorms u) :
    u.ecclesiasticalUniversityAppliesCanons810812813 := h

theorem higher_study_candidates_must_have_aptitude
    (u : UniversityCase) (h : SuitableStudentsForHigherStudy u) :
    u.studentsHaveRequiredAptitude := h

theorem catholic_university_governance_requires_qualified_teachers_and_authority
    (u : UniversityCase) (h : CatholicUniversityGovernance u) :
    u.qualifiedProfessors ∧ u.professorAppointmentByCompetentAuthority := ⟨h.2.1, h.2.2.1⟩

theorem higher_theological_formation_includes_suitable_students
    (u : UniversityCase) (h : HigherTheologicalFormation u) : u.suitableStudentsAdmitted := h.2

theorem ecclesial_student_pastoral_care_is_explicitly_modeled
    (u : UniversityCase) (h : StudentPastoralCare u) : u.pastoralCareForStudents := h

theorem catholic_university_name_needs_consent
    (u : UniversityCase) (h : CatholicUniversityTitle u) : u.consentToTitle := h.2.2.2

theorem unerected_institution_cannot_satisfy_ecclesiastical_university_model
    (u : UniversityCase) (notErected : ¬ u.ecclesiasticalErectionByApostolicSee) :
    ¬ EcclesiasticalUniversityValidlyErected u := by
  intro h
  exact notErected h.2.1

theorem ecclesiastical_university_statutes_and_program_need_see_approval
    (u : UniversityCase) (h : EcclesiasticalUniversityFormationPlan u) :
    u.statutesApprovedByApostolicSee ∧ u.studyProgramApprovedByApostolicSee :=
  ⟨h.2.1, h.2.2⟩

theorem ecclesiastical_degrees_need_see_authority
    (u : UniversityCase) (h : EcclesiasticalDegreeAuthority u) :
    u.degreeAuthorityByApostolicSee := h.2

theorem theology_teaching_without_mandate_fails
    (u : UniversityCase) (noMandate : ¬ u.ecclesiasticalAuthorityMandate) :
    ¬ TheologyTeacherMandate u := by
  intro h
  exact noMandate h.2

structure PublicationCase where
  work : PrintedWork
  originalEdition : Prop
  newEditionOrTranslation : Prop
  publicDissemination : Prop
  usedAsReligiousTextbook : Prop
  catholicFaithfulPublisher : Prop
  preparedWithSeparatedBrethren : Prop
  translationHasAppropriateAnnotations : Prop
  episcopalConferencePermission : Prop
  scriptureApprovedByApostolicSee : Prop
  scriptureApprovedByEpiscopalConference : Prop
  translationApprovedByApostolicSee : Prop
  translationApprovedByEpiscopalConference : Prop
  translationHasNecessaryAndSufficientAnnotations : Prop
  apostolicSeeApproval : Prop
  episcopalConferenceApproval : Prop
  localOrdinaryLicense : Prop
  competentEcclesiasticalApproval : Prop
  censorAppointed : Prop
  writtenCensorOpinion : Prop
  censorImpartial : Prop
  positiveCensorOpinion : Prop
  ordinaryGrantsLicense : Prop
  diocesanBookReuse : Prop
  competentAuthorityPermissionForReuse : Prop
  clergyOrReligiousAuthor : Prop
  faithfulWriter : Prop
  periodicPublicationAttacksFaithOrMorals : Prop
  publicationTreatsReligionOrMorals : Prop
  justReasonForHostilePeriodical : Prop
  clericPermissionForHostilePeriodical : Prop
  religiousMajorSuperiorPermission : Prop
  bookShownSoldOrDistributedInChurch : Prop
  bookHasRequiredApprovalOrLicense : Prop
  originalLicenseGranted : Prop
  newEditionHasSeparateApproval : Prop
  collectionOfEcclesiasticalActs : Prop
  actsCollectionHasIssuingAuthorityPermission : Prop
  censorWrittenJudgment : Prop
  licenseRemainsOrdinaryPrudentialDecision : Prop
  censorCommissionedByOrdinary : Prop
  censorApprovedPerson : Prop
  recommendedApprovalForReligiousOrMoralWork : Prop
  subsequentlyApprovedByCompetentEcclesiasticalAuthority : Prop

def ScripturePublicationGate (p : PublicationCase) : Prop :=
  p.work = .scripture ∧ (p.apostolicSeeApproval ∨ p.episcopalConferenceApproval)

def ScriptureTranslationGate (p : PublicationCase) : Prop :=
  p.work = .scriptureTranslation ∧
  (p.apostolicSeeApproval ∨ p.episcopalConferenceApproval)

theorem scripture_translation_requires_named_approval
    (p : PublicationCase) (h : ScriptureTranslationGate p) :
    p.apostolicSeeApproval ∨ p.episcopalConferenceApproval := h.2

def ScriptureTranslationSameAuthorityByCanon825p1 (p : PublicationCase) : Prop :=
  p.work = .scriptureTranslation →
    ((p.scriptureApprovedByApostolicSee ∧ p.translationApprovedByApostolicSee) ∨
      (p.scriptureApprovedByEpiscopalConference ∧
        p.translationApprovedByEpiscopalConference)) ∧
      p.translationHasNecessaryAndSufficientAnnotations

theorem canon825p1_translation_uses_same_approving_authority_and_annotations
    (p : PublicationCase) (rule : ScriptureTranslationSameAuthorityByCanon825p1 p)
    (translation : p.work = .scriptureTranslation) :
    ((p.scriptureApprovedByApostolicSee ∧ p.translationApprovedByApostolicSee) ∨
      (p.scriptureApprovedByEpiscopalConference ∧
        p.translationApprovedByEpiscopalConference)) ∧
      p.translationHasNecessaryAndSufficientAnnotations := rule translation

def CatholicFaithfulScriptureTranslationByCanon825p2 (p : PublicationCase) : Prop :=
  p.work = .scriptureTranslation →
    (p.catholicFaithfulPublisher ∧ p.preparedWithSeparatedBrethren ∧
      p.translationHasAppropriateAnnotations ∧ p.episcopalConferencePermission)

theorem canon825p2_translation_has_collaboration_annotations_and_conference_permission
    (p : PublicationCase) (rule : CatholicFaithfulScriptureTranslationByCanon825p2 p)
    (translation : p.work = .scriptureTranslation) :
    p.catholicFaithfulPublisher ∧ p.preparedWithSeparatedBrethren ∧
      p.translationHasAppropriateAnnotations ∧ p.episcopalConferencePermission :=
  rule translation

def LiturgicalReeditionGate (p : PublicationCase) : Prop :=
  p.work = .liturgicalBook ∧ p.newEditionOrTranslation ∧
  p.apostolicSeeApproval ∧ p.episcopalConferenceApproval

def CatecheticalPublicationGate (p : PublicationCase) : Prop :=
  (p.work = .catechism ∨ p.work = .catecheticalText) ∧
  (p.competentEcclesiasticalApproval ∨ p.localOrdinaryLicense)

def PublicReligiousBookGate (p : PublicationCase) : Prop :=
  p.publicDissemination ∧ (p.work = .theologyOrReligion) →
    (p.localOrdinaryLicense ∨ p.competentEcclesiasticalApproval)

theorem public_theology_book_requires_license_or_approval
    (p : PublicationCase) (rule : PublicReligiousBookGate p)
    (isPublic : p.publicDissemination) (work : p.work = .theologyOrReligion) :
    p.localOrdinaryLicense ∨ p.competentEcclesiasticalApproval := rule ⟨isPublic, work⟩

def ReligiousTextbookUseGate (p : PublicationCase) : Prop :=
  ((p.work = .scriptureTreatise ∨ p.work = .theology ∨ p.work = .canonLaw ∨
    p.work = .ecclesiasticalHistory ∨ p.work = .religiousOrMoralDiscipline) ∧
    p.usedAsReligiousTextbook) →
    (p.competentEcclesiasticalApproval ∨
      p.subsequentlyApprovedByCompetentEcclesiasticalAuthority)

theorem religious_textbook_use_requires_competent_ecclesiastical_approval
    (p : PublicationCase) (rule : ReligiousTextbookUseGate p)
    (religiousWork : p.work = .scriptureTreatise ∨ p.work = .theology ∨
      p.work = .canonLaw ∨ p.work = .ecclesiasticalHistory ∨
      p.work = .religiousOrMoralDiscipline)
    (usedAsTextbook : p.usedAsReligiousTextbook) :
    p.competentEcclesiasticalApproval ∨
      p.subsequentlyApprovedByCompetentEcclesiasticalAuthority :=
  rule ⟨religiousWork, usedAsTextbook⟩

def OrdinaryJudgmentRecommendationByCanon827p3 (p : PublicationCase) : Prop :=
  (((p.work = .scriptureTreatise ∨ p.work = .theology ∨ p.work = .canonLaw ∨
    p.work = .ecclesiasticalHistory ∨ p.work = .religiousOrMoralDiscipline) ∧
      ¬ p.usedAsReligiousTextbook) ∨ p.publicationTreatsReligionOrMorals) →
    p.recommendedApprovalForReligiousOrMoralWork

theorem nontext_religious_or_moral_writings_are_recommended_for_ordinary_judgment
    (p : PublicationCase) (rule : OrdinaryJudgmentRecommendationByCanon827p3 p)
    (work : (p.work = .scriptureTreatise ∨ p.work = .theology ∨ p.work = .canonLaw ∨
      p.work = .ecclesiasticalHistory ∨ p.work = .religiousOrMoralDiscipline) ∧
      ¬ p.usedAsReligiousTextbook ∨ p.publicationTreatsReligionOrMorals) :
    p.recommendedApprovalForReligiousOrMoralWork := rule work

def ReviewToLicenseRoute (p : PublicationCase) : Prop :=
  p.censorAppointed ∧ p.writtenCensorOpinion ∧ p.censorImpartial ∧
  p.positiveCensorOpinion ∧ p.ordinaryGrantsLicense

def ReprintEcclesiasticalActsGate (p : PublicationCase) : Prop :=
  p.work = .ecclesiasticalActs ∧ p.diocesanBookReuse →
    p.competentAuthorityPermissionForReuse

def HostilePeriodicalWritingGate (p : PublicationCase) : Prop :=
  p.periodicPublicationAttacksFaithOrMorals ∧ p.clergyOrReligiousAuthor →
    p.clericPermissionForHostilePeriodical

def FaithfulHostilePeriodicalRestriction (p : PublicationCase) : Prop :=
  p.periodicPublicationAttacksFaithOrMorals ∧ p.faithfulWriter →
    p.justReasonForHostilePeriodical

def ReligiousMemberPublicationGate (p : PublicationCase) : Prop :=
  p.clergyOrReligiousAuthor ∧ p.publicationTreatsReligionOrMorals →
    p.religiousMajorSuperiorPermission

def CatecheticalPublicUseGate (p : PublicationCase) : Prop :=
  (p.work = .catechism ∨ p.work = .catecheticalText) →
    (p.competentEcclesiasticalApproval ∨ p.localOrdinaryLicense)

theorem catechetical_publication_requires_ecclesiastical_approval
    (p : PublicationCase) (rule : CatecheticalPublicUseGate p)
    (catechetical : p.work = .catechism ∨ p.work = .catecheticalText) :
    p.competentEcclesiasticalApproval ∨ p.localOrdinaryLicense := rule catechetical

def RecommendApprovalForReligiousWork (p : PublicationCase) : Prop :=
  p.work = .theologyOrReligion → p.recommendedApprovalForReligiousOrMoralWork

def ReligiousWorkInChurchGateFromFacts
    (publicationTreatsReligionOrMorals : Prop)
    (bookShownSoldOrDistributedInChurch : Prop)
    (bookHasRequiredApprovalOrLicense : Prop) : Prop :=
  (publicationTreatsReligionOrMorals /\ bookShownSoldOrDistributedInChurch) ->
    bookHasRequiredApprovalOrLicense

def ReligiousWorkInChurchGate (p : PublicationCase) : Prop :=
  ReligiousWorkInChurchGateFromFacts p.publicationTreatsReligionOrMorals
    p.bookShownSoldOrDistributedInChurch p.bookHasRequiredApprovalOrLicense

def NewEditionSeparatePermission (p : PublicationCase) : Prop :=
  p.originalEdition ∧ p.originalLicenseGranted ∧ p.newEditionOrTranslation →
    p.newEditionHasSeparateApproval

def EcclesiasticalActsCollectionReprint (p : PublicationCase) : Prop :=
  p.collectionOfEcclesiasticalActs → p.actsCollectionHasIssuingAuthorityPermission

def CensorAppointmentRoute (p : PublicationCase) : Prop :=
  p.censorCommissionedByOrdinary ∨ p.censorApprovedPerson

def WrittenCensorReview (p : PublicationCase) : Prop :=
  p.censorAppointed ∧ p.censorWrittenJudgment ∧ p.censorImpartial

theorem canon827p4_religion_or_moral_publication_in_church_needs_approval
    (p : PublicationCase) (rule : ReligiousWorkInChurchGate p)
    (religiousOrMoral : p.publicationTreatsReligionOrMorals)
    (shown : p.bookShownSoldOrDistributedInChurch) : p.bookHasRequiredApprovalOrLicense :=
  rule (And.intro religiousOrMoral shown)

theorem prior_edition_license_does_not_cover_new_edition
    (p : PublicationCase) (rule : NewEditionSeparatePermission p)
    (original : p.originalEdition) (licensed : p.originalLicenseGranted)
    (newEdition : p.newEditionOrTranslation) : p.newEditionHasSeparateApproval :=
  rule ⟨original, licensed, newEdition⟩

theorem unpermitted_acts_collection_reprint_fails_gate
    (p : PublicationCase) (rule : EcclesiasticalActsCollectionReprint p)
    (collection : p.collectionOfEcclesiasticalActs)
    (noPermission : ¬ p.actsCollectionHasIssuingAuthorityPermission) :
    False := noPermission (rule collection)

theorem review_requires_written_impartial_censor_judgment
    (p : PublicationCase) (h : WrittenCensorReview p) :
    p.censorWrittenJudgment ∧ p.censorImpartial := ⟨h.2.1, h.2.2⟩

theorem censor_route_requires_ordinary_commission_or_approval
    (p : PublicationCase) (h : CensorAppointmentRoute p) :
    p.censorCommissionedByOrdinary ∨ p.censorApprovedPerson := h

theorem religious_member_needs_major_superior_permission
    (p : PublicationCase) (rule : ReligiousMemberPublicationGate p)
    (member : p.clergyOrReligiousAuthor) (subject : p.publicationTreatsReligionOrMorals) :
    p.religiousMajorSuperiorPermission := rule ⟨member, subject⟩

theorem faithful_writer_needs_just_reason_for_hostile_periodical
    (p : PublicationCase) (rule : FaithfulHostilePeriodicalRestriction p)
    (attacks : p.periodicPublicationAttacksFaithOrMorals) (writer : p.faithfulWriter) :
    p.justReasonForHostilePeriodical := rule ⟨attacks, writer⟩

theorem recommended_religious_publication_has_approval_recommendation
    (p : PublicationCase) (rule : RecommendApprovalForReligiousWork p)
    (religionOrMorals : p.work = .theologyOrReligion) :
    p.recommendedApprovalForReligiousOrMoralWork := rule religionOrMorals

theorem scripture_republication_requires_one_named_approval
    (p : PublicationCase) (h : ScripturePublicationGate p) :
    p.apostolicSeeApproval ∨ p.episcopalConferenceApproval := h.2

theorem new_liturgical_edition_needs_both_approval_levels
    (p : PublicationCase) (h : LiturgicalReeditionGate p) :
    p.apostolicSeeApproval ∧ p.episcopalConferenceApproval := ⟨h.2.2.1, h.2.2.2⟩

theorem negative_censor_report_does_not_satisfy_review_to_license
    (p : PublicationCase) (negative : ¬ p.positiveCensorOpinion) :
    ¬ ReviewToLicenseRoute p := by
  rintro ⟨_, _, _, positive, _⟩
  exact negative positive

theorem reprint_requires_permission_in_modeled_scope
    (p : PublicationCase) (h : ReprintEcclesiasticalActsGate p)
    (acts : p.work = .ecclesiasticalActs) (reuse : p.diocesanBookReuse) :
    p.competentAuthorityPermissionForReuse := h ⟨acts, reuse⟩

theorem cleric_periodical_permission_is_not_replaced_by_just_reason
    (p : PublicationCase) (h : HostilePeriodicalWritingGate p)
    (attacks : p.periodicPublicationAttacksFaithOrMorals)
    (author : p.clergyOrReligiousAuthor) : p.clericPermissionForHostilePeriodical :=
  h ⟨attacks, author⟩

inductive ProfessionOffice where
  | councilVoter | councilPresident | cardinal | bishop | bishopEquivalent
  | diocesanAdministrator | vicarGeneral | vicarEpiscopal | judicialVicar
  | pastor | seminaryRector | theologyTeacher | philosophyTeacher
  | catholicUniversityRector | catholicUniversityProfessor | religiousSuperior
  deriving DecidableEq, Repr

inductive ProfessionVenue where
  | councilPresident | councilPresidentOrDelegate | beforeCouncil | apostolicDelegate | collegeOfConsultors
  | diocesanBishop | localOrdinary | grandChancellor
  | majorSuperior | statuteSpecified
  deriving DecidableEq, Repr

structure ProfessionCase where
  office : ProfessionOffice
  venue : ProfessionVenue
  officeHeld : Prop
  personalAct : Prop
  approvedFormula : Prop
  deliberativeOrConsultativeVote : Prop
  promotedToCardinalOrBishop : Prop
  statutesObserved : Prop

def ProfessionRequired (p : ProfessionCase) : Prop :=
  p.officeHeld ∧ p.personalAct ∧ p.approvedFormula

def ProfessionVenueMatchesOffice (p : ProfessionCase) : Prop :=
  match p.office, p.venue with
  | .councilVoter, .councilPresident => p.deliberativeOrConsultativeVote
  | .councilVoter, .councilPresidentOrDelegate => p.deliberativeOrConsultativeVote
  | .councilPresident, .beforeCouncil => True
  | .cardinal, .statuteSpecified => p.statutesObserved
  | .bishop, .apostolicDelegate => p.promotedToCardinalOrBishop
  | .bishopEquivalent, .apostolicDelegate => True
  | .diocesanAdministrator, .collegeOfConsultors => True
  | .vicarGeneral, .diocesanBishop => True
  | .vicarEpiscopal, .diocesanBishop => True
  | .judicialVicar, .diocesanBishop => True
  | .pastor, .localOrdinary => True
  | .seminaryRector, .localOrdinary => True
  | .theologyTeacher, .localOrdinary => True
  | .philosophyTeacher, .localOrdinary => True
  | .catholicUniversityRector, .grandChancellor => True
  | .catholicUniversityRector, .localOrdinary => True
  | .catholicUniversityProfessor, .grandChancellor => True
  | .catholicUniversityProfessor, .localOrdinary => True
  | .religiousSuperior, .majorSuperior => p.statutesObserved
  | _, _ => False

def ProfessionDutyByCanon833 (p : ProfessionCase) : Prop :=
  ProfessionRequired p ∧ ProfessionVenueMatchesOffice p

theorem profession_is_personal_and_uses_approved_formula
    (p : ProfessionCase) (h : ProfessionRequired p) : p.personalAct ∧ p.approvedFormula :=
  ⟨h.2.1, h.2.2⟩

theorem canon833_profession_preserves_formula_and_forum_requirement
    (p : ProfessionCase) (h : ProfessionDutyByCanon833 p) :
    p.personalAct ∧ p.approvedFormula ∧ ProfessionVenueMatchesOffice p :=
  ⟨h.1.2.1, h.1.2.2, h.2⟩

theorem council_consultative_vote_is_within_profession_rule
    (p : ProfessionCase) (office : p.office = .councilVoter)
    (venue : p.venue = .councilPresident) (rule : ProfessionVenueMatchesOffice p) :
    p.deliberativeOrConsultativeVote := by
  simpa [ProfessionVenueMatchesOffice, office, venue] using rule

theorem cardinal_profession_requires_statutory_venue
    (p : ProfessionCase) (office : p.office = .cardinal)
    (venue : p.venue = .statuteSpecified) (rule : ProfessionVenueMatchesOffice p) :
    p.statutesObserved := by
  simpa [ProfessionVenueMatchesOffice, office, venue] using rule

theorem cardinal_at_local_ordinary_does_not_match_canon833_forum
    (p : ProfessionCase) (office : p.office = .cardinal)
    (venue : p.venue = .localOrdinary) : ¬ ProfessionVenueMatchesOffice p := by
  simp [ProfessionVenueMatchesOffice, office, venue]

end CanonLaw.Stage4.EducationAndPublication
