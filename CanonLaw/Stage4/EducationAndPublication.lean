import CanonLaw.Stage4.TeachingAuthority
import CanonLaw.Stage4.JuridicPersons

/-! Typed models for Book III's education, publication, and profession rules. -/
namespace CanonLaw.Stage4.EducationAndPublication

inductive EducationProvider where
  | parent | civilSociety | particularChurch | religiousInstitute
  | catholicSchool | catholicUniversity | ecclesiasticalUniversity
  deriving DecidableEq, Repr

structure EcclesialHigherEducationRight where
  churchHasRightToErectUniversities : Prop
  churchHasRightToDirectUniversities : Prop
  universitiesAimAtDeeperHumanCulture : Prop
  universitiesAimAtFullerDevelopmentOfHumanPerson : Prop
  universitiesAimAtFulfillingChurchTeachingFunction : Prop

def EcclesialHigherEducationByCanon807 (u : EcclesialHigherEducationRight) : Prop :=
  u.churchHasRightToErectUniversities ∧ u.churchHasRightToDirectUniversities ∧
  u.universitiesAimAtDeeperHumanCulture ∧ u.universitiesAimAtFullerDevelopmentOfHumanPerson ∧
  u.universitiesAimAtFulfillingChurchTeachingFunction

theorem ecclesial_university_right_has_church_mission_purpose
    (u : EcclesialHigherEducationRight) (rule : EcclesialHigherEducationByCanon807 u) :
    u.universitiesAimAtDeeperHumanCulture ∧ u.universitiesAimAtFullerDevelopmentOfHumanPerson ∧
      u.universitiesAimAtFulfillingChurchTeachingFunction := rule.2.2

structure EcclesiasticalUniversityPurposeCase where
  ecclesiasticalUniversity : Prop
  ecclesiasticalFaculty : Prop
  properToChurchByItsFunctionOfProclaimingRevealedTruth : Prop
  discipline : Type
  sacredDiscipline : discipline → Prop
  disciplineConnectedToSacred : discipline → Prop
  institutionAimsAtResearchingDiscipline : discipline → Prop
  institutionAimsAtScientificallyInstructingStudentsInDiscipline : discipline → Prop

def EcclesiasticalUniversityPurpose (u : EcclesiasticalUniversityPurposeCase) : Prop :=
  (u.ecclesiasticalUniversity ∨ u.ecclesiasticalFaculty) →
    u.properToChurchByItsFunctionOfProclaimingRevealedTruth ∧
    (∀ d, (u.sacredDiscipline d ∨ u.disciplineConnectedToSacred d) →
      u.institutionAimsAtResearchingDiscipline d ∧ u.institutionAimsAtScientificallyInstructingStudentsInDiscipline d)

theorem ecclesiastical_higher_institute_has_both_named_purposes
    (u : EcclesiasticalUniversityPurposeCase) (rule : EcclesiasticalUniversityPurpose u)
    (scope : u.ecclesiasticalUniversity ∨ u.ecclesiasticalFaculty) (d : u.discipline)
    (sacredOrConnected : u.sacredDiscipline d ∨ u.disciplineConnectedToSacred d) :
    u.institutionAimsAtResearchingDiscipline d ∧ u.institutionAimsAtScientificallyInstructingStudentsInDiscipline d :=
  (rule scope).2 d sacredOrConnected

structure ParentSchoolPlacement where
  parentOfChild : Prop
  canEntrustChildToSchoolProvidingCatholicEducation : Prop
  dutyToEntrustChildToSchoolProvidingCatholicEducation : Prop
  dutyToEnsureDueCatholicEducationOutsideSchool : Prop

def ParentPlacementByCanon798 (p : ParentSchoolPlacement) : Prop :=
  p.parentOfChild →
    (p.canEntrustChildToSchoolProvidingCatholicEducation →
      p.dutyToEntrustChildToSchoolProvidingCatholicEducation) ∧
    (¬ p.canEntrustChildToSchoolProvidingCatholicEducation →
      p.dutyToEnsureDueCatholicEducationOutsideSchool)

theorem canon798_ability_to_entrust_to_school_providing_catholic_education_triggers_duty
    (p : ParentSchoolPlacement) (rule : ParentPlacementByCanon798 p) (parent : p.parentOfChild)
    (able : p.canEntrustChildToSchoolProvidingCatholicEducation) :
    p.dutyToEntrustChildToSchoolProvidingCatholicEducation := (rule parent).1 able

theorem canon798_inability_triggers_due_catholic_education_outside_school
    (p : ParentSchoolPlacement) (rule : ParentPlacementByCanon798 p) (parent : p.parentOfChild)
    (unable : ¬ p.canEntrustChildToSchoolProvidingCatholicEducation) :
    p.dutyToEnsureDueCatholicEducationOutsideSchool := (rule parent).2 unable

theorem canon798_ability_without_placement_duty_fails_model
    (p : ParentSchoolPlacement) (parent : p.parentOfChild)
    (able : p.canEntrustChildToSchoolProvidingCatholicEducation)
    (noDuty : ¬ p.dutyToEntrustChildToSchoolProvidingCatholicEducation) : ¬ ParentPlacementByCanon798 p :=
  fun rule => noDuty ((rule parent).1 able)

structure SchoolAidToParents where
  school : Prop
  schoolIsPrincipalAidToParentsInFulfillingEducation : Prop
  faithful : Type
  christianFaithful : faithful → Prop
  faithfulBoundToEsteemSchoolAmongEducationMeans : faithful → Prop

def SchoolAidByCanon796 (s : SchoolAidToParents) : Prop :=
  s.school → s.schoolIsPrincipalAidToParentsInFulfillingEducation ∧
    (∀ person, s.christianFaithful person → s.faithfulBoundToEsteemSchoolAmongEducationMeans person)

theorem school_is_formalized_as_aid_to_parental_education
    (s : SchoolAidToParents) (rule : SchoolAidByCanon796 s) (school : s.school) :
    s.schoolIsPrincipalAidToParentsInFulfillingEducation ∧
    (∀ person, s.christianFaithful person → s.faithfulBoundToEsteemSchoolAmongEducationMeans person) :=
  rule school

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

structure ParentEducationCase where
  parentOfChild : Prop
  takesPlaceOfParentOfChild : Prop
  catholicParentOfChild : Prop
  rightToEducateChild : Prop
  dutyToEducateChild : Prop
  rightToChooseMeansForMoreSuitableCatholicEducationGivenLocalCircumstances : Prop
  rightToChooseInstitutionsForMoreSuitableCatholicEducationGivenLocalCircumstances : Prop
  dutyToChooseMeansForMoreSuitableCatholicEducationGivenLocalCircumstances : Prop
  dutyToChooseInstitutionsForMoreSuitableCatholicEducationGivenLocalCircumstances : Prop

def ParentEducationRightAndDuty (x : ParentEducationCase) : Prop :=
  ((x.parentOfChild ∨ x.takesPlaceOfParentOfChild ∨ x.catholicParentOfChild) →
    x.rightToEducateChild ∧ x.dutyToEducateChild) ∧
  (x.catholicParentOfChild →
    x.rightToChooseMeansForMoreSuitableCatholicEducationGivenLocalCircumstances ∧
    x.rightToChooseInstitutionsForMoreSuitableCatholicEducationGivenLocalCircumstances ∧
    x.dutyToChooseMeansForMoreSuitableCatholicEducationGivenLocalCircumstances ∧
    x.dutyToChooseInstitutionsForMoreSuitableCatholicEducationGivenLocalCircumstances)

theorem canon793p1_parent_or_substitute_has_education_right_and_duty
    (x : ParentEducationCase) (rule : ParentEducationRightAndDuty x)
    (scope : x.parentOfChild ∨ x.takesPlaceOfParentOfChild ∨ x.catholicParentOfChild) :
    x.rightToEducateChild ∧ x.dutyToEducateChild := rule.1 scope

theorem canon793p1_catholic_parent_has_right_and_duty_of_suitable_local_choice
    (x : ParentEducationCase) (rule : ParentEducationRightAndDuty x) (catholic : x.catholicParentOfChild) :
    x.rightToChooseMeansForMoreSuitableCatholicEducationGivenLocalCircumstances ∧
      x.rightToChooseInstitutionsForMoreSuitableCatholicEducationGivenLocalCircumstances ∧
      x.dutyToChooseMeansForMoreSuitableCatholicEducationGivenLocalCircumstances ∧
      x.dutyToChooseInstitutionsForMoreSuitableCatholicEducationGivenLocalCircumstances := rule.2 catholic

structure ParentCivilEducationAssistanceCase where
  parent : Prop
  assistance : Type
  needsAssistanceToSecureCatholicEducationOfChild : assistance → Prop
  civilSocietyToProvideAssistance : assistance → Prop
  parentHasRightToBenefitFromAssistance : assistance → Prop

def ParentalCivilAssistanceByCanon793p2 (x : ParentCivilEducationAssistanceCase) : Prop :=
  x.parent → ∀ assistance, x.needsAssistanceToSecureCatholicEducationOfChild assistance →
    x.civilSocietyToProvideAssistance assistance ∧ x.parentHasRightToBenefitFromAssistance assistance

theorem canon793p2_parent_has_right_to_needed_civil_assistance
    (x : ParentCivilEducationAssistanceCase) (rule : ParentalCivilAssistanceByCanon793p2 x)
    (parent : x.parent) (assistance : x.assistance)
    (needed : x.needsAssistanceToSecureCatholicEducationOfChild assistance) :
    x.civilSocietyToProvideAssistance assistance ∧ x.parentHasRightToBenefitFromAssistance assistance :=
  rule parent assistance needed

structure EcclesialEducationMissionCase where
  churchHasSpecialDutyToEducate : Prop
  churchHasSpecialRightToEducate : Prop
  churchMissionDivinelyEntrusted : Prop
  person : Type
  missionToAssistPersonTowardsFullnessOfChristianLife : person → Prop

def EcclesialEducationMission (x : EcclesialEducationMissionCase) : Prop :=
  x.churchHasSpecialDutyToEducate ∧ x.churchHasSpecialRightToEducate ∧
  x.churchMissionDivinelyEntrusted ∧
  ∀ person, x.missionToAssistPersonTowardsFullnessOfChristianLife person

theorem canon794p1_church_has_special_education_right_and_duty
    (x : EcclesialEducationMissionCase) (rule : EcclesialEducationMission x) :
    x.churchHasSpecialDutyToEducate ∧ x.churchHasSpecialRightToEducate := ⟨rule.1, rule.2.1⟩

theorem canon794p1_divinely_entrusted_mission_assists_person_towards_christian_fullness
    (x : EcclesialEducationMissionCase) (rule : EcclesialEducationMission x) (person : x.person) :
    x.churchMissionDivinelyEntrusted ∧ x.missionToAssistPersonTowardsFullnessOfChristianLife person :=
  ⟨rule.2.2.1, rule.2.2.2 person⟩

structure CatholicSchoolClassificationCase where
  directedByCompetentEcclesiasticalAuthority : Prop
  directedByPublicEcclesiasticalJuridicPerson : Prop
  recognizedAsCatholicByEcclesiasticalAuthorityInWrittenDocument : Prop

def CatholicSchoolStatus (x : CatholicSchoolClassificationCase) : Prop :=
  x.directedByCompetentEcclesiasticalAuthority ∨ x.directedByPublicEcclesiasticalJuridicPerson ∨
    x.recognizedAsCatholicByEcclesiasticalAuthorityInWrittenDocument

structure CatholicSchoolFormationCase where
  classification : CatholicSchoolClassificationCase
  instructionMustBeGroundedInCatholicDoctrine : Prop
  educationMustBeGroundedInCatholicDoctrine : Prop
  teacher : Type
  teachesAtThisSchool : teacher → Prop
  teacherMustExcelInCorrectDoctrine : teacher → Prop
  teacherMustExcelInIntegrityOfLife : teacher → Prop

def CatholicSchoolFormationByCanon803p2 (x : CatholicSchoolFormationCase) : Prop :=
  CatholicSchoolStatus x.classification →
    x.instructionMustBeGroundedInCatholicDoctrine ∧ x.educationMustBeGroundedInCatholicDoctrine ∧
    (∀ t, x.teachesAtThisSchool t →
      x.teacherMustExcelInCorrectDoctrine t ∧ x.teacherMustExcelInIntegrityOfLife t)

theorem canon803p2_catholic_school_formation_and_teacher_qualities
    (x : CatholicSchoolFormationCase) (rule : CatholicSchoolFormationByCanon803p2 x)
    (status : CatholicSchoolStatus x.classification) (teacher : x.teacher) (teaches : x.teachesAtThisSchool teacher) :
    x.instructionMustBeGroundedInCatholicDoctrine ∧ x.educationMustBeGroundedInCatholicDoctrine ∧
      x.teacherMustExcelInCorrectDoctrine teacher ∧ x.teacherMustExcelInIntegrityOfLife teacher :=
  ⟨(rule status).1, (rule status).2.1, (rule status).2.2 teacher teaches⟩

structure CatholicSchoolNamingCase where
  classification : CatholicSchoolClassificationCase
  actuallyBearsNameCatholicSchool : Prop
  competentEcclesiasticalAuthorityConsentsToName : Prop

def CatholicSchoolTitleByCanon803p3 (x : CatholicSchoolNamingCase) : Prop :=
  x.actuallyBearsNameCatholicSchool → x.competentEcclesiasticalAuthorityConsentsToName

structure DiocesanCatholicSchoolSupervisionCase where
  diocesanBishop : Prop
  classification : CatholicSchoolClassificationCase
  schoolInBishopTerritory : Prop
  foundedByReligiousInstituteMembers : Prop
  directedByReligiousInstituteMembers : Prop
  bishopHasRightToOverseeThisSchool : Prop
  bishopHasRightToVisitThisSchool : Prop
  bishopHasCompetenceToIssueGeneralSchoolPrescripts : Prop
  prescript : Type
  issuedGeneralSchoolPrescriptByThisBishop : prescript → Prop
  prescriptAppliesToThisSchool : prescript → Prop
  religiousDirectorsInternalSchoolAutonomyPreserved : prescript → Prop

def DiocesanSchoolSupervisionByCanon806p1 (x : DiocesanCatholicSchoolSupervisionCase) : Prop :=
  (x.diocesanBishop ∧ CatholicSchoolStatus x.classification ∧ x.schoolInBishopTerritory) →
    x.bishopHasRightToOverseeThisSchool ∧ x.bishopHasRightToVisitThisSchool ∧
    x.bishopHasCompetenceToIssueGeneralSchoolPrescripts ∧
    (∀ prescript, x.issuedGeneralSchoolPrescriptByThisBishop prescript →
      x.prescriptAppliesToThisSchool prescript ∧
      (x.directedByReligiousInstituteMembers → x.religiousDirectorsInternalSchoolAutonomyPreserved prescript))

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

structure ParentSchoolFreedomCase where
  parent : Type
  isParent : parent → Prop
  parentHasTrueFreedomToChooseSchools : parent → Prop
  faithful : Type
  isChristianFaithful : faithful → Prop
  faithfulMustSeekCivilRecognitionOfParentalSchoolFreedom : faithful → parent → Prop
  faithfulMustSeekCivilSupportEvenBySubsidies : faithful → parent → Prop
  faithfulMustSeekSupportWithDistributiveJusticePreserved : faithful → parent → Prop

def ParentalEducationGuarantee (x : ParentSchoolFreedomCase) : Prop :=
  ∀ p, x.isParent p →
    x.parentHasTrueFreedomToChooseSchools p ∧
    (∀ f, x.isChristianFaithful f →
      x.faithfulMustSeekCivilRecognitionOfParentalSchoolFreedom f p ∧
      x.faithfulMustSeekCivilSupportEvenBySubsidies f p ∧
      x.faithfulMustSeekSupportWithDistributiveJusticePreserved f p)

structure IntegralEducationCase where
  educationAimsAtIntegralHumanFormation : Prop
  educationAimsAtPersonsFinalEnd : Prop
  educationAimsAtCommonGoodOfSocieties : Prop
  learner : Type
  child : learner → Prop
  youth : learner → Prop
  learnerWithinEducationalScope : learner → Prop
  nurturingAimsAtHarmoniousPhysicalDevelopment : learner → Prop
  nurturingAimsAtHarmoniousMoralDevelopment : learner → Prop
  nurturingAimsAtHarmoniousIntellectualDevelopment : learner → Prop
  nurturingAimsAtDevelopingResponsibility : learner → Prop
  nurturingAimsAtRightUseOfFreedom : learner → Prop
  nurturingAimsAtActiveSocialParticipation : learner → Prop

def IntegralEducationByCanon795 (x : IntegralEducationCase) : Prop :=
  x.educationAimsAtIntegralHumanFormation ∧ x.educationAimsAtPersonsFinalEnd ∧
  x.educationAimsAtCommonGoodOfSocieties ∧
  (∀ learner, x.learnerWithinEducationalScope learner →
    (x.child learner ∨ x.youth learner) →
    x.nurturingAimsAtHarmoniousPhysicalDevelopment learner ∧
    x.nurturingAimsAtHarmoniousMoralDevelopment learner ∧
    x.nurturingAimsAtHarmoniousIntellectualDevelopment learner ∧
    x.nurturingAimsAtDevelopingResponsibility learner ∧
    x.nurturingAimsAtRightUseOfFreedom learner ∧ x.nurturingAimsAtActiveSocialParticipation learner)

theorem canon795_education_has_integral_final_and_common_good_aims
    (x : IntegralEducationCase) (rule : IntegralEducationByCanon795 x) :
    x.educationAimsAtIntegralHumanFormation ∧ x.educationAimsAtPersonsFinalEnd ∧
      x.educationAimsAtCommonGoodOfSocieties := ⟨rule.1, rule.2.1, rule.2.2.1⟩

theorem canon795_each_child_or_youth_has_six_development_aims
    (x : IntegralEducationCase) (rule : IntegralEducationByCanon795 x)
    (p : x.learner) (scope : x.learnerWithinEducationalScope p) (young : x.child p ∨ x.youth p) :
    x.nurturingAimsAtHarmoniousPhysicalDevelopment p ∧
    x.nurturingAimsAtHarmoniousMoralDevelopment p ∧
    x.nurturingAimsAtHarmoniousIntellectualDevelopment p ∧
    x.nurturingAimsAtDevelopingResponsibility p ∧
    x.nurturingAimsAtRightUseOfFreedom p ∧ x.nurturingAimsAtActiveSocialParticipation p :=
  rule.2.2.2 p scope young

def CatholicSchoolCooperation (e : EducationPolicy) : Prop :=
  e.parentsCooperateWithTeachers ∧ e.catholicSchoolPreferredWhenAvailable ∧
  e.catholicEducationInCivilLaw

def ChurchSchoolGovernance (e : EducationPolicy) : Prop :=
  e.churchMayEstablishAndGovernSchools ∧ e.instituteEducationCharismPreserved ∧
  e.diocesanProfessionalAndTechnicalSchools ∧ e.diocesanVisitAndOversight

structure SchoolParentCooperationCase where
  school : Prop
  parent : Type
  teacher : Type
  parentEntrustedChildToThisSchool : parent → Prop
  teacherOfThisSchool : teacher → Prop
  teacherFulfillingEducationalDuty : teacher → Prop
  parentMustCooperateCloselyWithTeacher : parent → teacher → Prop
  teacherMustCollaborateVeryCloselyWithParent : teacher → parent → Prop
  parentToBeHeardWillingly : parent → Prop
  parentAssociationsToBeEstablished : Prop
  parentAssociationsToBeHighlyEsteemed : Prop
  parentMeetingsToBeEstablished : Prop
  parentMeetingsToBeHighlyEsteemed : Prop

def SchoolParentCooperationByCanon796p2 (x : SchoolParentCooperationCase) : Prop :=
  x.school →
    (∀ p, x.parentEntrustedChildToThisSchool p →
      x.parentToBeHeardWillingly p ∧
      (∀ t, x.teacherOfThisSchool t →
        x.parentMustCooperateCloselyWithTeacher p t ∧
        (x.teacherFulfillingEducationalDuty t → x.teacherMustCollaborateVeryCloselyWithParent t p))) ∧
    ((x.parentAssociationsToBeEstablished ∧ x.parentAssociationsToBeHighlyEsteemed) ∨
      (x.parentMeetingsToBeEstablished ∧ x.parentMeetingsToBeHighlyEsteemed))

theorem canon796p2_parent_and_teacher_mutual_cooperation_and_willing_hearing
    (x : SchoolParentCooperationCase) (rule : SchoolParentCooperationByCanon796p2 x)
    (school : x.school) (p : x.parent) (entrusted : x.parentEntrustedChildToThisSchool p)
    (t : x.teacher) (teacher : x.teacherOfThisSchool t) (fulfilling : x.teacherFulfillingEducationalDuty t) :
    x.parentMustCooperateCloselyWithTeacher p t ∧
      x.teacherMustCollaborateVeryCloselyWithParent t p ∧ x.parentToBeHeardWillingly p :=
  ⟨(((rule school).1 p entrusted).2 t teacher).1,
    (((rule school).1 p entrusted).2 t teacher).2 fulfilling,
    ((rule school).1 p entrusted).1⟩

theorem canon796p2_establish_and_esteem_parent_associations_or_meetings
    (x : SchoolParentCooperationCase) (rule : SchoolParentCooperationByCanon796p2 x)
    (school : x.school) :
    (x.parentAssociationsToBeEstablished ∧ x.parentAssociationsToBeHighlyEsteemed) ∨
      (x.parentMeetingsToBeEstablished ∧ x.parentMeetingsToBeHighlyEsteemed) :=
  (rule school).2

structure CatholicSchoolSupportCase where
  faithful : Type
  christianFaithful : faithful → Prop
  school : Type
  catholicSchool : school → Prop
  faithfulMustFosterSchool : faithful → school → Prop
  faithfulMustAssistEstablishmentAccordingToMeans : faithful → school → Prop
  faithfulMustAssistMaintenanceAccordingToMeans : faithful → school → Prop

def CatholicSchoolSupportByFaithful (x : CatholicSchoolSupportCase) : Prop :=
  ∀ person, x.christianFaithful person → ∀ school, x.catholicSchool school →
    x.faithfulMustFosterSchool person school ∧
    x.faithfulMustAssistEstablishmentAccordingToMeans person school ∧
    x.faithfulMustAssistMaintenanceAccordingToMeans person school

structure CivilEducationProtectionCase where
  person : Type
  christianFaithful : person → Prop
  legislation : Type
  civilLawRegulatingYouthFormation : legislation → Prop
  faithfulMustSeekReligiousEducationInSchools : person → legislation → Prop
  faithfulMustSeekMoralEducationInSchools : person → legislation → Prop
  faithfulMustSeekRespectForParentalConscience : person → legislation → Prop

def CivilEducationProtection (x : CivilEducationProtectionCase) : Prop :=
  ∀ person, x.christianFaithful person → ∀ law, x.civilLawRegulatingYouthFormation law →
    x.faithfulMustSeekReligiousEducationInSchools person law ∧
    x.faithfulMustSeekMoralEducationInSchools person law ∧
    x.faithfulMustSeekRespectForParentalConscience person law

structure ChurchSchoolRightCase where
  discipline : Type
  kind : Type
  level : Type
  rightToEstablishSchool : discipline → kind → level → Prop
  rightToDirectSchool : discipline → kind → level → Prop

def ChurchEstablishesSchools (x : ChurchSchoolRightCase) : Prop :=
  ∀ discipline kind level,
    x.rightToEstablishSchool discipline kind level ∧ x.rightToDirectSchool discipline kind level

structure ReligiousInstituteEducationCase where
  religiousInstitute : Prop
  educationIsProperMission : Prop
  instituteBoundToRetainMissionFaithfully : Prop
  instituteBoundToStriveForCatholicEducationIncludingThroughOwnSchools : Prop
  school : Type
  schoolActuallyEstablishedByInstitute : school → Prop
  diocesanBishopConsentsToEstablishment : school → Prop

def ReligiousInstituteEducation (x : ReligiousInstituteEducationCase) : Prop :=
  (x.religiousInstitute ∧ x.educationIsProperMission) →
    x.instituteBoundToRetainMissionFaithfully ∧
    x.instituteBoundToStriveForCatholicEducationIncludingThroughOwnSchools ∧
    (∀ school, x.schoolActuallyEstablishedByInstitute school → x.diocesanBishopConsentsToEstablishment school)

structure DiocesanOtherSchoolsCase where
  diocesanBishop : Prop
  proposedSchool : Type
  professionalSchool : proposedSchool → Prop
  technicalSchool : proposedSchool → Prop
  otherSchoolRequiredBySpecialNeeds : proposedSchool → Prop
  establishmentExpedient : proposedSchool → Prop
  bishopBoundToProvideForEstablishment : proposedSchool → Prop

def DiocesanSchoolGapResponse (x : DiocesanOtherSchoolsCase) : Prop :=
  x.diocesanBishop → ∀ school,
    (x.professionalSchool school ∨ x.technicalSchool school ∨ x.otherSchoolRequiredBySpecialNeeds school) →
    x.establishmentExpedient school → x.bishopBoundToProvideForEstablishment school

structure ConferenceHigherEducationProvisionCase where
  conferenceOfBishops : Prop
  provisionPossible : Prop
  provisionExpedient : Prop
  chargedToEnsureUniversitiesOrAtLeastFaculties : Prop
  chargedToEnsureTheirSuitableDistributionInConferenceTerritory : Prop
  discipline : Type
  disciplineInProvidedUniversitiesOrFaculties : discipline → Prop
  disciplineToBeResearched : discipline → Prop
  disciplineToBeTaught : discipline → Prop
  academicAutonomyOfDisciplineToBePreserved : discipline → Prop
  researchAndTeachingToTakeAccountOfCatholicDoctrine : discipline → Prop

def ConferenceCatholicUniversityProvision (x : ConferenceHigherEducationProvisionCase) : Prop :=
  (x.conferenceOfBishops ∧ x.provisionPossible ∧ x.provisionExpedient) →
    x.chargedToEnsureUniversitiesOrAtLeastFaculties ∧
    x.chargedToEnsureTheirSuitableDistributionInConferenceTerritory ∧
    (∀ d, x.disciplineInProvidedUniversitiesOrFaculties d →
      x.disciplineToBeResearched d ∧ x.disciplineToBeTaught d ∧
      x.academicAutonomyOfDisciplineToBePreserved d ∧ x.researchAndTeachingToTakeAccountOfCatholicDoctrine d)

structure PastorCatholicEducationCase where
  pastorOfSouls : Prop
  faithful : Type
  faithfulWithinPastoralScope : faithful → Prop
  pastorBoundToArrangeEverythingForCatholicEducation : faithful → Prop

def PastoralCatholicEducationByCanon794p2 (x : PastorCatholicEducationCase) : Prop :=
  x.pastorOfSouls → ∀ faithful, x.faithfulWithinPastoralScope faithful →
    x.pastorBoundToArrangeEverythingForCatholicEducation faithful

theorem ecclesial_pastors_must_ensure_access_to_catholic_education
    (x : PastorCatholicEducationCase) (rule : PastoralCatholicEducationByCanon794p2 x)
    (pastor : x.pastorOfSouls) (faithful : x.faithful) (scope : x.faithfulWithinPastoralScope faithful) :
    x.pastorBoundToArrangeEverythingForCatholicEducation faithful := rule pastor faithful scope


theorem catholic_school_support_is_a_faithful_responsibility
    (x : CatholicSchoolSupportCase) (rule : CatholicSchoolSupportByFaithful x)
    (person : x.faithful) (faithful : x.christianFaithful person)
    (school : x.school) (catholic : x.catholicSchool school) :
    x.faithfulMustFosterSchool person school ∧ x.faithfulMustAssistEstablishmentAccordingToMeans person school ∧
      x.faithfulMustAssistMaintenanceAccordingToMeans person school := rule person faithful school catholic

theorem canon799_faithful_seek_school_religious_moral_education_respecting_parental_conscience
    (x : CivilEducationProtectionCase) (rule : CivilEducationProtection x)
    (person : x.person) (faithful : x.christianFaithful person)
    (law : x.legislation) (scope : x.civilLawRegulatingYouthFormation law) :
    x.faithfulMustSeekReligiousEducationInSchools person law ∧
    x.faithfulMustSeekMoralEducationInSchools person law ∧
    x.faithfulMustSeekRespectForParentalConscience person law := rule person faithful law scope

theorem canon800p1_church_may_establish_and_direct_schools_of_each_discipline_kind_level
    (x : ChurchSchoolRightCase) (rule : ChurchEstablishesSchools x)
    (discipline : x.discipline) (kind : x.kind) (level : x.level) :
    x.rightToEstablishSchool discipline kind level ∧ x.rightToDirectSchool discipline kind level :=
  rule discipline kind level

theorem religious_institute_education_mission_is_retained
    (x : ReligiousInstituteEducationCase) (rule : ReligiousInstituteEducation x)
    (scope : x.religiousInstitute ∧ x.educationIsProperMission) :
    x.instituteBoundToRetainMissionFaithfully ∧ x.instituteBoundToStriveForCatholicEducationIncludingThroughOwnSchools :=
  ⟨(rule scope).1, (rule scope).2.1⟩

theorem canon801_institute_school_establishment_requires_diocesan_bishop_consent
    (x : ReligiousInstituteEducationCase) (rule : ReligiousInstituteEducation x)
    (scope : x.religiousInstitute ∧ x.educationIsProperMission)
    (s : x.school) (established : x.schoolActuallyEstablishedByInstitute s) :
    x.diocesanBishopConsentsToEstablishment s := (rule scope).2.2 s established

theorem diocesan_gap_response_includes_vocational_education
    (x : DiocesanOtherSchoolsCase) (rule : DiocesanSchoolGapResponse x)
    (bishop : x.diocesanBishop) (school : x.proposedSchool)
    (kind : x.professionalSchool school ∨ x.technicalSchool school ∨ x.otherSchoolRequiredBySpecialNeeds school)
    (expedient : x.establishmentExpedient school) : x.bishopBoundToProvideForEstablishment school :=
  rule bishop school kind expedient

structure DiocesanChristianSchoolGapCase where
  diocesanBishop : Prop
  schoolsOfferingEducationImbuedWithChristianSpiritAvailable : Prop
  bishopBoundToEnsureEstablishmentOfSuchSchools : Prop

def ChristianSchoolGapByCanon802p1 (x : DiocesanChristianSchoolGapCase) : Prop :=
  x.diocesanBishop → ¬ x.schoolsOfferingEducationImbuedWithChristianSpiritAvailable →
    x.bishopBoundToEnsureEstablishmentOfSuchSchools

theorem diocesan_gap_response_includes_christian_school
    (x : DiocesanChristianSchoolGapCase) (rule : ChristianSchoolGapByCanon802p1 x)
    (bishop : x.diocesanBishop) (gap : ¬ x.schoolsOfferingEducationImbuedWithChristianSpiritAvailable) :
    x.bishopBoundToEnsureEstablishmentOfSuchSchools := rule bishop gap

theorem conference_promotes_catholic_universities
    (x : ConferenceHigherEducationProvisionCase) (rule : ConferenceCatholicUniversityProvision x)
    (scope : x.conferenceOfBishops ∧ x.provisionPossible ∧ x.provisionExpedient) :
    x.chargedToEnsureUniversitiesOrAtLeastFaculties ∧ x.chargedToEnsureTheirSuitableDistributionInConferenceTerritory :=
  ⟨(rule scope).1, (rule scope).2.1⟩

theorem canon809_academic_autonomy_and_catholic_doctrine_in_research_and_teaching
    (x : ConferenceHigherEducationProvisionCase) (rule : ConferenceCatholicUniversityProvision x)
    (scope : x.conferenceOfBishops ∧ x.provisionPossible ∧ x.provisionExpedient)
    (d : x.discipline) (within : x.disciplineInProvidedUniversitiesOrFaculties d) :
    x.disciplineToBeResearched d ∧ x.disciplineToBeTaught d ∧
      x.academicAutonomyOfDisciplineToBePreserved d ∧ x.researchAndTeachingToTakeAccountOfCatholicDoctrine d :=
  (rule scope).2.2 d within


theorem parent_school_choice_is_an_express_education_guarantee
    (x : ParentSchoolFreedomCase) (rule : ParentalEducationGuarantee x)
    (p : x.parent) (parent : x.isParent p) :
    x.parentHasTrueFreedomToChooseSchools p := (rule p parent).1

theorem canon797_faithful_seek_civil_recognition_support_and_distributive_justice
    (x : ParentSchoolFreedomCase) (rule : ParentalEducationGuarantee x)
    (p : x.parent) (parent : x.isParent p) (f : x.faithful) (faithful : x.isChristianFaithful f) :
    x.faithfulMustSeekCivilRecognitionOfParentalSchoolFreedom f p ∧
      x.faithfulMustSeekCivilSupportEvenBySubsidies f p ∧
      x.faithfulMustSeekSupportWithDistributiveJusticePreserved f p :=
  (rule p parent).2 f faithful

theorem school_governance_model_requires_visit_authority
    (e : EducationPolicy) (h : ChurchSchoolGovernance e) : e.diocesanVisitAndOversight :=
  h.2.2.2

structure ReligiousInstructionCase where
  school : Prop
  schoolIsNonCatholic : Prop
  catholicReligiousInstructionOrEducation : Prop
  deliveredInThisSchool : Prop
  deliveredThroughInstrumentOfSocialCommunication : Prop
  subjectToChurchAuthority : Prop
  conferenceCompetentAndChargedToIssueGeneralNorms : Prop
  diocesanBishopCompetentAndChargedToRegulate : Prop
  diocesanBishopCompetentAndChargedToOversee : Prop
  localOrdinary : Prop
  teacherDesignatedForCatholicReligionInstruction : Prop
  ordinaryChargedToEnsureTeacherExcelsInCorrectDoctrine : Prop
  ordinaryChargedToEnsureTeacherExcelsInChristianLifeWitness : Prop
  ordinaryChargedToEnsureTeacherExcelsInPedagogicalSkill : Prop
  teacherOfReligionInOrdinaryDiocese : Prop
  ordinaryHasAppointmentCompetenceForReligionTeacher : Prop
  ordinaryHasApprovalCompetenceForReligionTeacher : Prop
  reasonOfReligionRequiresTeacherRemoval : Prop
  reasonOfMoralsRequiresTeacherRemoval : Prop
  ordinaryHasRemovalCompetenceForReligionTeacher : Prop
  ordinaryHasCompetenceToRequireRemovalOfReligionTeacher : Prop

def ReligiousInstructionAuthorityByCanon804p1 (r : ReligiousInstructionCase) : Prop :=
  r.catholicReligiousInstructionOrEducation →
    ((r.school ∧ r.deliveredInThisSchool) ∨ r.deliveredThroughInstrumentOfSocialCommunication) →
    r.subjectToChurchAuthority ∧ r.conferenceCompetentAndChargedToIssueGeneralNorms ∧
      r.diocesanBishopCompetentAndChargedToRegulate ∧ r.diocesanBishopCompetentAndChargedToOversee

def ReligionTeacherExcellenceByCanon804p2 (r : ReligiousInstructionCase) : Prop :=
  (r.localOrdinary ∧ r.school ∧ r.teacherDesignatedForCatholicReligionInstruction) →
    r.ordinaryChargedToEnsureTeacherExcelsInCorrectDoctrine ∧
    r.ordinaryChargedToEnsureTeacherExcelsInChristianLifeWitness ∧
    r.ordinaryChargedToEnsureTeacherExcelsInPedagogicalSkill

def LocalOrdinaryTeacherCompetenceByCanon805 (r : ReligiousInstructionCase) : Prop :=
  (r.localOrdinary ∧ r.teacherOfReligionInOrdinaryDiocese) →
    r.ordinaryHasAppointmentCompetenceForReligionTeacher ∧ r.ordinaryHasApprovalCompetenceForReligionTeacher ∧
    ((r.reasonOfReligionRequiresTeacherRemoval ∨ r.reasonOfMoralsRequiresTeacherRemoval) →
      r.ordinaryHasRemovalCompetenceForReligionTeacher ∧ r.ordinaryHasCompetenceToRequireRemovalOfReligionTeacher)

def ReligiousInstructionGovernance (r : ReligiousInstructionCase) : Prop :=
  ReligiousInstructionAuthorityByCanon804p1 r ∧ ReligionTeacherExcellenceByCanon804p2 r ∧
    LocalOrdinaryTeacherCompetenceByCanon805 r

theorem canon804p1_religious_instruction_under_ecclesial_control_and_norms
    (r : ReligiousInstructionCase) (rule : ReligiousInstructionAuthorityByCanon804p1 r)
    (catholic : r.catholicReligiousInstructionOrEducation)
    (scope : (r.school ∧ r.deliveredInThisSchool) ∨ r.deliveredThroughInstrumentOfSocialCommunication) :
    r.subjectToChurchAuthority ∧ r.conferenceCompetentAndChargedToIssueGeneralNorms ∧
      r.diocesanBishopCompetentAndChargedToRegulate ∧ r.diocesanBishopCompetentAndChargedToOversee :=
  rule catholic scope

theorem canon804p2_teacher_excellence_requires_doctrine_witness_and_pedagogy
    (r : ReligiousInstructionCase) (rule : ReligionTeacherExcellenceByCanon804p2 r)
    (ordinary : r.localOrdinary) (school : r.school) (designated : r.teacherDesignatedForCatholicReligionInstruction) :
    r.ordinaryChargedToEnsureTeacherExcelsInCorrectDoctrine ∧
    r.ordinaryChargedToEnsureTeacherExcelsInChristianLifeWitness ∧
    r.ordinaryChargedToEnsureTeacherExcelsInPedagogicalSkill := rule ⟨ordinary, school, designated⟩

theorem canon805_local_ordinary_has_appointment_and_removal_competence
    (r : ReligiousInstructionCase) (rule : LocalOrdinaryTeacherCompetenceByCanon805 r)
    (ordinary : r.localOrdinary) (teacher : r.teacherOfReligionInOrdinaryDiocese) :
    r.ordinaryHasAppointmentCompetenceForReligionTeacher ∧ r.ordinaryHasApprovalCompetenceForReligionTeacher ∧
    ((r.reasonOfReligionRequiresTeacherRemoval ∨ r.reasonOfMoralsRequiresTeacherRemoval) →
      r.ordinaryHasRemovalCompetenceForReligionTeacher ∧ r.ordinaryHasCompetenceToRequireRemovalOfReligionTeacher) :=
  rule ⟨ordinary, teacher⟩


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
    (x : CatholicSchoolNamingCase) (rule : CatholicSchoolTitleByCanon803p3 x)
    (named : x.actuallyBearsNameCatholicSchool) : x.competentEcclesiasticalAuthorityConsentsToName :=
  rule named

theorem canon803p1_catholic_school_status_has_three_alternative_routes
    (x : CatholicSchoolClassificationCase) :
    CatholicSchoolStatus x ↔
      x.directedByCompetentEcclesiasticalAuthority ∨ x.directedByPublicEcclesiasticalJuridicPerson ∨
      x.recognizedAsCatholicByEcclesiasticalAuthorityInWrittenDocument := Iff.rfl

theorem catholic_school_without_title_consent_is_not_modeled_as_named_catholic
    (x : CatholicSchoolNamingCase) (rule : CatholicSchoolTitleByCanon803p3 x)
    (noConsent : ¬ x.competentEcclesiasticalAuthorityConsentsToName) :
    ¬ x.actuallyBearsNameCatholicSchool := fun named => noConsent (rule named)

theorem canon806p1_bishop_has_oversight_visitation_and_general_prescript_competence
    (x : DiocesanCatholicSchoolSupervisionCase) (rule : DiocesanSchoolSupervisionByCanon806p1 x)
    (scope : x.diocesanBishop ∧ CatholicSchoolStatus x.classification ∧ x.schoolInBishopTerritory) :
    x.bishopHasRightToOverseeThisSchool ∧ x.bishopHasRightToVisitThisSchool ∧
      x.bishopHasCompetenceToIssueGeneralSchoolPrescripts :=
  ⟨(rule scope).1, (rule scope).2.1, (rule scope).2.2.1⟩

theorem canon806p1_prescripts_apply_to_religious_directed_schools_preserving_internal_autonomy
    (x : DiocesanCatholicSchoolSupervisionCase) (rule : DiocesanSchoolSupervisionByCanon806p1 x)
    (scope : x.diocesanBishop ∧ CatholicSchoolStatus x.classification ∧ x.schoolInBishopTerritory)
    (directed : x.directedByReligiousInstituteMembers)
    (n : x.prescript) (issued : x.issuedGeneralSchoolPrescriptByThisBishop n) :
    x.prescriptAppliesToThisSchool n ∧ x.religiousDirectorsInternalSchoolAutonomyPreserved n :=
  ⟨((rule scope).2.2.2 n issued).1, ((rule scope).2.2.2 n issued).2 directed⟩

structure CatholicSchoolAcademicQualityCase where
  classification : CatholicSchoolClassificationCase
  directorOfSchool : Prop
  localOrdinaryChargedToWatchOverAcademicInstruction : Prop
  comparisonSchool : Type
  otherSchoolOfThisRegion : comparisonSchool → Prop
  directorChargedToEnsureInstructionAtLeastAsAcademicallyExcellent : comparisonSchool → Prop

def CatholicSchoolAcademicQualityByCanon806p2 (x : CatholicSchoolAcademicQualityCase) : Prop :=
  (CatholicSchoolStatus x.classification ∧ x.directorOfSchool) →
    x.localOrdinaryChargedToWatchOverAcademicInstruction ∧
    (∀ school, x.otherSchoolOfThisRegion school →
      x.directorChargedToEnsureInstructionAtLeastAsAcademicallyExcellent school)

theorem canon806p2_director_ensures_regional_academic_standard_under_ordinary_watchfulness
    (x : CatholicSchoolAcademicQualityCase) (rule : CatholicSchoolAcademicQualityByCanon806p2 x)
    (scope : CatholicSchoolStatus x.classification ∧ x.directorOfSchool)
    (school : x.comparisonSchool) (regional : x.otherSchoolOfThisRegion school) :
    x.localOrdinaryChargedToWatchOverAcademicInstruction ∧
      x.directorChargedToEnsureInstructionAtLeastAsAcademicallyExcellent school :=
  ⟨(rule scope).1, (rule scope).2 school regional⟩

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

structure CatholicUniversityNamingCase where
  inFactCatholicUniversity : Prop
  actuallyBearsTitleCatholicUniversity : Prop
  actuallyBearsNameCatholicUniversity : Prop
  competentEcclesiasticalAuthorityConsentsToTitleOrName : Prop

def CatholicUniversityTitle (u : CatholicUniversityNamingCase) : Prop :=
  (u.actuallyBearsTitleCatholicUniversity ∨ u.actuallyBearsNameCatholicUniversity) →
    u.competentEcclesiasticalAuthorityConsentsToTitleOrName

def EcclesiasticalUniversityValidlyErected (u : UniversityCase) : Prop :=
  u.provider = .ecclesiasticalUniversity ∧ u.ecclesiasticalErectionByApostolicSee ∧
  u.statutesApprovedByApostolicSee ∧ u.studyProgramApprovedByApostolicSee

def EcclesiasticalUniversityFormationPlan (u : UniversityCase) : Prop :=
  u.provider = .ecclesiasticalUniversity ∧ u.statutesApprovedByApostolicSee ∧
  u.studyProgramApprovedByApostolicSee

def EcclesiasticalDegreeAuthority (u : UniversityCase) : Prop :=
  u.ecclesiasticalDegrees ∧ u.degreeAuthorityByApostolicSee

structure TheologyTeacherMandateCase where
  instituteOfHigherStudies : Prop
  teachesTheologicalDisciplines : Prop
  hasMandateFromCompetentEcclesiasticalAuthority : Prop

def TheologyTeacherMandate (u : TheologyTeacherMandateCase) : Prop :=
  (u.instituteOfHigherStudies ∧ u.teachesTheologicalDisciplines) →
    u.hasMandateFromCompetentEcclesiasticalAuthority

structure CatholicUniversityTeacherQualifications where
  scientificSuitability : Prop
  pedagogicalSuitability : Prop
  integrityOfDoctrine : Prop
  probityOfLife : Prop

def CatholicUniversityTeacherQualified (q : CatholicUniversityTeacherQualifications) : Prop :=
  q.scientificSuitability ∧ q.pedagogicalSuitability ∧ q.integrityOfDoctrine ∧ q.probityOfLife

structure CatholicUniversityGovernanceCase where
  catholicUniversity : Prop
  authorityCompetentAccordingToStatutes : Prop
  authorityChargedToProvideQualifiedAppointments : Prop
  teacher : Type
  appointedByThisAuthorityAtIssue : teacher → Prop
  qualificationsAtAppointment : teacher → CatholicUniversityTeacherQualifications
  currentlyInTeachingOffice : teacher → Prop
  currentQualifications : teacher → CatholicUniversityTeacherQualifications
  authorityChargedToEnsureRemovalWithStatutoryProcedure : teacher → Prop
  actualRemovalForQualificationDeficiency : teacher → Prop
  statutoryRemovalProcedureObserved : teacher → Prop

def CatholicUniversityGovernance (u : CatholicUniversityGovernanceCase) : Prop :=
  (u.catholicUniversity ∧ u.authorityCompetentAccordingToStatutes) →
    u.authorityChargedToProvideQualifiedAppointments ∧
    (∀ t, u.appointedByThisAuthorityAtIssue t → CatholicUniversityTeacherQualified (u.qualificationsAtAppointment t)) ∧
    (∀ t, u.currentlyInTeachingOffice t → ¬ CatholicUniversityTeacherQualified (u.currentQualifications t) →
      u.authorityChargedToEnsureRemovalWithStatutoryProcedure t) ∧
    (∀ t, u.actualRemovalForQualificationDeficiency t → u.statutoryRemovalProcedureObserved t)

structure CatholicUniversityTheologyProvisionCase where
  catholicUniversity : Prop
  competentEcclesiasticalAuthority : Prop
  authorityChargedToEnsureTheologyFaculty : Prop
  authorityChargedToEnsureTheologyInstitute : Prop
  authorityChargedToEnsureAtLeastTheologyChair : Prop
  theologyUnit : Type
  theologyUnitEstablishedAtUniversity : theologyUnit → Prop
  classesForLayStudentsAlsoToBeProvided : theologyUnit → Prop

def HigherTheologicalFormation (u : CatholicUniversityTheologyProvisionCase) : Prop :=
  (u.catholicUniversity ∧ u.competentEcclesiasticalAuthority) →
    (u.authorityChargedToEnsureTheologyFaculty ∨ u.authorityChargedToEnsureTheologyInstitute ∨
      u.authorityChargedToEnsureAtLeastTheologyChair) ∧
    (∀ unit, u.theologyUnitEstablishedAtUniversity unit → u.classesForLayStudentsAlsoToBeProvided unit)


def InteruniversityCooperation (u : UniversityCase) : Prop :=
  u.ecclesiasticalAuthorityCooperation

structure StudentPastoralCareCase where
  diocesanBishop : Prop
  bishopChargedWithEarnestPastoralCareOfStudents : Prop
  bishopToProvideCareByUniversityParish : Prop
  bishopToProvideCareByStablePriestDesignation : Prop
  university : Type
  universityWithinDiocesanPastoralScope : university → Prop
  nonCatholicUniversity : university → Prop
  bishopChargedToEnsureCatholicUniversityCenter : university → Prop
  centerPurposeToAssistYouth : university → Prop
  centerPurposeToAssistYouthEspeciallySpiritually : university → Prop

def StudentPastoralCare (x : StudentPastoralCareCase) : Prop :=
  x.diocesanBishop →
    x.bishopChargedWithEarnestPastoralCareOfStudents ∧
    (x.bishopToProvideCareByUniversityParish ∨ x.bishopToProvideCareByStablePriestDesignation) ∧
    (∀ u, x.universityWithinDiocesanPastoralScope u →
      x.bishopChargedToEnsureCatholicUniversityCenter u ∧
      x.centerPurposeToAssistYouth u ∧ x.centerPurposeToAssistYouthEspeciallySpiritually u)

def HigherInstituteProvisionWhenFeasible (u : UniversityCase) : Prop :=
  u.conferenceProvidesHigherInstitutesWhenFeasible ∧ u.bishopProvidesHigherInstitutesWhenFeasible

structure OtherHigherInstituteUniversityPrescriptCase where
  institute : Type
  otherInstituteOfHigherStudies : institute → Prop
  prescript : Type
  establishedPrescriptConcerningUniversities : prescript → Prop
  prescriptAppliesByEqualReasonToInstitute : prescript → institute → Prop

def OtherHigherInstituteUniversityPrescriptsByCanon814 (x : OtherHigherInstituteUniversityPrescriptCase) : Prop :=
  ∀ institute, x.otherInstituteOfHigherStudies institute →
    ∀ prescript, x.establishedPrescriptConcerningUniversities prescript →
      x.prescriptAppliesByEqualReasonToInstitute prescript institute

structure CatholicUniversityDoctrinalOversightCase where
  catholicUniversity : Prop
  authority : Type
  concernedConferenceOfBishops : authority → Prop
  concernedDiocesanBishop : authority → Prop
  authorityHasRightToWatchForFaithfulCatholicDoctrineObservance : authority → Prop
  authorityHasDutyToWatchForFaithfulCatholicDoctrineObservance : authority → Prop

def BishopSupervisesCatholicUniversity (u : CatholicUniversityDoctrinalOversightCase) : Prop :=
  u.catholicUniversity →
    ∀ authority, (u.concernedConferenceOfBishops authority ∨ u.concernedDiocesanBishop authority) →
      u.authorityHasRightToWatchForFaithfulCatholicDoctrineObservance authority ∧
      u.authorityHasDutyToWatchForFaithfulCatholicDoctrineObservance authority

structure CatholicUniversityTheologyLecturesCase where
  university : Type
  catholicUniversity : university → Prop
  lecturesToBeProvided : university → Prop
  theologicalQuestion : Type
  questionConnectedWithDisciplineOfUniversityFaculty : university → theologicalQuestion → Prop
  lecturesToTreatQuestionWithPriority : university → theologicalQuestion → Prop

def TheologyLecturesInCatholicUniversity (x : CatholicUniversityTheologyLecturesCase) : Prop :=
  ∀ u, x.catholicUniversity u →
    x.lecturesToBeProvided u ∧
    (∀ q, x.questionConnectedWithDisciplineOfUniversityFaculty u q → x.lecturesToTreatQuestionWithPriority u q)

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

theorem canon814_each_university_prescript_applies_by_equal_reason_to_other_higher_institutes
    (x : OtherHigherInstituteUniversityPrescriptCase) (rule : OtherHigherInstituteUniversityPrescriptsByCanon814 x)
    (i : x.institute) (higher : x.otherInstituteOfHigherStudies i)
    (n : x.prescript) (university : x.establishedPrescriptConcerningUniversities n) :
    x.prescriptAppliesByEqualReasonToInstitute n i := rule i higher n university

theorem canon810p2_concerned_conference_and_bishop_have_oversight_right_and_duty
    (u : CatholicUniversityDoctrinalOversightCase) (rule : BishopSupervisesCatholicUniversity u)
    (scope : u.catholicUniversity) (a : u.authority)
    (concerned : u.concernedConferenceOfBishops a ∨ u.concernedDiocesanBishop a) :
    u.authorityHasRightToWatchForFaithfulCatholicDoctrineObservance a ∧
    u.authorityHasDutyToWatchForFaithfulCatholicDoctrineObservance a := rule scope a concerned

theorem theology_lectures_are_provided_in_catholic_universities
    (x : CatholicUniversityTheologyLecturesCase) (rule : TheologyLecturesInCatholicUniversity x)
    (u : x.university) (catholic : x.catholicUniversity u) :
    x.lecturesToBeProvided u ∧
    (∀ q, x.questionConnectedWithDisciplineOfUniversityFaculty u q → x.lecturesToTreatQuestionWithPriority u q) :=
  rule u catholic

theorem ecclesiastical_university_observes_catholic_university_rules
    (u : UniversityCase) (h : EcclesiasticalUniversityObservesCatholicNorms u) :
    u.ecclesiasticalUniversityAppliesCanons810812813 := h

theorem higher_study_candidates_must_have_aptitude
    (u : UniversityCase) (h : SuitableStudentsForHigherStudy u) :
    u.studentsHaveRequiredAptitude := h

theorem catholic_university_governance_requires_qualified_teachers_and_authority
    (u : CatholicUniversityGovernanceCase) (rule : CatholicUniversityGovernance u)
    (scope : u.catholicUniversity ∧ u.authorityCompetentAccordingToStatutes)
    (t : u.teacher) (appointed : u.appointedByThisAuthorityAtIssue t) :
    CatholicUniversityTeacherQualified (u.qualificationsAtAppointment t) := (rule scope).2.1 t appointed

theorem canon810p1_current_deficiency_requires_removal_observing_statutes
    (u : CatholicUniversityGovernanceCase) (rule : CatholicUniversityGovernance u)
    (scope : u.catholicUniversity ∧ u.authorityCompetentAccordingToStatutes)
    (t : u.teacher) (incumbent : u.currentlyInTeachingOffice t)
    (deficient : ¬ CatholicUniversityTeacherQualified (u.currentQualifications t)) :
    u.authorityChargedToEnsureRemovalWithStatutoryProcedure t := (rule scope).2.2.1 t incumbent deficient

theorem canon810p1_actual_deficiency_removal_observes_statutory_procedure
    (u : CatholicUniversityGovernanceCase) (rule : CatholicUniversityGovernance u)
    (scope : u.catholicUniversity ∧ u.authorityCompetentAccordingToStatutes)
    (t : u.teacher) (removed : u.actualRemovalForQualificationDeficiency t) :
    u.statutoryRemovalProcedureObserved t := (rule scope).2.2.2 t removed

theorem canon811p1_theology_unit_provision_includes_classes_for_lay_students
    (u : CatholicUniversityTheologyProvisionCase) (rule : HigherTheologicalFormation u)
    (scope : u.catholicUniversity ∧ u.competentEcclesiasticalAuthority)
    (unit : u.theologyUnit) (established : u.theologyUnitEstablishedAtUniversity unit) :
    u.classesForLayStudentsAlsoToBeProvided unit := (rule scope).2 unit established

theorem ecclesial_student_pastoral_care_is_explicitly_modeled
    (x : StudentPastoralCareCase) (rule : StudentPastoralCare x) (bishop : x.diocesanBishop) :
    x.bishopChargedWithEarnestPastoralCareOfStudents ∧
      (x.bishopToProvideCareByUniversityParish ∨ x.bishopToProvideCareByStablePriestDesignation) :=
  ⟨(rule bishop).1, (rule bishop).2.1⟩

theorem canon813_catholic_centers_in_all_universities_assist_youth_especially_spiritually
    (x : StudentPastoralCareCase) (rule : StudentPastoralCare x) (bishop : x.diocesanBishop)
    (u : x.university) (scope : x.universityWithinDiocesanPastoralScope u) :
    x.bishopChargedToEnsureCatholicUniversityCenter u ∧
      x.centerPurposeToAssistYouth u ∧ x.centerPurposeToAssistYouthEspeciallySpiritually u :=
  (rule bishop).2.2 u scope

theorem catholic_university_name_needs_consent
    (u : CatholicUniversityNamingCase) (rule : CatholicUniversityTitle u)
    (named : u.actuallyBearsTitleCatholicUniversity ∨ u.actuallyBearsNameCatholicUniversity) :
    u.competentEcclesiasticalAuthorityConsentsToTitleOrName := rule named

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
    (u : TheologyTeacherMandateCase) (scope : u.instituteOfHigherStudies ∧ u.teachesTheologicalDisciplines)
    (noMandate : ¬ u.hasMandateFromCompetentEcclesiasticalAuthority) : ¬ TheologyTeacherMandate u :=
  fun rule => noMandate (rule scope)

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
