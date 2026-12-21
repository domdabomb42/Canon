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
  moderatorOrProfessorOfEcclesiasticalUniversityOrFaculty : Prop
  faculty : Type
  distinctFacultiesOfSameUniversity : faculty → faculty → Prop
  subjectMatterPermitsMutualAssistance : faculty → faculty → Prop
  responsiblePersonsChargedToEnsureMutualFacultyAssistance : faculty → faculty → Prop
  otherInstitution : Type
  otherUniversityOrFaculty : otherInstitution → Prop
  otherInstitutionNonEcclesiastical : otherInstitution → Prop
  chargedToEnsureMutualCooperationWithOtherInstitution : otherInstitution → Prop
  cooperationAimsAtGreaterAdvancementOfSciences : otherInstitution → Prop
  cooperationIncludesPromotionOfCommonEndeavors : otherInstitution → Prop
  cooperationIncludesPromotionOfMeetings : otherInstitution → Prop
  cooperationIncludesPromotionOfCoordinatedScientificResearch : otherInstitution → Prop
  cooperationIncludesPromotionOfOtherSuitableMeans : otherInstitution → Prop

def AcademicCooperationNorm (a : AcademicCooperation) : Prop :=
  a.moderatorOrProfessorOfEcclesiasticalUniversityOrFaculty →
    (∀ first second, a.distinctFacultiesOfSameUniversity first second →
      a.subjectMatterPermitsMutualAssistance first second →
      a.responsiblePersonsChargedToEnsureMutualFacultyAssistance first second) ∧
    (∀ i, a.otherUniversityOrFaculty i →
      a.chargedToEnsureMutualCooperationWithOtherInstitution i ∧
      a.cooperationAimsAtGreaterAdvancementOfSciences i ∧
      a.cooperationIncludesPromotionOfCommonEndeavors i ∧ a.cooperationIncludesPromotionOfMeetings i ∧
      a.cooperationIncludesPromotionOfCoordinatedScientificResearch i ∧
      a.cooperationIncludesPromotionOfOtherSuitableMeans i)

theorem canon820_mutual_assistance_of_faculties_as_subject_permits
    (a : AcademicCooperation) (rule : AcademicCooperationNorm a)
    (actor : a.moderatorOrProfessorOfEcclesiasticalUniversityOrFaculty) (first second : a.faculty)
    (sameUniversity : a.distinctFacultiesOfSameUniversity first second)
    (permits : a.subjectMatterPermitsMutualAssistance first second) :
    a.responsiblePersonsChargedToEnsureMutualFacultyAssistance first second :=
  (rule actor).1 first second sameUniversity permits

theorem canon820_mutual_interinstitution_cooperation_advances_sciences_through_named_means
    (a : AcademicCooperation) (rule : AcademicCooperationNorm a)
    (actor : a.moderatorOrProfessorOfEcclesiasticalUniversityOrFaculty)
    (i : a.otherInstitution) (other : a.otherUniversityOrFaculty i) :
    a.chargedToEnsureMutualCooperationWithOtherInstitution i ∧
    a.cooperationAimsAtGreaterAdvancementOfSciences i ∧
    a.cooperationIncludesPromotionOfCommonEndeavors i ∧ a.cooperationIncludesPromotionOfMeetings i ∧
    a.cooperationIncludesPromotionOfCoordinatedScientificResearch i ∧
    a.cooperationIncludesPromotionOfOtherSuitableMeans i := (rule actor).2 i other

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

structure PastoralCommunicationsCase where
  churchPastor : Prop
  fulfillingPastoralFunction : Prop
  churchHasOwnRightToUseSocialCommunication : Prop
  pastorBoundToEndeavorUseSocialCommunicationInMinistry : Prop

def PastoralUseOfCommunications (c : PastoralCommunicationsCase) : Prop :=
  c.churchHasOwnRightToUseSocialCommunication ∧
    ((c.churchPastor ∧ c.fulfillingPastoralFunction) →
      c.pastorBoundToEndeavorUseSocialCommunicationInMinistry)

structure EcclesialMediaOversightCase where
  churchPastoralAuthorityWithinCompetence : Prop
  pastorHasRightToWatchAgainstHarmToFaithOrMoralsFromWritingsAndMedia : Prop
  pastorHasDutyToWatchAgainstHarmToFaithOrMoralsFromWritingsAndMedia : Prop
  writing : Type
  writingToBePublishedByFaithful : writing → Prop
  writingTouchesFaithOrMorals : writing → Prop
  pastorHasRightToDemandSubmissionForJudgment : writing → Prop
  pastorHasDutyToDemandSubmissionForJudgment : writing → Prop
  writingHarmsCorrectFaithOrGoodMorals : writing → Prop
  pastorHasRightToCondemnWriting : writing → Prop
  pastorHasDutyToCondemnWriting : writing → Prop

def EcclesialMediaOversight (c : EcclesialMediaOversightCase) : Prop :=
  c.churchPastoralAuthorityWithinCompetence →
    c.pastorHasRightToWatchAgainstHarmToFaithOrMoralsFromWritingsAndMedia ∧
    c.pastorHasDutyToWatchAgainstHarmToFaithOrMoralsFromWritingsAndMedia ∧
    (∀ w, c.writingToBePublishedByFaithful w → c.writingTouchesFaithOrMorals w →
      c.pastorHasRightToDemandSubmissionForJudgment w ∧ c.pastorHasDutyToDemandSubmissionForJudgment w) ∧
    (∀ w, c.writingHarmsCorrectFaithOrGoodMorals w →
      c.pastorHasRightToCondemnWriting w ∧ c.pastorHasDutyToCondemnWriting w)

theorem canon823p1_pastors_have_right_and_duty_of_ongoing_watchfulness
    (c : EcclesialMediaOversightCase) (rule : EcclesialMediaOversight c)
    (actor : c.churchPastoralAuthorityWithinCompetence) :
    c.pastorHasRightToWatchAgainstHarmToFaithOrMoralsFromWritingsAndMedia ∧
      c.pastorHasDutyToWatchAgainstHarmToFaithOrMoralsFromWritingsAndMedia :=
  ⟨(rule actor).1, (rule actor).2.1⟩

theorem canon823p1_faithful_writings_for_publication_touching_faith_or_morals_submission
    (c : EcclesialMediaOversightCase) (rule : EcclesialMediaOversight c)
    (actor : c.churchPastoralAuthorityWithinCompetence) (w : c.writing)
    (publication : c.writingToBePublishedByFaithful w) (touches : c.writingTouchesFaithOrMorals w) :
    c.pastorHasRightToDemandSubmissionForJudgment w ∧ c.pastorHasDutyToDemandSubmissionForJudgment w :=
  (rule actor).2.2.1 w publication touches

theorem canon823p1_harmful_writings_condemnation_right_and_duty
    (c : EcclesialMediaOversightCase) (rule : EcclesialMediaOversight c)
    (actor : c.churchPastoralAuthorityWithinCompetence) (w : c.writing)
    (harmful : c.writingHarmsCorrectFaithOrGoodMorals w) :
    c.pastorHasRightToCondemnWriting w ∧ c.pastorHasDutyToCondemnWriting w := (rule actor).2.2.2 w harmful

structure EcclesialMediaOversightJurisdictionCase where
  oversightWithinThisRecipientScope : EcclesialMediaOversightCase
  individualBishop : Prop
  bishopsAssembledInParticularCouncil : Prop
  bishopsAssembledInEpiscopalConference : Prop
  faithfulEntrustedToAuthorityCare : Prop
  supremeChurchAuthority : Prop
  recipientAmongEntirePeopleOfGod : Prop

def Canon823p2AssignedScope (c : EcclesialMediaOversightJurisdictionCase) : Prop :=
  ((c.individualBishop ∨ c.bishopsAssembledInParticularCouncil ∨ c.bishopsAssembledInEpiscopalConference) ∧
    c.faithfulEntrustedToAuthorityCare) ∨ (c.supremeChurchAuthority ∧ c.recipientAmongEntirePeopleOfGod)

def EcclesialMediaOversightJurisdictionByCanon823p2 (c : EcclesialMediaOversightJurisdictionCase) : Prop :=
  Canon823p2AssignedScope c →
    c.oversightWithinThisRecipientScope.churchPastoralAuthorityWithinCompetence ∧
    EcclesialMediaOversight c.oversightWithinThisRecipientScope

theorem canon823p2_each_entrusted_or_universal_authority_has_canon823p1_rights_and_duties
    (c : EcclesialMediaOversightJurisdictionCase) (rule : EcclesialMediaOversightJurisdictionByCanon823p2 c)
    (scope : Canon823p2AssignedScope c) :
    c.oversightWithinThisRecipientScope.churchPastoralAuthorityWithinCompetence ∧
      EcclesialMediaOversight c.oversightWithinThisRecipientScope := rule scope

structure PublicationOrdinarySelectionCase where
  localOrdinaryPermissionRequiredUnderThisTitle : Prop
  localOrdinaryApprovalRequiredUnderThisTitle : Prop
  otherwiseEstablishedByLaw : Prop
  candidateIsProperLocalOrdinaryOfAuthor : Prop
  candidateIsLocalOrdinaryOfPlaceOfPublication : Prop
  actuallySeeksRequiredPermissionOrApprovalFromCandidate : Prop

def DefaultOrdinaryEligibleByCanon824p1 (c : PublicationOrdinarySelectionCase) : Prop :=
  c.candidateIsProperLocalOrdinaryOfAuthor ∨ c.candidateIsLocalOrdinaryOfPlaceOfPublication

def OrdinaryPublicationLicense (c : PublicationOrdinarySelectionCase) : Prop :=
  (c.localOrdinaryPermissionRequiredUnderThisTitle ∨ c.localOrdinaryApprovalRequiredUnderThisTitle) →
    ¬ c.otherwiseEstablishedByLaw →
    c.actuallySeeksRequiredPermissionOrApprovalFromCandidate → DefaultOrdinaryEligibleByCanon824p1 c

theorem ordinary_controls_required_book_license
    (c : PublicationOrdinarySelectionCase) (rule : OrdinaryPublicationLicense c)
    (required : c.localOrdinaryPermissionRequiredUnderThisTitle ∨ c.localOrdinaryApprovalRequiredUnderThisTitle)
    (defaultApplies : ¬ c.otherwiseEstablishedByLaw)
    (sought : c.actuallySeeksRequiredPermissionOrApprovalFromCandidate) :
    DefaultOrdinaryEligibleByCanon824p1 c := rule required defaultApplies sought

structure HostilePeriodicalWritingCase where
  newspaperMagazineOrPeriodical : Prop
  accustomedToOpenAttackOnCatholicReligionOrGoodMorals : Prop
  actuallyWritesForPublication : Prop
  christianFaithfulWriter : Prop
  clericWriter : Prop
  memberOfReligiousInstituteWriter : Prop
  justCauseForWriting : Prop
  reasonableCauseForWriting : Prop
  priorPermissionOfLocalOrdinary : Prop

def ClericPeriodicalPermission (c : HostilePeriodicalWritingCase) : Prop :=
  c.newspaperMagazineOrPeriodical ∧ c.accustomedToOpenAttackOnCatholicReligionOrGoodMorals ∧
    c.actuallyWritesForPublication ∧ (c.clericWriter ∨ c.memberOfReligiousInstituteWriter) →
      c.justCauseForWriting ∧ c.reasonableCauseForWriting ∧ c.priorPermissionOfLocalOrdinary

structure PastoralMediaTeachingCase where
  pastor : PastoralCommunicationsCase
  faithful : Type
  christianFaithful : faithful → Prop
  pastorBoundToTeachCooperationDuty : faithful → Prop
  faithfulBoundToCooperateForHumanSpiritInUseOfSocialCommunication : faithful → Prop
  faithfulBoundToCooperateForChristianSpiritInUseOfSocialCommunication : faithful → Prop

def PastoralMediaTeachingByCanon822p2 (c : PastoralMediaTeachingCase) : Prop :=
  c.pastor.churchPastor → ∀ person, c.christianFaithful person →
    c.pastorBoundToTeachCooperationDuty person ∧
    c.faithfulBoundToCooperateForHumanSpiritInUseOfSocialCommunication person ∧
    c.faithfulBoundToCooperateForChristianSpiritInUseOfSocialCommunication person

theorem canon822p2_pastors_teach_faithful_cooperation_for_human_and_christian_spirit
    (c : PastoralMediaTeachingCase) (rule : PastoralMediaTeachingByCanon822p2 c)
    (pastor : c.pastor.churchPastor) (p : c.faithful) (faithful : c.christianFaithful p) :
    c.pastorBoundToTeachCooperationDuty p ∧ c.faithfulBoundToCooperateForHumanSpiritInUseOfSocialCommunication p ∧
      c.faithfulBoundToCooperateForChristianSpiritInUseOfSocialCommunication p := rule pastor p faithful

structure FaithfulPastoralMediaSupportCase where
  person : Type
  christianFaithful : person → Prop
  hasAnyRoleInRegulationOfSocialCommunication : person → Prop
  hasAnyRoleInUseOfSocialCommunication : person → Prop
  faithfulChargedToAssistPastoralAction : person → Prop
  assistanceAimsAtChurchEffectiveFunctionThroughMedia : person → Prop
  faithfulEspeciallyChargedIfInvolved : person → Prop

def FaithfulPastoralMediaSupportByCanon822p3 (c : FaithfulPastoralMediaSupportCase) : Prop :=
  ∀ p, c.christianFaithful p →
    c.faithfulChargedToAssistPastoralAction p ∧ c.assistanceAimsAtChurchEffectiveFunctionThroughMedia p ∧
    ((c.hasAnyRoleInRegulationOfSocialCommunication p ∨ c.hasAnyRoleInUseOfSocialCommunication p) →
      c.faithfulEspeciallyChargedIfInvolved p)

structure PublicWritingScopeCase where
  writingDestinedForPublicDistribution : Prop
  prescript : Type
  establishedBookPrescriptOfThisTitle : prescript → Prop
  otherwiseEvidentForThisWritingAndPrescript : prescript → Prop
  bookPrescriptAppliesToWriting : prescript → Prop

def PublicWritingScope (c : PublicWritingScopeCase) : Prop :=
  c.writingDestinedForPublicDistribution →
    ∀ n, c.establishedBookPrescriptOfThisTitle n → ¬ c.otherwiseEvidentForThisWritingAndPrescript n →
      c.bookPrescriptAppliesToWriting n

theorem public_writings_are_within_publication_rules
    (c : PublicWritingScopeCase) (rule : PublicWritingScope c)
    (publicIntent : c.writingDestinedForPublicDistribution)
    (n : c.prescript) (bookRule : c.establishedBookPrescriptOfThisTitle n)
    (noContrary : ¬ c.otherwiseEvidentForThisWritingAndPrescript n) : c.bookPrescriptAppliesToWriting n :=
  rule publicIntent n bookRule noContrary

def ScriptureTranslationPreparation (c : CommunicationsCase) : Prop :=
  c.work = .scriptureTranslation ∧ c.translationPreparedEcumenically →
    c.translationHasSoundExplanations

structure PrayerBookPublicationCase where
  prayerBook : Prop
  intendedForPublicUseOfFaithful : Prop
  intendedForPrivateUseOfFaithful : Prop
  publishesPrayerBook : Prop
  priorPermissionOfLocalOrdinary : Prop

def PrayerBookPublicationGate (c : PrayerBookPublicationCase) : Prop :=
  c.prayerBook ∧ (c.intendedForPublicUseOfFaithful ∨ c.intendedForPrivateUseOfFaithful) ∧
    c.publishesPrayerBook → c.priorPermissionOfLocalOrdinary

/-- The applicability of concrete c.838 prescripts depends on the relevant
source version and legal circumstances. Preserve all applicable prescripts. -/
structure LiturgicalBookComplianceCase where
  liturgicalBookMatter : Prop
  canon838Prescription : Type
  canon838PrescriptionApplies : canon838Prescription → Prop
  canon838PrescriptionObserved : canon838Prescription → Prop

def Canon826p1Compliance (x : LiturgicalBookComplianceCase) : Prop :=
  x.liturgicalBookMatter →
    ∀ n, x.canon838PrescriptionApplies n → x.canon838PrescriptionObserved n

theorem liturgical_book_matter_observes_applicable_canon838_prescription
    (x : LiturgicalBookComplianceCase) (rule : Canon826p1Compliance x)
    (matter : x.liturgicalBookMatter) (n : x.canon838Prescription)
    (applies : x.canon838PrescriptionApplies n) :
    x.canon838PrescriptionObserved n := rule matter n applies

theorem canon822p1_pastor_endeavors_to_use_communication_under_church_right
    (c : PastoralCommunicationsCase) (rule : PastoralUseOfCommunications c)
    (pastor : c.churchPastor) (ministry : c.fulfillingPastoralFunction) :
    c.churchHasOwnRightToUseSocialCommunication ∧
      c.pastorBoundToEndeavorUseSocialCommunicationInMinistry := ⟨rule.1, rule.2 ⟨pastor, ministry⟩⟩

theorem hostile_periodical_permission_is_conditioned_by_reason_and_authority
    (c : HostilePeriodicalWritingCase) (rule : ClericPeriodicalPermission c)
    (scope : c.newspaperMagazineOrPeriodical ∧ c.accustomedToOpenAttackOnCatholicReligionOrGoodMorals ∧
      c.actuallyWritesForPublication ∧ (c.clericWriter ∨ c.memberOfReligiousInstituteWriter)) :
    c.justCauseForWriting ∧ c.reasonableCauseForWriting ∧ c.priorPermissionOfLocalOrdinary :=
  rule scope

theorem canon822p3_all_faithful_assist_pastoral_action_with_media_involved_priority
    (c : FaithfulPastoralMediaSupportCase) (rule : FaithfulPastoralMediaSupportByCanon822p3 c)
    (p : c.person) (faithful : c.christianFaithful p) :
    c.faithfulChargedToAssistPastoralAction p ∧ c.assistanceAimsAtChurchEffectiveFunctionThroughMedia p ∧
    ((c.hasAnyRoleInRegulationOfSocialCommunication p ∨ c.hasAnyRoleInUseOfSocialCommunication p) →
      c.faithfulEspeciallyChargedIfInvolved p) := rule p faithful

theorem collaborative_scripture_translation_requires_sound_explanations
    (c : CommunicationsCase) (rule : ScriptureTranslationPreparation c)
    (translation : c.work = .scriptureTranslation) (collaborative : c.translationPreparedEcumenically) :
    c.translationHasSoundExplanations :=
  rule ⟨translation, collaborative⟩

theorem prayer_book_publication_requires_local_ordinary_license
    (c : PrayerBookPublicationCase) (rule : PrayerBookPublicationGate c)
    (scope : c.prayerBook ∧ (c.intendedForPublicUseOfFaithful ∨ c.intendedForPrivateUseOfFaithful) ∧
      c.publishesPrayerBook) : c.priorPermissionOfLocalOrdinary := rule scope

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

structure EcclesiasticalUniversityConstitutionCase where
  ecclesiasticalUniversity : Prop
  ecclesiasticalFaculty : Prop
  actuallyConstituted : Prop
  erectedByApostolicSee : Prop
  constitutionApprovedByApostolicSee : Prop
  superiorDirectionBelongsToApostolicSee : Prop

def EcclesiasticalInstitutionConstitutionSourceGate (u : EcclesiasticalUniversityConstitutionCase) : Prop :=
  u.erectedByApostolicSee ∨ u.constitutionApprovedByApostolicSee

def EcclesiasticalInstitutionConstitutionByCanon816p1 (u : EcclesiasticalUniversityConstitutionCase) : Prop :=
  (u.ecclesiasticalUniversity ∨ u.ecclesiasticalFaculty) →
    u.superiorDirectionBelongsToApostolicSee ∧
    (u.actuallyConstituted → EcclesiasticalInstitutionConstitutionSourceGate u)

structure EcclesiasticalUniversityFormationPlanCase where
  constitution : EcclesiasticalUniversityConstitutionCase
  institutionBoundToHaveOwnStatutesApprovedByApostolicSee : Prop
  institutionBoundToHaveOwnStudyPlanApprovedByApostolicSee : Prop

def EcclesiasticalUniversityFormationPlan (u : EcclesiasticalUniversityFormationPlanCase) : Prop :=
  (u.constitution.ecclesiasticalUniversity ∨ u.constitution.ecclesiasticalFaculty) →
    u.institutionBoundToHaveOwnStatutesApprovedByApostolicSee ∧
    u.institutionBoundToHaveOwnStudyPlanApprovedByApostolicSee

structure EcclesiasticalDegreeAuthorityCase where
  institutionIsUniversity : Prop
  institutionIsFaculty : Prop
  institutionErectedByApostolicSee : Prop
  institutionApprovedByApostolicSee : Prop
  canConferAcademicDegreesWithCanonicalEffects : Prop

def EcclesiasticalDegreeAuthority (u : EcclesiasticalDegreeAuthorityCase) : Prop :=
  (u.institutionIsUniversity ∨ u.institutionIsFaculty) →
    u.canConferAcademicDegreesWithCanonicalEffects →
      u.institutionErectedByApostolicSee ∨ u.institutionApprovedByApostolicSee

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

structure HigherReligiousSciencesInstituteCase where
  conferenceOfBishops : Prop
  diocesanBishop : Prop
  establishmentPossible : Prop
  conferenceChargedToProvideEstablishment : Prop
  bishopChargedToProvideEstablishment : Prop
  institute : Type
  higherInstituteOfReligiousSciences : institute → Prop
  theologicalDisciplinesToBeTaught : institute → Prop
  otherDisciplinesOfChristianCultureToBeTaught : institute → Prop

def HigherInstituteProvisionWhenFeasible (u : HigherReligiousSciencesInstituteCase) : Prop :=
  ((u.conferenceOfBishops ∧ u.establishmentPossible) → u.conferenceChargedToProvideEstablishment) ∧
  ((u.diocesanBishop ∧ u.establishmentPossible) → u.bishopChargedToProvideEstablishment) ∧
  (∀ i, u.higherInstituteOfReligiousSciences i →
    u.theologicalDisciplinesToBeTaught i ∧ u.otherDisciplinesOfChristianCultureToBeTaught i)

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

-- The four supplied contexts concern this same ecclesiastical institution.
-- Adapt the institutional scope of the named canons without asserting Catholic
-- university classification or dispensing with their remaining actor/role conditions.
structure EcclesiasticalUniversityCatholicNormsCase where
  constitution : EcclesiasticalUniversityConstitutionCase
  governance : CatholicUniversityGovernanceCase
  oversight : CatholicUniversityDoctrinalOversightCase
  theologyTeaching : TheologyTeacherMandateCase
  pastoralCare : StudentPastoralCareCase

def EcclesiasticalUniversityObservesCatholicNorms (u : EcclesiasticalUniversityCatholicNormsCase) : Prop :=
  (u.constitution.ecclesiasticalUniversity ∨ u.constitution.ecclesiasticalFaculty) →
    CatholicUniversityGovernance {u.governance with catholicUniversity := True} ∧
    BishopSupervisesCatholicUniversity {u.oversight with catholicUniversity := True} ∧
    TheologyTeacherMandate {u.theologyTeaching with instituteOfHigherStudies := True} ∧
    StudentPastoralCare u.pastoralCare

def SuitableStudentsForHigherStudy (u : UniversityCase) : Prop :=
  u.studentsHaveRequiredAptitude

structure HigherStudyCandidateByCanon819 where
  diocesanBishop : Prop
  competentInstituteSuperior : Prop
  goodOfDioceseRequiresStudy : Prop
  goodOfReligiousInstituteRequiresStudy : Prop
  goodOfUniversalChurchRequiresStudy : Prop
  authorityBoundToArrangeSendingQualifiedPersonsForRequiredStudy : Prop
  candidateChosenForRequiredStudy : Prop
  candidateIsYoungPerson : Prop
  candidateIsCleric : Prop
  candidateIsInstituteMember : Prop
  candidateOutstandingInCharacter : Prop
  candidateOutstandingInVirtue : Prop
  candidateOutstandingInTalent : Prop
  authorityBoundToSendChosenCandidateToEcclesiasticalUniversityOrFaculty : Prop

def HigherStudyDutyByCanon819 (u : HigherStudyCandidateByCanon819) : Prop :=
  (u.diocesanBishop ∨ u.competentInstituteSuperior) →
  (u.goodOfDioceseRequiresStudy ∨ u.goodOfReligiousInstituteRequiresStudy ∨
    u.goodOfUniversalChurchRequiresStudy) →
    u.authorityBoundToArrangeSendingQualifiedPersonsForRequiredStudy ∧
    (u.candidateChosenForRequiredStudy →
      (u.candidateIsYoungPerson ∨ u.candidateIsCleric ∨ u.candidateIsInstituteMember) ∧
      u.candidateOutstandingInCharacter ∧ u.candidateOutstandingInVirtue ∧
      u.candidateOutstandingInTalent ∧ u.authorityBoundToSendChosenCandidateToEcclesiasticalUniversityOrFaculty)

theorem canon819_required_study_is_conditioned_on_church_good_and_listed_qualities
    (u : HigherStudyCandidateByCanon819) (rule : HigherStudyDutyByCanon819 u)
    (actor : u.diocesanBishop ∨ u.competentInstituteSuperior)
    (good : u.goodOfDioceseRequiresStudy ∨ u.goodOfReligiousInstituteRequiresStudy ∨
      u.goodOfUniversalChurchRequiresStudy) (chosen : u.candidateChosenForRequiredStudy) :
    (u.candidateIsYoungPerson ∨ u.candidateIsCleric ∨ u.candidateIsInstituteMember) ∧
    u.candidateOutstandingInCharacter ∧ u.candidateOutstandingInVirtue ∧
    u.candidateOutstandingInTalent ∧ u.authorityBoundToSendChosenCandidateToEcclesiasticalUniversityOrFaculty :=
  (rule actor good).2 chosen

theorem higher_institute_provision_is_conditioned_by_feasibility
    (u : HigherReligiousSciencesInstituteCase) (rule : HigherInstituteProvisionWhenFeasible u)
    (conference : u.conferenceOfBishops) (bishop : u.diocesanBishop) (possible : u.establishmentPossible) :
    u.conferenceChargedToProvideEstablishment ∧ u.bishopChargedToProvideEstablishment :=
  ⟨rule.1 ⟨conference, possible⟩, rule.2.1 ⟨bishop, possible⟩⟩

theorem canon821_religious_sciences_institutes_teach_theology_and_christian_culture
    (u : HigherReligiousSciencesInstituteCase) (rule : HigherInstituteProvisionWhenFeasible u)
    (i : u.institute) (inScope : u.higherInstituteOfReligiousSciences i) :
    u.theologicalDisciplinesToBeTaught i ∧ u.otherDisciplinesOfChristianCultureToBeTaught i := rule.2.2 i inScope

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
    (u : EcclesiasticalUniversityCatholicNormsCase) (rule : EcclesiasticalUniversityObservesCatholicNorms u)
    (scope : u.constitution.ecclesiasticalUniversity ∨ u.constitution.ecclesiasticalFaculty) :
    CatholicUniversityGovernance {u.governance with catholicUniversity := True} ∧
    BishopSupervisesCatholicUniversity {u.oversight with catholicUniversity := True} ∧
    TheologyTeacherMandate {u.theologyTeaching with instituteOfHigherStudies := True} ∧
    StudentPastoralCare u.pastoralCare := rule scope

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

theorem canon816p1_constituted_ecclesiastical_university_or_faculty_requires_see_erection_or_approval
    (u : EcclesiasticalUniversityConstitutionCase) (rule : EcclesiasticalInstitutionConstitutionByCanon816p1 u)
    (scope : u.ecclesiasticalUniversity ∨ u.ecclesiasticalFaculty) (constituted : u.actuallyConstituted) :
    EcclesiasticalInstitutionConstitutionSourceGate u := (rule scope).2 constituted

theorem canon816p1_superior_direction_belongs_to_apostolic_see
    (u : EcclesiasticalUniversityConstitutionCase) (rule : EcclesiasticalInstitutionConstitutionByCanon816p1 u)
    (scope : u.ecclesiasticalUniversity ∨ u.ecclesiasticalFaculty) :
    u.superiorDirectionBelongsToApostolicSee := (rule scope).1

theorem ecclesiastical_university_statutes_and_program_need_see_approval
    (u : EcclesiasticalUniversityFormationPlanCase) (rule : EcclesiasticalUniversityFormationPlan u)
    (scope : u.constitution.ecclesiasticalUniversity ∨ u.constitution.ecclesiasticalFaculty) :
    u.institutionBoundToHaveOwnStatutesApprovedByApostolicSee ∧
      u.institutionBoundToHaveOwnStudyPlanApprovedByApostolicSee := rule scope

theorem ecclesiastical_degrees_need_see_authority
    (u : EcclesiasticalDegreeAuthorityCase) (rule : EcclesiasticalDegreeAuthority u)
    (scope : u.institutionIsUniversity ∨ u.institutionIsFaculty)
    (capacity : u.canConferAcademicDegreesWithCanonicalEffects) :
    u.institutionErectedByApostolicSee ∨ u.institutionApprovedByApostolicSee :=
  rule scope capacity

theorem theology_teaching_without_mandate_fails
    (u : TheologyTeacherMandateCase) (scope : u.instituteOfHigherStudies ∧ u.teachesTheologicalDisciplines)
    (noMandate : ¬ u.hasMandateFromCompetentEcclesiasticalAuthority) : ¬ TheologyTeacherMandate u :=
  fun rule => noMandate (rule scope)

structure PublicationCase where
  work : PrintedWork
  publishesWork : Prop
  vernacularLanguageTranslation : Prop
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

/-- Prior approval of the very Scripture book to be published by either authority
named in c.825 §1; this is a necessary condition of publication. -/
def ScripturePublicationGate (p : PublicationCase) : Prop :=
  p.work = .scripture ∧ p.publishesWork →
    p.scriptureApprovedByApostolicSee ∨ p.scriptureApprovedByEpiscopalConference

/-- The vernacular translation itself must have approval from one of those same
named authorities, together with necessary and sufficient annotations.
The approval of an original edition cannot substitute for the translation's approval. -/
def ScriptureTranslationSameAuthorityByCanon825p1 (p : PublicationCase) : Prop :=
  p.work = .scriptureTranslation ∧ p.vernacularLanguageTranslation ∧ p.publishesWork →
    (p.translationApprovedByApostolicSee ∨ p.translationApprovedByEpiscopalConference) ∧
      p.translationHasNecessaryAndSufficientAnnotations

def ScriptureTranslationGate (p : PublicationCase) : Prop :=
  ScriptureTranslationSameAuthorityByCanon825p1 p

theorem scripture_translation_requires_named_approval
    (p : PublicationCase) (rule : ScriptureTranslationGate p)
    (scope : p.work = .scriptureTranslation ∧ p.vernacularLanguageTranslation ∧ p.publishesWork) :
    p.translationApprovedByApostolicSee ∨ p.translationApprovedByEpiscopalConference :=
  (rule scope).1

theorem canon825p1_translation_uses_same_approving_authority_and_annotations
    (p : PublicationCase) (rule : ScriptureTranslationSameAuthorityByCanon825p1 p)
    (scope : p.work = .scriptureTranslation ∧ p.vernacularLanguageTranslation ∧ p.publishesWork) :
    (p.translationApprovedByApostolicSee ∨ p.translationApprovedByEpiscopalConference) ∧
      p.translationHasNecessaryAndSufficientAnnotations := rule scope

structure EcumenicalScriptureTranslationCase where
  catholicFaithful : Prop
  collaborationWithSeparatedBrethren : Prop
  translationToBePreparedAndPublishedWithAppropriateAnnotations : Prop
  priorEpiscopalConferencePermissionForCollaborativeTranslation : Prop
  mayPrepareAndPublishUnderCanon825p2 : Prop

/-- The specifically granted collaborative route to prepare and publish an
annotated translation. This does not assert that every translation is collaborative,
nor replace the distinct approval prescript of c.825 p1. -/
def CatholicFaithfulScriptureTranslationByCanon825p2 (p : EcumenicalScriptureTranslationCase) : Prop :=
  p.mayPrepareAndPublishUnderCanon825p2 ↔
    p.catholicFaithful ∧ p.collaborationWithSeparatedBrethren ∧
      p.translationToBePreparedAndPublishedWithAppropriateAnnotations ∧
      p.priorEpiscopalConferencePermissionForCollaborativeTranslation

theorem canon825p2_translation_has_collaboration_annotations_and_conference_permission
    (p : EcumenicalScriptureTranslationCase) (rule : CatholicFaithfulScriptureTranslationByCanon825p2 p)
    (faculty : p.mayPrepareAndPublishUnderCanon825p2) :
    p.catholicFaithful ∧ p.collaborationWithSeparatedBrethren ∧
      p.translationToBePreparedAndPublishedWithAppropriateAnnotations ∧
      p.priorEpiscopalConferencePermissionForCollaborativeTranslation :=
  rule.mp faculty

theorem canon825p2_grants_annotated_collaborative_translation_route
    (p : EcumenicalScriptureTranslationCase) (rule : CatholicFaithfulScriptureTranslationByCanon825p2 p)
    (conditions : p.catholicFaithful ∧ p.collaborationWithSeparatedBrethren ∧
      p.translationToBePreparedAndPublishedWithAppropriateAnnotations ∧
      p.priorEpiscopalConferencePermissionForCollaborativeTranslation) :
    p.mayPrepareAndPublishUnderCanon825p2 :=
  rule.mpr conditions

structure LiturgicalReeditionCase where
  liturgicalBook : Prop
  vernacularTranslationOfLiturgicalBook : Prop
  partOfLiturgicalBookOrVernacularTranslation : Prop
  reprintsWork : Prop
  agreesWithApprovedEdition : Prop
  agreementEstablishedByAttestationOfOrdinaryOfPlaceOfPublication : Prop

def LiturgicalReeditionGate (p : LiturgicalReeditionCase) : Prop :=
  (p.liturgicalBook ∨ p.vernacularTranslationOfLiturgicalBook ∨
    p.partOfLiturgicalBookOrVernacularTranslation) ∧ p.reprintsWork →
      p.agreesWithApprovedEdition ∧
        p.agreementEstablishedByAttestationOfOrdinaryOfPlaceOfPublication

inductive CatecheticalPublicationRoute where
  | ordinary
  | canon775p2Archive
  | canon775p2Revised2022
  deriving DecidableEq, Repr

structure CatecheticalPublicationCase where
  catechism : Prop
  writingPertainingToCatecheticalInstruction : Prop
  translationOfCatechismOrCatecheticalWriting : Prop
  actuallyPublishes : Prop
  applicableRoute : CatecheticalPublicationRoute
  priorApprovalByLocalOrdinary : Prop
  conferenceArchive : CanonLaw.Stage4.TeachingAuthority.ConferenceCatechismCaseArchive
  conferenceRevised2022 : CanonLaw.Stage4.TeachingAuthority.ConferenceCatechismCaseRevised2022

/-- Approval of the concrete writing, preserving the special conference catechism
prescript of c.775 p2. Applicable source and route are qualified inputs. -/
def CatecheticalPublicationGate (p : CatecheticalPublicationCase) : Prop :=
  (p.catechism ∨ p.writingPertainingToCatecheticalInstruction ∨
    p.translationOfCatechismOrCatecheticalWriting) ∧ p.actuallyPublishes →
      match p.applicableRoute with
      | .ordinary => p.priorApprovalByLocalOrdinary
      | .canon775p2Archive =>
        p.catechism ∧ p.conferenceArchive.catechismActuallyIssuedUnderArchiveRoute ∧
          CanonLaw.Stage4.TeachingAuthority.ConferenceCatechismProvisionArchive p.conferenceArchive
      | .canon775p2Revised2022 =>
        p.catechism ∧ p.conferenceRevised2022.catechismActuallyIssuedUnder2022Route ∧
          CanonLaw.Stage4.TeachingAuthority.ConferenceCatechismProvisionRevised2022 p.conferenceRevised2022

def PublicReligiousBookGate (p : PublicationCase) : Prop :=
  p.publicDissemination ∧ (p.work = .theologyOrReligion) →
    (p.localOrdinaryLicense ∨ p.competentEcclesiasticalApproval)

theorem public_theology_book_requires_license_or_approval
    (p : PublicationCase) (rule : PublicReligiousBookGate p)
    (isPublic : p.publicDissemination) (work : p.work = .theologyOrReligion) :
    p.localOrdinaryLicense ∨ p.competentEcclesiasticalApproval := rule ⟨isPublic, work⟩

structure ReligiousBookSubjectCase where
  concernsSacredScripture : Prop
  concernsTheology : Prop
  concernsCanonLaw : Prop
  concernsEcclesiasticalHistory : Prop
  concernsReligiousOrMoralDisciplines : Prop

def SubjectCoveredByCanon827p2 (s : ReligiousBookSubjectCase) : Prop :=
  s.concernsSacredScripture ∨ s.concernsTheology ∨ s.concernsCanonLaw ∨
    s.concernsEcclesiasticalHistory ∨ s.concernsReligiousOrMoralDisciplines

structure ReligiousTextbookCase where
  book : Prop
  subjects : ReligiousBookSubjectCase
  elementarySchool : Prop
  middleSchool : Prop
  higherSchool : Prop
  usedAsTextOnWhichInstructionBased : Prop
  publishedWithApprovalOfCompetentEcclesiasticalAuthority : Prop
  subsequentlyApprovedByCompetentEcclesiasticalAuthorityBeforeInstructionalUse : Prop

def ReligiousTextbookUseGate (p : ReligiousTextbookCase) : Prop :=
  p.book ∧ SubjectCoveredByCanon827p2 p.subjects ∧
    (p.elementarySchool ∨ p.middleSchool ∨ p.higherSchool) ∧
    p.usedAsTextOnWhichInstructionBased →
      p.publishedWithApprovalOfCompetentEcclesiasticalAuthority ∨
        p.subsequentlyApprovedByCompetentEcclesiasticalAuthorityBeforeInstructionalUse

theorem religious_textbook_use_requires_competent_ecclesiastical_approval
    (p : ReligiousTextbookCase) (rule : ReligiousTextbookUseGate p)
    (scope : p.book ∧ SubjectCoveredByCanon827p2 p.subjects ∧
      (p.elementarySchool ∨ p.middleSchool ∨ p.higherSchool) ∧
      p.usedAsTextOnWhichInstructionBased) :
    p.publishedWithApprovalOfCompetentEcclesiasticalAuthority ∨
      p.subsequentlyApprovedByCompetentEcclesiasticalAuthorityBeforeInstructionalUse :=
  rule scope

structure OrdinaryJudgmentRecommendationCase where
  book : Prop
  subjects : ReligiousBookSubjectCase
  writing : Prop
  speciallyConcernsReligionOrGoodMorals : Prop
  recommendedToSubmitToJudgmentOfLocalOrdinary : Prop

def OrdinaryJudgmentRecommendationByCanon827p3 (p : OrdinaryJudgmentRecommendationCase) : Prop :=
  (p.book ∧ SubjectCoveredByCanon827p2 p.subjects) ∨
    (p.writing ∧ p.speciallyConcernsReligionOrGoodMorals) →
      p.recommendedToSubmitToJudgmentOfLocalOrdinary

theorem nontext_religious_or_moral_writings_are_recommended_for_ordinary_judgment
    (p : OrdinaryJudgmentRecommendationCase) (rule : OrdinaryJudgmentRecommendationByCanon827p3 p)
    (work : (p.book ∧ SubjectCoveredByCanon827p2 p.subjects) ∨
      (p.writing ∧ p.speciallyConcernsReligionOrGoodMorals)) :
    p.recommendedToSubmitToJudgmentOfLocalOrdinary := rule work

structure CensorReviewStandardsCase where
  isCensor : Prop
  fulfillingCensorOffice : Prop
  laysAsideAllFavoritism : Prop
  considersOnlyChurchDoctrineOnFaithAndMoralsAsProposedByEcclesiasticalMagisterium : Prop

def CensorReviewStandardsByCanon830p2 (p : CensorReviewStandardsCase) : Prop :=
  p.isCensor ∧ p.fulfillingCensorOffice →
    p.laysAsideAllFavoritism ∧
      p.considersOnlyChurchDoctrineOnFaithAndMoralsAsProposedByEcclesiasticalMagisterium

theorem canon830p2_censor_judges_impartially_according_to_magisterial_doctrine
    (p : CensorReviewStandardsCase) (rule : CensorReviewStandardsByCanon830p2 p)
    (scope : p.isCensor ∧ p.fulfillingCensorOffice) :
    p.laysAsideAllFavoritism ∧
      p.considersOnlyChurchDoctrineOnFaithAndMoralsAsProposedByEcclesiasticalMagisterium :=
  rule scope

structure CensorLicenseDecisionCase where
  censorAssignedToGiveJudgment : Prop
  censorBoundToGiveOpinionInWriting : Prop
  favorableWrittenCensorOpinion : Prop
  ordinaryResponsibleForLicenseDecision : Prop
  ordinaryJudgesPermissionOpportune : Prop
  ordinaryBoundToGrantPermissionForPublication : Prop
  ordinaryActuallyGrantsPermission : Prop
  grantorNameExpressedInPermission : Prop
  timeOfGrantExpressedInPermission : Prop
  placeOfGrantExpressedInPermission : Prop
  ordinaryActuallyDeniesPermission : Prop
  ordinaryBoundToCommunicateReasonsForDenialToAuthor : Prop

/-- The favorable report and the ordinary's prudent judgment constitute the
positive route to the prescribed grant, without asserting a grant has occurred. -/
def ReviewToLicenseRoute (p : CensorLicenseDecisionCase) : Prop :=
  p.favorableWrittenCensorOpinion ∧ p.ordinaryResponsibleForLicenseDecision ∧
    p.ordinaryJudgesPermissionOpportune

structure EcclesiasticalActsCollectionReprintCase where
  collectionOfDecreesOrActs : Prop
  authority : Type
  issuer : authority
  issuerIsEcclesiasticalAuthorityAndPublishedCollection : Prop
  reprintsCollection : Prop
  obtainedPriorPermissionFrom : authority → Prop
  condition : Type
  conditionPrescribedBy : authority → condition → Prop
  conditionObserved : condition → Prop

def ReprintEcclesiasticalActsGate (p : EcclesiasticalActsCollectionReprintCase) : Prop :=
  p.collectionOfDecreesOrActs ∧ p.issuerIsEcclesiasticalAuthorityAndPublishedCollection ∧
    p.reprintsCollection →
      p.obtainedPriorPermissionFrom p.issuer ∧
        (∀ c, p.conditionPrescribedBy p.issuer c → p.conditionObserved c)

def HostilePeriodicalWritingGate (p : HostilePeriodicalWritingCase) : Prop :=
  ClericPeriodicalPermission p

def FaithfulHostilePeriodicalRestriction (p : HostilePeriodicalWritingCase) : Prop :=
  p.newspaperMagazineOrPeriodical ∧ p.accustomedToOpenAttackOnCatholicReligionOrGoodMorals ∧
    p.actuallyWritesForPublication ∧ p.christianFaithfulWriter →
      p.justCauseForWriting ∧ p.reasonableCauseForWriting

structure ReligiousMemberPublicationCase where
  memberOfReligiousInstitute : Prop
  writingDealsWithQuestionsOfReligionOrMorals : Prop
  actuallyPublishesWriting : Prop
  priorPermissionOfOwnMajorSuperiorAccordingToConstitutions : Prop

def ReligiousMemberPublicationGate (p : ReligiousMemberPublicationCase) : Prop :=
  p.memberOfReligiousInstitute ∧ p.writingDealsWithQuestionsOfReligionOrMorals ∧
    p.actuallyPublishesWriting → p.priorPermissionOfOwnMajorSuperiorAccordingToConstitutions

def CatecheticalPublicUseGate (p : CatecheticalPublicationCase) : Prop :=
  CatecheticalPublicationGate p

theorem catechetical_publication_requires_ecclesiastical_approval
    (p : CatecheticalPublicationCase) (rule : CatecheticalPublicUseGate p)
    (scope : (p.catechism ∨ p.writingPertainingToCatecheticalInstruction ∨
      p.translationOfCatechismOrCatecheticalWriting) ∧ p.actuallyPublishes)
    (ordinary : p.applicableRoute = .ordinary) : p.priorApprovalByLocalOrdinary := by
  have conditions := rule scope
  rw [ordinary] at conditions
  exact conditions

theorem canon827p1_archive_conference_catechism_preserves_prior_see_approval
    (p : CatecheticalPublicationCase) (rule : CatecheticalPublicUseGate p)
    (scope : p.catechism ∧ p.actuallyPublishes)
    (archive : p.applicableRoute = .canon775p2Archive) :
    p.conferenceArchive.apostolicSeeApprovalObtainedBeforeThisIssuance := by
  have conditions := rule ⟨Or.inl scope.1, scope.2⟩
  rw [archive] at conditions
  exact (conditions.2.2.2 conditions.2.1).2.2.2

theorem canon827p1_revised_conference_catechism_preserves_prior_see_confirmation
    (p : CatecheticalPublicationCase) (rule : CatecheticalPublicUseGate p)
    (scope : p.catechism ∧ p.actuallyPublishes)
    (revised : p.applicableRoute = .canon775p2Revised2022) :
    p.conferenceRevised2022.apostolicSeeConfirmationObtainedBeforeThisIssuance := by
  have conditions := rule ⟨Or.inl scope.1, scope.2⟩
  rw [revised] at conditions
  exact (conditions.2.2.2 conditions.2.1).2.2.2

def RecommendApprovalForReligiousWork (p : OrdinaryJudgmentRecommendationCase) : Prop :=
  OrdinaryJudgmentRecommendationByCanon827p3 p

def ReligiousWorkInChurchGateFromFacts
    (bookOrWritingTreatsReligionOrMorals : Prop)
    (exhibitedSoldOrGivenInChurchOrOratory : Prop)
    (publishedWithCompetentPermissionOrSubsequentlyApprovedBeforeDistribution : Prop) : Prop :=
  (bookOrWritingTreatsReligionOrMorals ∧ exhibitedSoldOrGivenInChurchOrOratory) →
    publishedWithCompetentPermissionOrSubsequentlyApprovedBeforeDistribution

structure ReligiousWorkInChurchCase where
  bookOrOtherWriting : Prop
  treatsQuestionsOfReligionOrMorals : Prop
  church : Prop
  oratory : Prop
  exhibited : Prop
  sold : Prop
  given : Prop
  publishedWithCompetentEcclesiasticalPermission : Prop
  subsequentlyApprovedByCompetentAuthorityBeforeExhibitionSaleOrGift : Prop

def ReligiousWorkInChurchGate (p : ReligiousWorkInChurchCase) : Prop :=
  ReligiousWorkInChurchGateFromFacts
    (p.bookOrOtherWriting ∧ p.treatsQuestionsOfReligionOrMorals)
    ((p.church ∨ p.oratory) ∧ (p.exhibited ∨ p.sold ∨ p.given))
    (p.publishedWithCompetentEcclesiasticalPermission ∨
      p.subsequentlyApprovedByCompetentAuthorityBeforeExhibitionSaleOrGift)

structure PublicationGrantScopeCase where
  originalText : Type
  original : originalText
  grantOfApprovalForPublicationOf : originalText → Prop
  grantOfPermissionForPublicationOf : originalText → Prop
  newEditionOfOriginal : originalText → Prop
  translationOfOriginal : originalText → Prop
  originalGrantValidFor : originalText → Prop

def NewEditionSeparatePermission (p : PublicationGrantScopeCase) : Prop :=
  (p.grantOfApprovalForPublicationOf p.original ∨ p.grantOfPermissionForPublicationOf p.original) →
    p.originalGrantValidFor p.original ∧
      (∀ text, p.newEditionOfOriginal text ∨ p.translationOfOriginal text →
        ¬ p.originalGrantValidFor text)

def EcclesiasticalActsCollectionReprint (p : EcclesiasticalActsCollectionReprintCase) : Prop :=
  ReprintEcclesiasticalActsGate p

structure CensorAppointmentCase where
  conferenceOfBishops : Prop
  localOrdinary : Type
  isLocalOrdinary : localOrdinary → Prop
  censor : Type
  ordinaryApprovesPerson : localOrdinary → censor → Prop
  ordinaryMayEntrustBookJudgmentToPerson : localOrdinary → censor → Prop
  conferenceMayCompileCensorList : Prop
  conferenceMayEstablishCensorCommission : Prop
  conferenceActuallyCompiledList : Prop
  personOnConferenceCensorList : censor → Prop
  censorOutstandingInKnowledge : censor → Prop
  censorOutstandingInCorrectDoctrine : censor → Prop
  censorOutstandingInPrudence : censor → Prop
  listedCensorAvailableToDiocesanCurias : censor → Prop
  conferenceActuallyEstablishedCommission : Prop
  ordinaryMayConsultEstablishedCommission : localOrdinary → Prop

def CensorAppointmentRoute (p : CensorAppointmentCase) : Prop :=
  (∀ o c, p.isLocalOrdinary o → p.ordinaryApprovesPerson o c →
    p.ordinaryMayEntrustBookJudgmentToPerson o c) ∧
  (p.conferenceOfBishops →
    p.conferenceMayCompileCensorList ∧ p.conferenceMayEstablishCensorCommission) ∧
  (p.conferenceActuallyCompiledList →
    p.conferenceOfBishops ∧ (∀ c, p.personOnConferenceCensorList c →
      p.censorOutstandingInKnowledge c ∧ p.censorOutstandingInCorrectDoctrine c ∧
      p.censorOutstandingInPrudence c ∧ p.listedCensorAvailableToDiocesanCurias c)) ∧
  (p.conferenceActuallyEstablishedCommission →
    p.conferenceOfBishops ∧ (∀ o, p.isLocalOrdinary o →
      p.ordinaryMayConsultEstablishedCommission o))

def WrittenCensorReview (p : CensorLicenseDecisionCase) : Prop :=
  (p.censorAssignedToGiveJudgment → p.censorBoundToGiveOpinionInWriting) ∧
  (ReviewToLicenseRoute p → p.ordinaryBoundToGrantPermissionForPublication) ∧
  (p.ordinaryActuallyGrantsPermission →
    p.grantorNameExpressedInPermission ∧ p.timeOfGrantExpressedInPermission ∧
      p.placeOfGrantExpressedInPermission) ∧
  (p.ordinaryActuallyDeniesPermission → p.ordinaryBoundToCommunicateReasonsForDenialToAuthor)

structure PrintedBookPermissionInterpretationCase where
  licenseGrantedUnderCanon830p3 : Prop
  bookPublishedInPrint : Prop
  authenticInterpretation1987Applies : Prop
  licensePrintedInPublishedBook : Prop
  grantorNamePrinted : Prop
  dayOfConcessionPrinted : Prop
  placeOfConcessionPrinted : Prop

def PrintedBookPermissionBy1987Interpretation (p : PrintedBookPermissionInterpretationCase) : Prop :=
  p.licenseGrantedUnderCanon830p3 ∧ p.bookPublishedInPrint ∧ p.authenticInterpretation1987Applies →
    p.licensePrintedInPublishedBook ∧ p.grantorNamePrinted ∧
      p.dayOfConcessionPrinted ∧ p.placeOfConcessionPrinted

theorem canon830p3_printed_books_show_permission_grantor_day_and_place
    (p : PrintedBookPermissionInterpretationCase) (rule : PrintedBookPermissionBy1987Interpretation p)
    (scope : p.licenseGrantedUnderCanon830p3 ∧ p.bookPublishedInPrint ∧ p.authenticInterpretation1987Applies) :
    p.licensePrintedInPublishedBook ∧ p.grantorNamePrinted ∧
      p.dayOfConcessionPrinted ∧ p.placeOfConcessionPrinted := rule scope

theorem canon827p4_religion_or_moral_publication_in_church_needs_approval
    (p : ReligiousWorkInChurchCase) (rule : ReligiousWorkInChurchGate p)
    (writing : p.bookOrOtherWriting ∧ p.treatsQuestionsOfReligionOrMorals)
    (activity : (p.church ∨ p.oratory) ∧ (p.exhibited ∨ p.sold ∨ p.given)) :
    p.publishedWithCompetentEcclesiasticalPermission ∨
      p.subsequentlyApprovedByCompetentAuthorityBeforeExhibitionSaleOrGift :=
  rule ⟨writing, activity⟩

theorem prior_edition_license_does_not_cover_new_edition
    (p : PublicationGrantScopeCase) (rule : NewEditionSeparatePermission p)
    (grant : p.grantOfApprovalForPublicationOf p.original ∨ p.grantOfPermissionForPublicationOf p.original)
    (text : p.originalText) (newText : p.newEditionOfOriginal text ∨ p.translationOfOriginal text) :
    ¬ p.originalGrantValidFor text :=
  (rule grant).2 text newText

theorem canon829_original_approval_or_permission_valid_for_original_text
    (p : PublicationGrantScopeCase) (rule : NewEditionSeparatePermission p)
    (grant : p.grantOfApprovalForPublicationOf p.original ∨ p.grantOfPermissionForPublicationOf p.original) :
    p.originalGrantValidFor p.original := (rule grant).1

theorem unpermitted_acts_collection_reprint_fails_gate
    (p : EcclesiasticalActsCollectionReprintCase) (rule : EcclesiasticalActsCollectionReprint p)
    (scope : p.collectionOfDecreesOrActs ∧ p.issuerIsEcclesiasticalAuthorityAndPublishedCollection ∧
      p.reprintsCollection)
    (noPermission : ¬ p.obtainedPriorPermissionFrom p.issuer) : False :=
  noPermission (rule scope).1

theorem canon828_reprint_observes_every_condition_prescribed_by_issuer
    (p : EcclesiasticalActsCollectionReprintCase) (rule : EcclesiasticalActsCollectionReprint p)
    (scope : p.collectionOfDecreesOrActs ∧ p.issuerIsEcclesiasticalAuthorityAndPublishedCollection ∧
      p.reprintsCollection) (c : p.condition) (prescribed : p.conditionPrescribedBy p.issuer c) :
    p.conditionObserved c := (rule scope).2 c prescribed

theorem canon830p3_censor_bound_to_give_written_opinion
    (p : CensorLicenseDecisionCase) (rule : WrittenCensorReview p)
    (assigned : p.censorAssignedToGiveJudgment) :
    p.censorBoundToGiveOpinionInWriting := rule.1 assigned

theorem canon830p3_favorable_opinion_and_prudent_judgment_prescribe_grant
    (p : CensorLicenseDecisionCase) (rule : WrittenCensorReview p)
    (route : ReviewToLicenseRoute p) : p.ordinaryBoundToGrantPermissionForPublication :=
  rule.2.1 route

theorem canon830p3_granted_license_expresses_name_time_and_place
    (p : CensorLicenseDecisionCase) (rule : WrittenCensorReview p)
    (granted : p.ordinaryActuallyGrantsPermission) :
    p.grantorNameExpressedInPermission ∧ p.timeOfGrantExpressedInPermission ∧
      p.placeOfGrantExpressedInPermission := rule.2.2.1 granted

theorem canon830p3_denial_requires_reasons_communicated_to_author
    (p : CensorLicenseDecisionCase) (rule : WrittenCensorReview p)
    (denied : p.ordinaryActuallyDeniesPermission) :
    p.ordinaryBoundToCommunicateReasonsForDenialToAuthor := rule.2.2.2 denied

theorem canon830p1_ordinary_retains_right_to_entrust_approved_person
    (p : CensorAppointmentCase) (rule : CensorAppointmentRoute p)
    (o : p.localOrdinary) (c : p.censor) (ordinary : p.isLocalOrdinary o)
    (approved : p.ordinaryApprovesPerson o c) :
    p.ordinaryMayEntrustBookJudgmentToPerson o c := rule.1 o c ordinary approved

theorem canon830p1_conference_has_faculties_to_list_or_establish_commission
    (p : CensorAppointmentCase) (rule : CensorAppointmentRoute p) (conference : p.conferenceOfBishops) :
    p.conferenceMayCompileCensorList ∧ p.conferenceMayEstablishCensorCommission :=
  rule.2.1 conference

theorem canon830p1_listed_censors_have_qualifications_and_availability
    (p : CensorAppointmentCase) (rule : CensorAppointmentRoute p)
    (listed : p.conferenceActuallyCompiledList) (c : p.censor) (member : p.personOnConferenceCensorList c) :
    p.censorOutstandingInKnowledge c ∧ p.censorOutstandingInCorrectDoctrine c ∧
      p.censorOutstandingInPrudence c ∧ p.listedCensorAvailableToDiocesanCurias c :=
  (rule.2.2.1 listed).2 c member

theorem canon830p1_local_ordinary_may_consult_established_commission
    (p : CensorAppointmentCase) (rule : CensorAppointmentRoute p)
    (established : p.conferenceActuallyEstablishedCommission) (o : p.localOrdinary)
    (ordinary : p.isLocalOrdinary o) : p.ordinaryMayConsultEstablishedCommission o :=
  (rule.2.2.2 established).2 o ordinary

theorem religious_member_needs_major_superior_permission
    (p : ReligiousMemberPublicationCase) (rule : ReligiousMemberPublicationGate p)
    (scope : p.memberOfReligiousInstitute ∧ p.writingDealsWithQuestionsOfReligionOrMorals ∧
      p.actuallyPublishesWriting) : p.priorPermissionOfOwnMajorSuperiorAccordingToConstitutions :=
  rule scope

theorem faithful_writer_needs_just_reason_for_hostile_periodical
    (p : HostilePeriodicalWritingCase) (rule : FaithfulHostilePeriodicalRestriction p)
    (scope : p.newspaperMagazineOrPeriodical ∧ p.accustomedToOpenAttackOnCatholicReligionOrGoodMorals ∧
      p.actuallyWritesForPublication ∧ p.christianFaithfulWriter) :
    p.justCauseForWriting ∧ p.reasonableCauseForWriting := rule scope

theorem recommended_religious_publication_has_ordinary_judgment_recommendation
    (p : OrdinaryJudgmentRecommendationCase) (rule : RecommendApprovalForReligiousWork p)
    (scope : (p.book ∧ SubjectCoveredByCanon827p2 p.subjects) ∨
      (p.writing ∧ p.speciallyConcernsReligionOrGoodMorals)) :
    p.recommendedToSubmitToJudgmentOfLocalOrdinary := rule scope

theorem scripture_publication_requires_one_named_approval
    (p : PublicationCase) (rule : ScripturePublicationGate p)
    (scope : p.work = .scripture ∧ p.publishesWork) :
    p.scriptureApprovedByApostolicSee ∨ p.scriptureApprovedByEpiscopalConference :=
  rule scope

theorem canon826p2_reprint_requires_attested_agreement_with_approved_edition
    (p : LiturgicalReeditionCase) (rule : LiturgicalReeditionGate p)
    (scope : (p.liturgicalBook ∨ p.vernacularTranslationOfLiturgicalBook ∨
      p.partOfLiturgicalBookOrVernacularTranslation) ∧ p.reprintsWork) :
    p.agreesWithApprovedEdition ∧
      p.agreementEstablishedByAttestationOfOrdinaryOfPlaceOfPublication :=
  rule scope

theorem negative_censor_report_does_not_satisfy_review_to_license
    (p : CensorLicenseDecisionCase) (negative : ¬ p.favorableWrittenCensorOpinion) :
    ¬ ReviewToLicenseRoute p := fun route => negative route.1

theorem reprint_requires_permission_in_modeled_scope
    (p : EcclesiasticalActsCollectionReprintCase) (rule : ReprintEcclesiasticalActsGate p)
    (scope : p.collectionOfDecreesOrActs ∧ p.issuerIsEcclesiasticalAuthorityAndPublishedCollection ∧
      p.reprintsCollection) : p.obtainedPriorPermissionFrom p.issuer :=
  (rule scope).1

theorem cleric_periodical_permission_is_not_replaced_by_just_reason
    (p : HostilePeriodicalWritingCase) (rule : HostilePeriodicalWritingGate p)
    (scope : p.newspaperMagazineOrPeriodical ∧ p.accustomedToOpenAttackOnCatholicReligionOrGoodMorals ∧
      p.actuallyWritesForPublication ∧ (p.clericWriter ∨ p.memberOfReligiousInstituteWriter)) :
    p.justCauseForWriting ∧ p.reasonableCauseForWriting ∧ p.priorPermissionOfLocalOrdinary := rule scope

structure ProfessionCase where
  numberedCategoryApplies : Prop
  boundToMakePersonalProfessionOfFaith : Prop
  boundToUseApostolicSeeApprovedFormula : Prop
  boundToObserveForumPrescribedForApplicableCategory : Prop

def ProfessionRequired (p : ProfessionCase) : Prop :=
  p.numberedCategoryApplies →
    p.boundToMakePersonalProfessionOfFaith ∧ p.boundToUseApostolicSeeApprovedFormula

def ProfessionDutyByCanon833 (p : ProfessionCase) : Prop :=
  ProfessionRequired p ∧
    (p.numberedCategoryApplies → p.boundToObserveForumPrescribedForApplicableCategory)

theorem profession_is_personal_and_uses_approved_formula
    (p : ProfessionCase) (rule : ProfessionRequired p) (scope : p.numberedCategoryApplies) :
    p.boundToMakePersonalProfessionOfFaith ∧ p.boundToUseApostolicSeeApprovedFormula :=
  rule scope

theorem canon833_profession_preserves_formula_and_forum_requirement
    (p : ProfessionCase) (rule : ProfessionDutyByCanon833 p) (scope : p.numberedCategoryApplies) :
    p.boundToMakePersonalProfessionOfFaith ∧ p.boundToUseApostolicSeeApprovedFormula ∧
      p.boundToObserveForumPrescribedForApplicableCategory :=
  ⟨(rule.1 scope).1, (rule.1 scope).2, rule.2 scope⟩

structure CouncilAndSynodProfessionCase where
  profession : ProfessionCase
  ecumenicalCouncil : Prop
  particularCouncil : Prop
  synodOfBishops : Prop
  diocesanSynod : Prop
  attendsAssembly : Prop
  deliberativeVote : Prop
  consultativeVote : Prop
  presidentOfAssembly : Prop
  boundToProfessBeforePresidentOrHisDelegate : Prop
  boundToProfessBeforeCouncilOrSynod : Prop

def CoveredCouncilOrSynod (p : CouncilAndSynodProfessionCase) : Prop :=
  p.ecumenicalCouncil ∨ p.particularCouncil ∨ p.synodOfBishops ∨ p.diocesanSynod

def CouncilAndSynodProfessionByCanon833i1 (p : CouncilAndSynodProfessionCase) : Prop :=
  ProfessionDutyByCanon833 p.profession ∧
  (CoveredCouncilOrSynod p ∧ p.attendsAssembly ∧
    (p.deliberativeVote ∨ p.consultativeVote) ∧ ¬ p.presidentOfAssembly →
      p.profession.numberedCategoryApplies ∧ p.boundToProfessBeforePresidentOrHisDelegate) ∧
  (CoveredCouncilOrSynod p ∧ p.presidentOfAssembly →
    p.profession.numberedCategoryApplies ∧ p.boundToProfessBeforeCouncilOrSynod)

theorem council_consultative_vote_is_within_profession_rule
    (p : CouncilAndSynodProfessionCase) (rule : CouncilAndSynodProfessionByCanon833i1 p)
    (scope : CoveredCouncilOrSynod p ∧ p.attendsAssembly ∧
      (p.deliberativeVote ∨ p.consultativeVote) ∧ ¬ p.presidentOfAssembly) :
    p.profession.boundToMakePersonalProfessionOfFaith ∧ p.profession.boundToUseApostolicSeeApprovedFormula ∧
      p.boundToProfessBeforePresidentOrHisDelegate :=
  let duty := rule.2.1 scope
  ⟨(rule.1.1 duty.1).1, (rule.1.1 duty.1).2, duty.2⟩

theorem canon833i1_president_professes_before_council_or_synod
    (p : CouncilAndSynodProfessionCase) (rule : CouncilAndSynodProfessionByCanon833i1 p)
    (scope : CoveredCouncilOrSynod p ∧ p.presidentOfAssembly) :
    p.profession.boundToMakePersonalProfessionOfFaith ∧ p.profession.boundToUseApostolicSeeApprovedFormula ∧
      p.boundToProfessBeforeCouncilOrSynod :=
  let duty := rule.2.2 scope
  ⟨(rule.1.1 duty.1).1, (rule.1.1 duty.1).2, duty.2⟩

structure CardinalPromotionProfessionCase where
  profession : ProfessionCase
  promotedToCardinalatialDignity : Prop
  statute : Type
  sacredCollegeStatuteAppliesToProfession : statute → Prop
  boundToObserveStatuteInMakingProfession : statute → Prop

def CardinalProfessionByCanon833i2 (p : CardinalPromotionProfessionCase) : Prop :=
  ProfessionDutyByCanon833 p.profession ∧
    (p.promotedToCardinalatialDignity →
      p.profession.numberedCategoryApplies ∧
        (∀ n, p.sacredCollegeStatuteAppliesToProfession n → p.boundToObserveStatuteInMakingProfession n))

theorem canon833i2_cardinal_promotion_requires_profession_under_college_statutes
    (p : CardinalPromotionProfessionCase) (rule : CardinalProfessionByCanon833i2 p)
    (promoted : p.promotedToCardinalatialDignity) :
    p.profession.boundToMakePersonalProfessionOfFaith ∧ p.profession.boundToUseApostolicSeeApprovedFormula ∧
      (∀ n, p.sacredCollegeStatuteAppliesToProfession n → p.boundToObserveStatuteInMakingProfession n) :=
  let duty := rule.2 promoted
  ⟨(rule.1.1 duty.1).1, (rule.1.1 duty.1).2, duty.2⟩

structure EpiscopalProfessionCase where
  profession : ProfessionCase
  promotedToEpiscopate : Prop
  legallyEquivalentToDiocesanBishop : Prop
  boundToProfessBeforeApostolicSeeDelegate : Prop

def EpiscopalProfessionByCanon833i3 (p : EpiscopalProfessionCase) : Prop :=
  ProfessionDutyByCanon833 p.profession ∧
    (p.promotedToEpiscopate ∨ p.legallyEquivalentToDiocesanBishop →
      p.profession.numberedCategoryApplies ∧ p.boundToProfessBeforeApostolicSeeDelegate)

theorem canon833i3_episcopal_promotion_or_equivalence_requires_profession_before_see_delegate
    (p : EpiscopalProfessionCase) (rule : EpiscopalProfessionByCanon833i3 p)
    (scope : p.promotedToEpiscopate ∨ p.legallyEquivalentToDiocesanBishop) :
    p.profession.boundToMakePersonalProfessionOfFaith ∧ p.profession.boundToUseApostolicSeeApprovedFormula ∧
      p.boundToProfessBeforeApostolicSeeDelegate :=
  let duty := rule.2 scope
  ⟨(rule.1.1 duty.1).1, (rule.1.1 duty.1).2, duty.2⟩

structure DiocesanAdministratorProfessionCase where
  profession : ProfessionCase
  diocesanAdministrator : Prop
  boundToProfessBeforeCollegeOfConsultors : Prop

def DiocesanAdministratorProfessionByCanon833i4 (p : DiocesanAdministratorProfessionCase) : Prop :=
  ProfessionDutyByCanon833 p.profession ∧
    (p.diocesanAdministrator →
      p.profession.numberedCategoryApplies ∧ p.boundToProfessBeforeCollegeOfConsultors)

theorem canon833i4_diocesan_administrator_professes_before_college_of_consultors
    (p : DiocesanAdministratorProfessionCase) (rule : DiocesanAdministratorProfessionByCanon833i4 p)
    (administrator : p.diocesanAdministrator) :
    p.profession.boundToMakePersonalProfessionOfFaith ∧ p.profession.boundToUseApostolicSeeApprovedFormula ∧
      p.boundToProfessBeforeCollegeOfConsultors :=
  let duty := rule.2 administrator
  ⟨(rule.1.1 duty.1).1, (rule.1.1 duty.1).2, duty.2⟩

structure VicarProfessionCase where
  profession : ProfessionCase
  vicarGeneral : Prop
  episcopalVicar : Prop
  judicialVicar : Prop
  boundToProfessBeforeDiocesanBishopOrHisDelegate : Prop

def VicarProfessionByCanon833i5 (p : VicarProfessionCase) : Prop :=
  ProfessionDutyByCanon833 p.profession ∧
    (p.vicarGeneral ∨ p.episcopalVicar ∨ p.judicialVicar →
      p.profession.numberedCategoryApplies ∧ p.boundToProfessBeforeDiocesanBishopOrHisDelegate)

theorem canon833i5_vicars_profess_before_diocesan_bishop_or_delegate
    (p : VicarProfessionCase) (rule : VicarProfessionByCanon833i5 p)
    (scope : p.vicarGeneral ∨ p.episcopalVicar ∨ p.judicialVicar) :
    p.profession.boundToMakePersonalProfessionOfFaith ∧ p.profession.boundToUseApostolicSeeApprovedFormula ∧
      p.boundToProfessBeforeDiocesanBishopOrHisDelegate :=
  let duty := rule.2 scope
  ⟨(rule.1.1 duty.1).1, (rule.1.1 duty.1).2, duty.2⟩

structure PastoralSeminaryAndDiaconateProfessionCase where
  profession : ProfessionCase
  pastor : Prop
  seminaryRector : Prop
  seminaryTheologyTeacher : Prop
  seminaryPhilosophyTeacher : Prop
  toBePromotedToDiaconate : Prop
  boundToProfessAtBeginningOfUndertakenOffice : Prop
  boundToProfessBeforeLocalOrdinaryOrHisDelegate : Prop

def PastoralSeminaryOfficeByCanon833i6 (p : PastoralSeminaryAndDiaconateProfessionCase) : Prop :=
  p.pastor ∨ p.seminaryRector ∨ p.seminaryTheologyTeacher ∨ p.seminaryPhilosophyTeacher

def PastoralSeminaryAndDiaconateProfessionByCanon833i6 (p : PastoralSeminaryAndDiaconateProfessionCase) : Prop :=
  ProfessionDutyByCanon833 p.profession ∧
    ((PastoralSeminaryOfficeByCanon833i6 p ∨ p.toBePromotedToDiaconate) →
      p.profession.numberedCategoryApplies ∧ p.boundToProfessBeforeLocalOrdinaryOrHisDelegate) ∧
    (PastoralSeminaryOfficeByCanon833i6 p → p.boundToProfessAtBeginningOfUndertakenOffice)

theorem canon833i6_named_offices_profess_at_beginning_before_ordinary_or_delegate
    (p : PastoralSeminaryAndDiaconateProfessionCase) (rule : PastoralSeminaryAndDiaconateProfessionByCanon833i6 p)
    (office : PastoralSeminaryOfficeByCanon833i6 p) :
    p.profession.boundToMakePersonalProfessionOfFaith ∧ p.profession.boundToUseApostolicSeeApprovedFormula ∧
      p.boundToProfessBeforeLocalOrdinaryOrHisDelegate ∧ p.boundToProfessAtBeginningOfUndertakenOffice :=
  let duty := rule.2.1 (Or.inl office)
  ⟨(rule.1.1 duty.1).1, (rule.1.1 duty.1).2, duty.2, rule.2.2 office⟩

theorem canon833i6_diaconate_candidate_professes_before_ordinary_or_delegate
    (p : PastoralSeminaryAndDiaconateProfessionCase) (rule : PastoralSeminaryAndDiaconateProfessionByCanon833i6 p)
    (candidate : p.toBePromotedToDiaconate) :
    p.profession.boundToMakePersonalProfessionOfFaith ∧ p.profession.boundToUseApostolicSeeApprovedFormula ∧
      p.boundToProfessBeforeLocalOrdinaryOrHisDelegate :=
  let duty := rule.2.1 (Or.inr candidate)
  ⟨(rule.1.1 duty.1).1, (rule.1.1 duty.1).2, duty.2⟩

structure UniversityProfessionCase where
  profession : ProfessionCase
  rectorOfEcclesiasticalOrCatholicUniversity : Prop
  teachesFaithOrMoralsDisciplineInAnyUniversity : Prop
  grandChancellorLacking : Prop
  universityRectorIsPriest : Prop
  candidateForumIsGrandChancellorOrDelegate : Prop
  candidateForumIsLocalOrdinaryOrDelegate : Prop
  candidateForumIsUniversityRectorOrDelegate : Prop
  boundToProfessAtBeginningOfFunction : Prop
  boundToProfessBeforeAuthorizedForum : Prop
  actuallyMakesRectorProfessionBeforeCandidate : Prop
  actuallyMakesTeacherProfessionBeforeCandidate : Prop

def UniversityRectorProfessionForumEligible (p : UniversityProfessionCase) : Prop :=
  (¬ p.grandChancellorLacking ∧ p.candidateForumIsGrandChancellorOrDelegate) ∨
    (p.grandChancellorLacking ∧ p.candidateForumIsLocalOrdinaryOrDelegate)

def UniversityTeacherProfessionForumEligible (p : UniversityProfessionCase) : Prop :=
  (p.universityRectorIsPriest ∧ p.candidateForumIsUniversityRectorOrDelegate) ∨
    p.candidateForumIsLocalOrdinaryOrDelegate

def UniversityProfessionByCanon833i7 (p : UniversityProfessionCase) : Prop :=
  ProfessionDutyByCanon833 p.profession ∧
    ((p.rectorOfEcclesiasticalOrCatholicUniversity ∨ p.teachesFaithOrMoralsDisciplineInAnyUniversity) →
      p.profession.numberedCategoryApplies ∧ p.boundToProfessAtBeginningOfFunction ∧
        p.boundToProfessBeforeAuthorizedForum) ∧
    (p.rectorOfEcclesiasticalOrCatholicUniversity ∧ p.actuallyMakesRectorProfessionBeforeCandidate →
      UniversityRectorProfessionForumEligible p) ∧
    (p.teachesFaithOrMoralsDisciplineInAnyUniversity ∧ p.actuallyMakesTeacherProfessionBeforeCandidate →
      UniversityTeacherProfessionForumEligible p)

theorem canon833i7_university_rectors_and_relevant_teachers_profess_at_commencement
    (p : UniversityProfessionCase) (rule : UniversityProfessionByCanon833i7 p)
    (scope : p.rectorOfEcclesiasticalOrCatholicUniversity ∨ p.teachesFaithOrMoralsDisciplineInAnyUniversity) :
    p.profession.boundToMakePersonalProfessionOfFaith ∧ p.profession.boundToUseApostolicSeeApprovedFormula ∧
      p.boundToProfessAtBeginningOfFunction ∧ p.boundToProfessBeforeAuthorizedForum :=
  let duty := rule.2.1 scope
  ⟨(rule.1.1 duty.1).1, (rule.1.1 duty.1).2, duty.2.1, duty.2.2⟩

theorem canon833i7_rector_profession_uses_chancellor_or_fallback_ordinary
    (p : UniversityProfessionCase) (rule : UniversityProfessionByCanon833i7 p)
    (scope : p.rectorOfEcclesiasticalOrCatholicUniversity ∧ p.actuallyMakesRectorProfessionBeforeCandidate) :
    UniversityRectorProfessionForumEligible p := rule.2.2.1 scope

theorem canon833i7_teacher_profession_uses_priest_rector_or_ordinary
    (p : UniversityProfessionCase) (rule : UniversityProfessionByCanon833i7 p)
    (scope : p.teachesFaithOrMoralsDisciplineInAnyUniversity ∧ p.actuallyMakesTeacherProfessionBeforeCandidate) :
    UniversityTeacherProfessionForumEligible p := rule.2.2.2 scope

structure ClericalInstituteOrSocietySuperiorProfessionCase where
  profession : ProfessionCase
  superiorInClericalReligiousInstitute : Prop
  superiorInClericalSocietyOfApostolicLife : Prop
  constitutionalNorm : Type
  constitutionalNormAppliesToProfession : constitutionalNorm → Prop
  boundToObserveConstitutionalNormInMakingProfession : constitutionalNorm → Prop

def SuperiorProfessionByCanon833i8 (p : ClericalInstituteOrSocietySuperiorProfessionCase) : Prop :=
  ProfessionDutyByCanon833 p.profession ∧
    (p.superiorInClericalReligiousInstitute ∨ p.superiorInClericalSocietyOfApostolicLife →
      p.profession.numberedCategoryApplies ∧
        (∀ n, p.constitutionalNormAppliesToProfession n → p.boundToObserveConstitutionalNormInMakingProfession n))

theorem canon833i8_clerical_institute_or_society_superiors_profess_under_constitutions
    (p : ClericalInstituteOrSocietySuperiorProfessionCase) (rule : SuperiorProfessionByCanon833i8 p)
    (scope : p.superiorInClericalReligiousInstitute ∨ p.superiorInClericalSocietyOfApostolicLife) :
    p.profession.boundToMakePersonalProfessionOfFaith ∧ p.profession.boundToUseApostolicSeeApprovedFormula ∧
      (∀ n, p.constitutionalNormAppliesToProfession n → p.boundToObserveConstitutionalNormInMakingProfession n) :=
  let duty := rule.2 scope
  ⟨(rule.1.1 duty.1).1, (rule.1.1 duty.1).2, duty.2⟩

end CanonLaw.Stage4.EducationAndPublication
