import CanonLaw.Stage4.ParochialMinistry
import CanonLaw.Stage4.WorshipAndSacredPlaces
import CanonLaw.Stage4.DiocesanCouncilsAndFinance
import CanonLaw.Stage4.HolyOrders
import CanonLaw.Stage4.BaptismAndConfirmation
import CanonLaw.Stage4.ClericalLifeAndPrelatures
import CanonLaw.Stage4.Matrimony
import CanonLaw.Stage4.EpiscopalGovernance
import CanonLaw.Stage4.SeminaryFormation
import CanonLaw.Stage4.Eucharist
import CanonLaw.Stage4.PenalLaw
import CanonLaw.Stage4.TeachingAuthority
import CanonLaw.Stage4.ConsecratedLife
import CanonLaw.Stage4.ReligiousGovernanceAndTransfer
import CanonLaw.Stage4.EducationAndPublication
import CanonLaw.Stage4.BookIVSubstantive
import CanonLaw.BookIII.Canon783
import CanonLaw.BookVII.Parallel.Agent3
import CanonLaw.BookVII.Parallel.Agent1
import CanonLaw.BookVII.Parallel.Agent2
import CanonLaw.BookVII.Parallel.Agent2Supplement

open CanonLaw.Stage4.ParochialMinistry
open CanonLaw.Stage4.WorshipAndSacredPlaces
open CanonLaw.Stage4.DiocesanCouncilsAndFinance
open CanonLaw.Stage4.HolyOrders
open CanonLaw.Stage4.BaptismAndConfirmation
open CanonLaw.Stage4.ClericalLifeAndPrelatures
open CanonLaw.Stage4.Matrimony
open CanonLaw.Stage4.EpiscopalGovernance
open CanonLaw.Stage4.SeminaryFormation
open CanonLaw.Stage4.Eucharist
open CanonLaw.Stage4.PenalLaw
open CanonLaw.Stage4.TeachingAuthority
open CanonLaw.Stage4.ConsecratedLife
open CanonLaw.Stage4.ReligiousGovernanceAndTransfer
open CanonLaw.Stage4.EducationAndPublication
open CanonLaw.Stage4.BookIVSubstantive

example (p : PastorOffice) (h : ProperPastorByCanon519 p) :
    p.parishProperPastor /\ p.pastoralCareEntrusted /\ p.entrustedCommunity /\
      p.underDiocesanBishopAuthority /\ p.calledToShareBishopsMinistryOfChrist /\
      p.exercisesTeachingFunction /\ p.exercisesSanctifyingFunction /\
      p.exercisesGoverningFunction /\ p.cooperatesWithOtherPresbytersOrDeacons /\
      p.receivesAssistanceOfLayFaithful /\ p.functionsExercisedAccordingToLaw := h

example (c : CathedralChapterRules) (h : ParishChapterSeparationByCanon510p1 c)
    (united : c.parishUnitedToChapter) :
    Not c.newParishUnionToChapter /\ c.parishSeparatedFromChapterByBishop := by
  exact ⟨h.1, h.2 united⟩

example (a : AuxiliaryBishopGovernance) (h : HarmoniousServiceByCanon407p3 a)
    (service : a.coadjutorAndAuxiliaryDutyExercised) :
    a.calledToShareDiocesanBishopsSolicitude /\ a.harmoniousCooperation :=
  ⟨h.1, h.2 service⟩

example (c : CoadjutorSuccession) (h : AutomaticSuccessionByCanon409p1 c)
    (appointed : c.coadjutorAppointed) (vacant : c.seeVacant)
    (possessed : c.coadjutorTakesPossession) (legitimate : c.coadjutorPossessionIsLegitimate) :
    c.becomesDiocesanBishop /\ c.successionOccursImmediatelyUponVacancy :=
  coadjutor_succession_requires_vacancy_and_possession c h appointed vacant possessed legitimate

example (c : SeminaryAdmissionCase) (h : PriorDismissalTestimonyByCanon241p3 c)
    (dismissed : c.previouslyDismissedFromSeminaryOrInstitute) :
    c.priorSuperiorTestimony /\ c.priorSuperiorTestimonyAddressesDismissalOrDepartureCause :=
  prior_dismissal_requires_superior_testimony c h dismissed

example (e : EucharisticDiscipline) (h : EucharisticAssemblyByCanon899p2 e) :
    e.peopleOfGodGatheredForEucharisticSynaxis /\
      (e.assemblyLedByBishop \/
        (e.assemblyLedByPresbyter /\ e.presbyterPresidesUnderBishopAuthority)) /\
      e.presidingMinisterActsInPersonaChristi /\ e.allPresentFaithfulParticipate /\
      e.participationFollowsOrdersAndLiturgicalFunctions :=
  canon899p2_assembly_has_presiding_minister_and_ordered_participation e h

example (c : CensureRemissionCaseByCanon1358)
    (eligible : CensureRemissionMayBeGrantedByCanon1358p1 c)
    (qualified : QualifiedCensureRemitterByCanon1358 c.base) :
    CensureRemissionNotDeniedByCanon1358p1 c :=
  canon1358p1_remission_cannot_be_denied_after_contumacy_and_reparation c eligible qualified

example (w : WorshipDiscipline) (h : BurialRegisterByCanon1182 w)
    (completed : w.burialCompleted) :
    w.burialRegisterEntryMadeAfterCompletion /\ w.burialRecordedUnderParticularLaw :=
  h completed

example (d : DevotionalDiscipline) (h : VowSuspensionByCanon1195 d)
    (condition : d.vowerControlsVowSubjectMatter /\ d.vowFulfillmentWouldCausePrejudiceToVower) :
    d.suspensionPermittedByCanon1195 /\ d.suspensionPermissionLimitedToPeriodOfPrejudice :=
  h condition

example (o : HolyOrdersDiscipline) (h : CelibacyCommitmentByCanon1037 o)
    (scopeAndAdmission :
      (o.candidateIsUnmarriedPermanentDiaconateCandidate \/ o.candidateIsPresbyterateCandidate) /\
        o.candidateAdmittedToDiaconate) :
    o.celibacyPubliclyAssumedInPrescribedRiteBeforeGodAndChurch \/
      o.perpetualVowsInReligiousInstitute := h scopeAndAdmission

example (o : HolyOrdersDiscipline) (h : OrdinationCertificateByCanon1053p2 o)
    (foreignWithLetters : o.externallyOrdainedByForeignBishopWithDimissorialLetters) :
    o.authenticOrdinationCertificateIssued /\
      o.externallyOrdainedCandidateShowsCertificateToOwnOrdinary :=
  ⟨h.1, h.2 foreignWithLetters⟩

example (c : PenalPreceptByCanon1319) (indeterminate : c.penaltyIsDeterminate = false) :
    Not (PenalPreceptAllowedByCanon1319p1 c) :=
  canon1319p1_indeterminate_penalty_cannot_be_threatened_by_precept c indeterminate

example (g : ReligiousGovernanceNorms) (h : ParticipationOrganFaithfulnessByCanon633p1 g) :
    g.participationOrgansFaithfullyFulfillAssignedTask /\
      g.participationOrgansFollowUniversalAndProperLaw /\
      g.participationOrgansExpressAllMembersForCommonGood := h

example (g : ReligiousGovernanceNorms) (h : ParticipationExpressionByCanon633p2 g) :
    g.participationUsedWithPrudentDiscretion /\
      g.participationMethodConformsToInstituteNatureAndPurpose := h

example (r : ReligiousApostolateRelations) (bishop : r.diocesanBishop)
    (occasion : r.timeOfPastoralVisitation \/ r.caseOfNecessityForVisitation)
    (eligible : EligibleVisitationSiteByCanon683p1 r) :
    EpiscopalVisitationAuthorizedByCanon683p1 r .personallyByDiocesanBishop /\
      EpiscopalVisitationAuthorizedByCanon683p1 r .anotherPersonActingForDiocesanBishop :=
  canon683p1_eligible_work_is_within_bishops_visitation_faculty r bishop occasion eligible

example (r : ReligiousInstructionCase) (rule : ReligiousInstructionAuthorityByCanon804p1 r)
    (catholic : r.catholicReligiousInstructionOrEducation)
    (scope : (r.school /\ r.deliveredInThisSchool) \/ r.deliveredThroughInstrumentOfSocialCommunication) :
    r.subjectToChurchAuthority /\ r.conferenceCompetentAndChargedToIssueGeneralNorms /\
      r.diocesanBishopCompetentAndChargedToRegulate /\ r.diocesanBishopCompetentAndChargedToOversee :=
  canon804p1_religious_instruction_under_ecclesial_control_and_norms r rule catholic scope

example (r : ReligiousInstructionCase) (rule : ReligionTeacherExcellenceByCanon804p2 r)
    (_nonCatholic : r.schoolIsNonCatholic) (school : r.school) (ordinary : r.localOrdinary)
    (designated : r.teacherDesignatedForCatholicReligionInstruction) :
    r.ordinaryChargedToEnsureTeacherExcelsInCorrectDoctrine /\
      r.ordinaryChargedToEnsureTeacherExcelsInChristianLifeWitness /\
      r.ordinaryChargedToEnsureTeacherExcelsInPedagogicalSkill :=
  canon804p2_teacher_excellence_requires_doctrine_witness_and_pedagogy r rule ordinary school designated

example (r : ReligiousInstructionCase) (rule : LocalOrdinaryTeacherCompetenceByCanon805 r)
    (ordinary : r.localOrdinary) (teacher : r.teacherOfReligionInOrdinaryDiocese) :
    r.ordinaryHasAppointmentCompetenceForReligionTeacher /\ r.ordinaryHasApprovalCompetenceForReligionTeacher /\
      ((r.reasonOfReligionRequiresTeacherRemoval \/ r.reasonOfMoralsRequiresTeacherRemoval) ->
        r.ordinaryHasRemovalCompetenceForReligionTeacher /\ r.ordinaryHasCompetenceToRequireRemovalOfReligionTeacher) :=
  canon805_local_ordinary_has_appointment_and_removal_competence r rule ordinary teacher

example (c : ConfirmationDiscipline) (h : OutsideDioceseConfirmationByCanon886p2 c)
    (outside : c.bishopAdministersConfirmationOutsideOwnDiocese) :
    c.recipientIsBishopsOwnSubject \/ c.outsideDioceseHasPresumedOrExpressLicense :=
  h outside

example (c : ClericalObligation) (trigger :
    c.managesLayPersonGoods \/ c.undertakesSecularOfficeRequiringAccounts)
    (missing : Not c.ordinaryPermissionForLayGoodsManagement) :
    Not (ClericalFinancialConductLimitsByCanon285p4 c) :=
  canon285p4_unlicensed_management_or_accountable_office_fails c trigger missing

example (d : MarriageDissolutionDiscipline) (h : PaulineInterrogationExceptionByCanon1144p2 d)
    (done : d.interrogationDone) :
    d.interrogationAfterBaptism \/
      (d.interrogationBeforeBaptism /\ d.graveCauseForPreBaptismException /\
        d.ordinaryPermitsPreBaptismInterrogation) := h.1 done

example (x : ConsecratedMissionCase) (h : ConsecratedMissionService x)
    (member : x.memberOfInstituteOfConsecratedLife) :
    x.dedicatedToServiceOfChurchByConsecration /\
      x.obligatedToPerformMissionaryActionInSpecialManner /\
      x.obligatedToPerformMissionaryActionInMannerProperToInstitute := h member

example (f : CanonLaw.BookIII.Canon783.MissionaryDutyFacts)
    (h : CanonLaw.BookIII.Canon783.specialMissionaryDuty f = true)
    (member : f.consecratedInstituteMember = true) :
    f.dedicatedToChurchServiceByConsecration = true /\ f.missionaryActionUndertaken = true /\
      f.actionFollowsInstituteSpecificManner = true :=
  CanonLaw.BookIII.Canon783.c783_member_requires_missionary_action_in_institute_specific_manner
    f h member

example :
    CanonLaw.BookVII.Parallel.Agent3.incidentalAppealWithinFifteenDays
      CanonLaw.BookVII.Parallel.Agent3.incidentalAppealAtFifteenDays = true :=
  CanonLaw.BookVII.Parallel.Agent3.canon1637p3_incidental_appeal_accepted_at_fifteenth_day

example :
    CanonLaw.BookVII.Parallel.Agent3.executableNullityNotificationCompliant
      CanonLaw.BookVII.Parallel.Agent3.executableNullityNotificationComplete = true :=
  CanonLaw.BookVII.Parallel.Agent3.canon1682p2_complete_timely_notification_and_both_register_entries_complies

example (f : CanonLaw.BookVII.Parallel.Agent2.PresumptionFacts)
    (h : CanonLaw.BookVII.Parallel.Agent2.presumptionKind f = true) :
    f.subjectMatterUncertain = true /\ f.conjectureProbable = true :=
  let facts := CanonLaw.BookVII.Parallel.Agent2.canon1584_presumption_distinguishes_law_from_judicial_inference
    f h
  ⟨facts.1, facts.2.1⟩

example (f : CanonLaw.BookVII.Parallel.Agent1.RotaAppealTribunalFacts)
    (h : CanonLaw.BookVII.Parallel.Agent1.rotaAppealTribunalByCanon1443 f = true) :
    f.tribunalIsRomanRota = true /\ f.constitutedByRomanPontiff = true /\
      f.ordinaryTribunal = true /\ f.establishedToReceiveAppeals = true :=
  CanonLaw.BookVII.Parallel.Agent1.canon1443_roman_rota_is_the_ordinary_papal_appeal_tribunal
    f h

example (d : CanonLaw.BookVII.Parallel.Agent2Supplement.OralCitationDeadlines)
    (h : CanonLaw.BookVII.Parallel.Agent2Supplement.oralCitationDeadlinesValid d = true) :
    d.orderWithinDays ≤ 3 ∧ d.responseWithinDays ≤ 15 ∧
      d.judgeOrdersCopyOfPetitionNotifiedToRespondent = true ∧
      d.responseOpportunityAllowsWrittenResponse = true ∧
      d.responseOpportunityIsToTribunalChancery = true :=
  CanonLaw.BookVII.Parallel.Agent2Supplement.canon1659p1_deadline_validity_requires_three_and_fifteen_day_limits
    d h
