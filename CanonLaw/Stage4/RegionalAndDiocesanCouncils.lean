import CanonLaw.Stage4.JuridicPersons
import CanonLaw.Stage4.CollegialVoting
import CanonLaw.Stage4.Governance
import CanonLaw.Stage4.ParticularChurches
import CanonLaw.Stage4.EpiscopalGovernance
import CanonLaw.Sources.Identity

/-! Book II, cc.431-481. This module distinguishes province and conference
competence, plenary-decree conditions, diocesan synod consultation from the
bishop's legislative authority, and curial/vicarial executive competence. -/
namespace CanonLaw.Stage4.RegionalAndDiocesanCouncils

open CanonLaw.Ontology

structure ProvinceScope where
  facts : CoherentFacts
  province : InstitutionId
  territory : TerritoryId
  assessedAt : Instant
  legitimatelyConstitutedProvinceAt : InstitutionId -> TerritoryId -> Instant -> Prop

def CanonicalProvinceAt (c : ProvinceScope) : Prop :=
  c.legitimatelyConstitutedProvinceAt c.province c.territory c.assessedAt

structure ProvinceFormationCase where
  scope : ProvinceScope
  churches : List InstitutionId
  neighboringParticularChurches : List InstitutionId -> Prop
  localPersonsAndPlacesConsidered : List InstitutionId -> TerritoryId -> Prop
  proposedToFosterCommonPastoralAction : List InstitutionId -> TerritoryId -> Prop
  proposedToFosterBishopRelations : List InstitutionId -> TerritoryId -> Prop
  definedProvinceTerritory : TerritoryId -> Prop
  churchesActuallyGrouped : List InstitutionId -> InstitutionId -> Instant -> Prop

/-- Neighboring particular churches are to be grouped. The duty exists even
before a compliant proposal or an act of constitution. -/
def ProvinceFormationDutyByCanon431p1 (c : ProvinceFormationCase) : Prop :=
  c.neighboringParticularChurches c.churches

/-- Source-relative criteria for a compliant proposed grouping. -/
def ProvinceFormationByCanon431p1 (c : ProvinceFormationCase) : Prop :=
  ProvinceFormationDutyByCanon431p1 c ∧
  c.localPersonsAndPlacesConsidered c.churches c.scope.territory ∧
  c.proposedToFosterCommonPastoralAction c.churches c.scope.territory ∧
  c.proposedToFosterBishopRelations c.churches c.scope.territory ∧
  c.definedProvinceTerritory c.scope.territory

def ActualProvinceFormationByCanon431p1 (c : ProvinceFormationCase) : Prop :=
  ProvinceFormationByCanon431p1 c ∧ CanonicalProvinceAt c.scope ∧
  c.churchesActuallyGrouped c.churches c.scope.province c.scope.assessedAt

structure ProvinceAssignmentCase where
  scope : ProvinceScope
  church : InstitutionId
  particularChurchAt : InstitutionId -> Instant -> Prop
  existsWithinProvinceTerritory : InstitutionId -> TerritoryId -> Instant -> Prop
  exceptionSurveyComplete : Prop
  specificLawfulExemption : InstitutionId -> InstitutionId -> Instant -> Prop
  actuallyAssigned : InstitutionId -> InstitutionId -> Instant -> Prop

def ProvinceAssignmentByCanon431p2 (c : ProvinceAssignmentCase) : Prop :=
  CanonicalProvinceAt c.scope ∧ c.particularChurchAt c.church c.scope.assessedAt ∧
  c.existsWithinProvinceTerritory c.church c.scope.territory c.scope.assessedAt ∧
  c.exceptionSurveyComplete ∧ Not (c.specificLawfulExemption c.church c.scope.province c.scope.assessedAt)

def ActualProvinceAssignmentByCanon431p2 (c : ProvinceAssignmentCase) : Prop :=
  ProvinceAssignmentByCanon431p2 c ∧ c.actuallyAssigned c.church c.scope.province c.scope.assessedAt

theorem canon431p1_neighboring_churches_are_grouped_for_bounded_common_pastoral_action
    (c : ProvinceFormationCase) (h : ProvinceFormationByCanon431p1 c) :
    c.localPersonsAndPlacesConsidered c.churches c.scope.territory := h.2.1

theorem canon431p2_particular_churches_in_province_territory_are_assigned_to_it
    (c : ProvinceAssignmentCase) (h : ProvinceAssignmentByCanon431p2 c) :
    c.existsWithinProvinceTerritory c.church c.scope.territory c.scope.assessedAt := h.2.2.1

inductive ProvinceChangeKind where | constitute | suppress | alter
  deriving DecidableEq

structure ProvinceChangeCase where
  scope : ProvinceScope
  authority : SubjectId
  act : EventId
  actAt : Instant
  kind : ProvinceChangeKind
  isSupremeChurchAuthorityAt : SubjectId -> Instant -> Prop
  bishopsInterestedInChange : PhysicalPersonId -> InstitutionId -> ProvinceChangeKind -> Prop
  interestedBishopSurveyComplete : Prop
  priorHearingOfBishop : EventId -> PhysicalPersonId -> InstitutionId -> ProvinceChangeKind -> Prop
  actualProvinceChange : EventId -> SubjectId -> InstitutionId -> ProvinceChangeKind -> Prop

def ProvinceChangeByCanon431p3 (c : ProvinceChangeCase) : Prop :=
  c.isSupremeChurchAuthorityAt c.authority c.actAt ∧ c.interestedBishopSurveyComplete ∧
  ∀ bishop, c.bishopsInterestedInChange bishop c.scope.province c.kind ->
    ∃ hearing time, c.scope.facts.facts.eventOccurred hearing time ∧ time.tick < c.actAt.tick ∧
      c.priorHearingOfBishop hearing bishop c.scope.province c.kind

def ActualProvinceChangeByCanon431p3 (c : ProvinceChangeCase) : Prop :=
  ProvinceChangeByCanon431p3 c ∧ c.scope.facts.facts.eventOccurred c.act c.actAt ∧
  c.actAt.tick <= c.scope.assessedAt.tick ∧ c.actualProvinceChange c.act c.authority c.scope.province c.kind

theorem province_changes_are_reserved_to_supreme_authority_after_hearing
    (c : ProvinceChangeCase) (h : ProvinceChangeByCanon431p3 c) :
    c.isSupremeChurchAuthorityAt c.authority c.actAt := h.1

structure ProvinceAuthorityCase where
  scope : ProvinceScope
  council : InstitutionId
  metropolitan : PhysicalPersonId
  power : String
  provincialCouncilOf : InstitutionId -> InstitutionId -> Instant -> Prop
  metropolitanOf : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  applicableLawConfersCouncilPower : VersionId -> InstitutionId -> InstitutionId -> String -> Instant -> Prop
  applicableLawConfersMetropolitanPower : VersionId -> PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop

def ProvinceCouncilAuthorityByCanon432p1 (c : ProvinceAuthorityCase) : Prop :=
  CanonicalProvinceAt c.scope ∧ c.provincialCouncilOf c.council c.scope.province c.scope.assessedAt ∧
  ∃ law, c.applicableLawConfersCouncilPower law c.council c.scope.province c.power c.scope.assessedAt

def ProvinceMetropolitanAuthorityByCanon432p1 (c : ProvinceAuthorityCase) : Prop :=
  CanonicalProvinceAt c.scope ∧ c.metropolitanOf c.metropolitan c.scope.province c.scope.assessedAt ∧
  ∃ law, c.applicableLawConfersMetropolitanPower law c.metropolitan c.scope.province c.power c.scope.assessedAt

def ProvinceAuthorityByCanon432p1 (c : ProvinceAuthorityCase) : Prop :=
  CanonicalProvinceAt c.scope ∧ c.provincialCouncilOf c.council c.scope.province c.scope.assessedAt ∧
  c.metropolitanOf c.metropolitan c.scope.province c.scope.assessedAt

def ProvincePersonalityByCanon432p2 (c : ProvinceScope) : Prop :=
  CanonicalProvinceAt c

theorem canon432p1_province_authority_belongs_to_council_and_metropolitan_under_law
    (c : ProvinceAuthorityCase) (h : ProvinceAuthorityByCanon432p1 c) :
    c.provincialCouncilOf c.council c.scope.province c.scope.assessedAt ∧
    c.metropolitanOf c.metropolitan c.scope.province c.scope.assessedAt := h.2

theorem province_personality_is_acquired_ipso_iure
    (c : ProvinceScope) (h : CanonicalProvinceAt c) : ProvincePersonalityByCanon432p2 c := h

structure RegionalUnionCase where
  facts : CoherentFacts
  region : InstitutionId
  provinces : List InstitutionId
  conference : InstitutionId
  proposal : EventId
  proposedAt : Instant
  assessedAt : Instant
  neighboringCanonicalProvinces : List InstitutionId -> Instant -> Prop
  usefulRegionalUnion : List InstitutionId -> InstitutionId -> Instant -> Prop
  episcopalConference : InstitutionId -> Instant -> Prop
  conferenceProposesUnion : EventId -> InstitutionId -> List InstitutionId -> InstitutionId -> Prop
  seeUnitesProvinces : EventId -> List InstitutionId -> InstitutionId -> Prop
  regionLegitimatelyExists : InstitutionId -> Instant -> Prop
  competentAuthorityMayErectRegion : SubjectId -> InstitutionId -> Instant -> Prop
  regionErectedAsJuridicPerson : EventId -> SubjectId -> InstitutionId -> Prop

def RegionalUnionByCanon433p1 (c : RegionalUnionCase) : Prop :=
  c.neighboringCanonicalProvinces c.provinces c.assessedAt ∧
  c.usefulRegionalUnion c.provinces c.region c.assessedAt ∧
  c.episcopalConference c.conference c.proposedAt ∧
  c.facts.facts.eventOccurred c.proposal c.proposedAt ∧ c.proposedAt.tick <= c.assessedAt.tick ∧
  c.conferenceProposesUnion c.proposal c.conference c.provinces c.region

def ActualRegionalUnionByCanon433p1 (c : RegionalUnionCase) : Prop :=
  RegionalUnionByCanon433p1 c ∧
  ∃ event time, c.facts.facts.eventOccurred event time ∧
    c.proposedAt.tick <= time.tick ∧ time.tick <= c.assessedAt.tick ∧
    c.seeUnitesProvinces event c.provinces c.region

def RegionalPersonalityByCanon433p2 (c : RegionalUnionCase) (authority : SubjectId) : Prop :=
  c.regionLegitimatelyExists c.region c.assessedAt ∧
  c.competentAuthorityMayErectRegion authority c.region c.assessedAt

def ActualRegionalPersonalityErectionByCanon433p2 (c : RegionalUnionCase) (authority : SubjectId) : Prop :=
  ∃ event time, c.facts.facts.eventOccurred event time ∧ time.tick <= c.assessedAt.tick ∧
    c.regionLegitimatelyExists c.region time ∧ c.competentAuthorityMayErectRegion authority c.region time ∧
    c.regionErectedAsJuridicPerson event authority c.region

theorem canon433p1_see_can_unite_neighboring_provinces_into_proposed_region
    (c : RegionalUnionCase) (h : ActualRegionalUnionByCanon433p1 c) : RegionalUnionByCanon433p1 c := h.1

theorem canon433p2_region_may_be_erected_as_juridic_person
    (c : RegionalUnionCase) (authority : SubjectId) (h : RegionalPersonalityByCanon433p2 c authority) :
    c.regionLegitimatelyExists c.region c.assessedAt := h.1

structure RegionalMeetingCase where
  facts : CoherentFacts
  region : InstitutionId
  meeting : InstitutionId
  assessedAt : Instant
  ecclesiasticalRegionAt : InstitutionId -> Instant -> Prop
  bishopsConventionOfRegion : InstitutionId -> InstitutionId -> Instant -> Prop
  fostersCooperation : InstitutionId -> InstitutionId -> Instant -> Prop
  fostersCommonPastoralAction : InstitutionId -> InstitutionId -> Instant -> Prop
  conferenceLegalPower : String -> Prop
  specificallyGrantedByHolySee : EventId -> InstitutionId -> String -> Prop
  grantOperativeAt : EventId -> InstitutionId -> String -> Instant -> Prop
  grantSurveyComplete : Prop

def RegionalMeetingLimitsByCanon434 (c : RegionalMeetingCase) : Prop :=
  c.ecclesiasticalRegionAt c.region c.assessedAt ∧
  c.bishopsConventionOfRegion c.meeting c.region c.assessedAt

/-- A canonically identified regional bishops' convention has these pastoral
functions; the duty does not attest that either has actually been fulfilled. -/
def RegionalPastoralFunctionsDutyByCanon434 (c : RegionalMeetingCase) : Prop :=
  RegionalMeetingLimitsByCanon434 c

def RegionalPastoralFunctionsFulfilledByCanon434 (c : RegionalMeetingCase) : Prop :=
  RegionalPastoralFunctionsDutyByCanon434 c ∧ c.fostersCooperation c.meeting c.region c.assessedAt ∧
  c.fostersCommonPastoralAction c.meeting c.region c.assessedAt

def SpecialRegionalConferencePowerByCanon434 (c : RegionalMeetingCase) (power : String) : Prop :=
  RegionalMeetingLimitsByCanon434 c ∧ c.conferenceLegalPower power ∧
  ∃ event time, c.facts.facts.eventOccurred event time ∧ time.tick <= c.assessedAt.tick ∧
    c.specificallyGrantedByHolySee event c.meeting power ∧ c.grantOperativeAt event c.meeting power c.assessedAt

def ConferencePowerUnavailableByCanon434 (c : RegionalMeetingCase) (power : String) : Prop :=
  RegionalMeetingLimitsByCanon434 c ∧ c.conferenceLegalPower power ∧
  c.grantSurveyComplete ∧ Not (SpecialRegionalConferencePowerByCanon434 c power)

theorem canon434_regional_meeting_has_no_conference_power_without_grant
    (c : RegionalMeetingCase) (power : String) (h : ConferencePowerUnavailableByCanon434 c power) :
    Not (SpecialRegionalConferencePowerByCanon434 c power) := h.2.2.2

/-- The authentic reply printed in AAS 81 (1989) p.388 answers both
questions concerning auxiliary bishops negatively. Applicability of that
source is an identified input; this is a nontextual effect on cc.434/452. -/
inductive ConventionLeadershipRole where | president | proPresident
  deriving DecidableEq

structure AuxiliaryConventionLeadershipCase where
  facts : CoherentFacts
  candidate : PhysicalPersonId
  convention : InstitutionId
  role : ConventionLeadershipRole
  assessedAt : Instant
  applicableAuthenticReply1988For434And452 : VersionId -> InstitutionId -> Instant -> Prop
  interpretation : VersionId
  auxiliaryBishopAt : PhysicalPersonId -> Instant -> Prop
  episcopalConferenceAt : InstitutionId -> Instant -> Prop
  regionalBishopsConventionAt : InstitutionId -> Instant -> Prop
  servesInRole : EventId -> PhysicalPersonId -> InstitutionId -> ConventionLeadershipRole -> Prop

def AuxiliaryConventionLeadershipExcludedByAuthentic434And452 (c : AuxiliaryConventionLeadershipCase) : Prop :=
  c.applicableAuthenticReply1988For434And452 c.interpretation c.convention c.assessedAt ∧
  c.auxiliaryBishopAt c.candidate c.assessedAt ∧
  (c.episcopalConferenceAt c.convention c.assessedAt ∨ c.regionalBishopsConventionAt c.convention c.assessedAt)

structure MetropolitanOfficeCase where
  scope : ProvinceScope
  bishop : PhysicalPersonId
  archdiocese : InstitutionId
  office : OfficeId
  presidesProvinceAsMetropolitan : PhysicalPersonId -> InstitutionId -> OfficeId -> Instant -> Prop
  archbishopOfDiocese : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  officeAttachedToSee : OfficeId -> InstitutionId -> Instant -> Prop
  romanPontiffDeterminedOrApprovedSee : EventId -> InstitutionId -> OfficeId -> Prop

def MetropolitanOfficeByCanon435 (c : MetropolitanOfficeCase) : Prop :=
  CanonicalProvinceAt c.scope ∧
  c.presidesProvinceAsMetropolitan c.bishop c.scope.province c.office c.scope.assessedAt ∧
  c.archbishopOfDiocese c.bishop c.archdiocese c.scope.assessedAt ∧
  c.officeAttachedToSee c.office c.archdiocese c.scope.assessedAt ∧
  ∃ event time, c.scope.facts.facts.eventOccurred event time ∧ time.tick <= c.scope.assessedAt.tick ∧
    c.romanPontiffDeterminedOrApprovedSee event c.archdiocese c.office

theorem canon435_metropolitan_office_is_attached_to_pontiff_approved_or_determined_see
    (c : MetropolitanOfficeCase) (h : MetropolitanOfficeByCanon435 c) :
    c.officeAttachedToSee c.office c.archdiocese c.scope.assessedAt := h.2.2.2.1


structure MetropolitanCompetenceCase where
  metropolitan : MetropolitanOfficeCase
  suffraganSee : InstitutionId
  suffraganBishop : PhysicalPersonId
  isSuffraganInProvince : InstitutionId -> InstitutionId -> Instant -> Prop
  suffraganBishopFor : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  particularAbuse : String
  ecclesiasticalAbusePresent : String -> InstitutionId -> Instant -> Prop
  safeguardsFaithAndEcclesiasticalDiscipline : PhysicalPersonId -> InstitutionId -> Instant -> Prop
  actuallyReportsAbuseToRomanPontiff : EventId -> PhysicalPersonId -> InstitutionId -> String -> Prop
  visitationCause : String
  suffraganNeglectedCanonicalVisit : PhysicalPersonId -> InstitutionId -> String -> Instant -> Prop
  seeApprovedCauseForCanonicalVisit : EventId -> InstitutionId -> String -> Prop
  conductsCanonicalVisitation : EventId -> PhysicalPersonId -> InstitutionId -> String -> Prop
  appointmentCase : CanonLaw.Stage4.EpiscopalGovernance.AdministratorElectionCase
  circumstancesDemandSpecialPower : String -> InstitutionId -> Instant -> Prop
  specialMatter : String
  particularLaw : VersionId
  particularLawDefinesSpecialPower : VersionId -> String -> InstitutionId -> InstitutionId -> Instant -> Prop
  seeConfersSpecialPower : EventId -> PhysicalPersonId -> InstitutionId -> String -> VersionId -> Prop
  specialPowerGrantOperativeAt : EventId -> PhysicalPersonId -> InstitutionId -> String -> VersionId -> Instant -> Prop

def MetropolitanSuffraganScope (m : MetropolitanCompetenceCase) : Prop :=
  MetropolitanOfficeByCanon435 m.metropolitan ∧
  m.isSuffraganInProvince m.suffraganSee m.metropolitan.scope.province m.metropolitan.scope.assessedAt

def SuffraganVigilanceByCanon436p1i1 (m : MetropolitanCompetenceCase) : Prop :=
  MetropolitanSuffraganScope m

def ActualVigilanceByCanon436p1i1 (m : MetropolitanCompetenceCase) : Prop :=
  SuffraganVigilanceByCanon436p1i1 m ∧
  m.safeguardsFaithAndEcclesiasticalDiscipline m.metropolitan.bishop m.suffraganSee
    m.metropolitan.scope.assessedAt

def AbuseReportingDutyByCanon436p1i1 (m : MetropolitanCompetenceCase) : Prop :=
  SuffraganVigilanceByCanon436p1i1 m ∧
  m.ecclesiasticalAbusePresent m.particularAbuse m.suffraganSee m.metropolitan.scope.assessedAt

def ActualAbuseReportByCanon436p1i1 (m : MetropolitanCompetenceCase) : Prop :=
  AbuseReportingDutyByCanon436p1i1 m ∧
  ∃ event time, m.metropolitan.scope.facts.facts.eventOccurred event time ∧ time.tick <= m.metropolitan.scope.assessedAt.tick ∧
    m.actuallyReportsAbuseToRomanPontiff event m.metropolitan.bishop m.suffraganSee m.particularAbuse

def MetropolitanVisitationByCanon436p1i2 (m : MetropolitanCompetenceCase) : Prop :=
  MetropolitanSuffraganScope m ∧
  m.suffraganBishopFor m.suffraganBishop m.suffraganSee m.metropolitan.scope.assessedAt ∧
  m.suffraganNeglectedCanonicalVisit m.suffraganBishop m.suffraganSee m.visitationCause m.metropolitan.scope.assessedAt ∧
  ∃ approval time, m.metropolitan.scope.facts.facts.eventOccurred approval time ∧
    time.tick <= m.metropolitan.scope.assessedAt.tick ∧
    m.seeApprovedCauseForCanonicalVisit approval m.suffraganSee m.visitationCause

def ActualMetropolitanVisitationByCanon436p1i2 (m : MetropolitanCompetenceCase) : Prop :=
  MetropolitanVisitationByCanon436p1i2 m ∧
  ∃ approval approvedAt visit visitedAt,
    m.metropolitan.scope.facts.facts.eventOccurred approval approvedAt ∧
    m.seeApprovedCauseForCanonicalVisit approval m.suffraganSee m.visitationCause ∧
    m.metropolitan.scope.facts.facts.eventOccurred visit visitedAt ∧
    approvedAt.tick < visitedAt.tick ∧ visitedAt.tick <= m.metropolitan.scope.assessedAt.tick ∧
    m.conductsCanonicalVisitation visit m.metropolitan.bishop m.suffraganSee m.visitationCause

def AdministratorDesignationByCanon436p1i3 (m : MetropolitanCompetenceCase) : Prop :=
  MetropolitanSuffraganScope m ∧
  m.appointmentCase.metropolitan = m.metropolitan.bishop ∧
  m.appointmentCase.vacancy.scope.see = m.suffraganSee ∧
  m.appointmentCase.vacancy.scope.assessedAt = m.metropolitan.scope.assessedAt ∧
  (CanonLaw.Stage4.EpiscopalGovernance.MetropolitanDesignationByCanon421p2 m.appointmentCase ∨
   CanonLaw.Stage4.EpiscopalGovernance.MetropolitanRemedialDesignationByCanon425p3 m.appointmentCase)

def MetropolitanAdministratorDesignationByCanon436p1i3 (m : MetropolitanCompetenceCase) : Prop :=
  AdministratorDesignationByCanon436p1i3 m

def MetropolitanEnumeratedCompetenceByCanon436p1 (m : MetropolitanCompetenceCase) : Prop :=
  MetropolitanSuffraganScope m

def MetropolitanSpecialPowersByCanon436p2 (m : MetropolitanCompetenceCase) : Prop :=
  MetropolitanOfficeByCanon435 m.metropolitan ∧
  m.circumstancesDemandSpecialPower m.specialMatter m.metropolitan.scope.province m.metropolitan.scope.assessedAt

def MetropolitanSpecialFacultyByCanon436p2 (m : MetropolitanCompetenceCase) : Prop :=
  MetropolitanSpecialPowersByCanon436p2 m ∧
  m.particularLawDefinesSpecialPower m.particularLaw m.specialMatter
    m.metropolitan.archdiocese m.metropolitan.scope.province m.metropolitan.scope.assessedAt ∧
  ∃ grant time, m.metropolitan.scope.facts.facts.eventOccurred grant time ∧
    time.tick <= m.metropolitan.scope.assessedAt.tick ∧
    m.seeConfersSpecialPower grant m.metropolitan.bishop m.metropolitan.scope.province m.specialMatter m.particularLaw ∧
    m.specialPowerGrantOperativeAt grant m.metropolitan.bishop m.metropolitan.scope.province m.specialMatter
      m.particularLaw m.metropolitan.scope.assessedAt

theorem metropolitan_reports_abuses_and_safeguards_discipline
    (m : MetropolitanCompetenceCase) (h : AbuseReportingDutyByCanon436p1i1 m) :
    SuffraganVigilanceByCanon436p1i1 m := h.1

theorem canon436p1_lists_limited_metropolitan_competences_in_suffragan_dioceses
    (m : MetropolitanCompetenceCase) (h : MetropolitanEnumeratedCompetenceByCanon436p1 m) :
    MetropolitanSuffraganScope m := h

theorem metropolitan_visits_only_after_approved_cause_and_neglect
    (m : MetropolitanCompetenceCase) (h : ActualMetropolitanVisitationByCanon436p1i2 m) :
    MetropolitanVisitationByCanon436p1i2 m := h.1

theorem canon436p1i3_metropolitan_designates_administrator_in_statutory_fallback_cases
    (m : MetropolitanCompetenceCase) (h : MetropolitanAdministratorDesignationByCanon436p1i3 m) :
    CanonLaw.Stage4.EpiscopalGovernance.MetropolitanDesignationByCanon421p2 m.appointmentCase ∨
      CanonLaw.Stage4.EpiscopalGovernance.MetropolitanRemedialDesignationByCanon425p3 m.appointmentCase :=
  h.2.2.2.2

theorem canon436p2_special_metropolitan_power_is_set_by_particular_law
    (m : MetropolitanCompetenceCase) (h : MetropolitanSpecialFacultyByCanon436p2 m) :
    m.particularLawDefinesSpecialPower m.particularLaw m.specialMatter
      m.metropolitan.archdiocese m.metropolitan.scope.province m.metropolitan.scope.assessedAt := h.2.1


structure EcclesiasticalRegion where
  supremeAuthorityErectsProvince : Prop
  bishopsHeardBeforeChange : Prop
  provinceHasJuridicPersonalityByLaw : Prop
  conferenceLegitimatelyErected : Prop
  conferenceHasJuridicPersonalityByLaw : Prop
  diocesanBishopInTerritory : Prop
  coadjutorBishopInTerritory : Prop
  auxiliaryBishopInTerritory : Prop
  otherTitularBishopInTerritory : Prop
  apostolicLegate : Prop
  titularBishopMemberByLaw : Prop
  legateMemberByLaw : Prop
  conferenceStatutesReviewedByHolySee : Prop

def ConferencePersonalityByCanon449p2 (c : EcclesiasticalRegion) : Prop :=
  c.conferenceLegitimatelyErected → c.conferenceHasJuridicPersonalityByLaw

def ConferenceMemberStatusByCanon450 (c : EcclesiasticalRegion) : Prop :=
  (c.diocesanBishopInTerritory ∨ c.coadjutorBishopInTerritory ∨ c.auxiliaryBishopInTerritory) →
    ¬ c.otherTitularBishopInTerritory ∨ c.titularBishopMemberByLaw

def ConferenceStatutesByCanon451 (c : EcclesiasticalRegion) : Prop :=
  c.conferenceStatutesReviewedByHolySee

theorem legitimate_conference_erection_confers_personality_by_law
    (c : EcclesiasticalRegion) (h : ConferencePersonalityByCanon449p2 c)
    (erected : c.conferenceLegitimatelyErected) : c.conferenceHasJuridicPersonalityByLaw :=
  h erected

structure ConferenceDecree where
  universalLawPrescribesCompetence : Prop
  specialSeeMandate : Prop
  plenaryMeeting : Prop
  atLeastTwoThirdsApproval : Prop
  holySeeRecognition : Prop
  promulgatedAsStatutesProvide : Prop
  takesEffectAsStatutesProvide : Prop
  generalDecreeValidlyEnacted : Prop
  seeConsultedOnInternationalProgram : Prop
  universalOrSpecialConferenceCompetenceGranted : Prop
  diocesanBishopCompetenceRemains : Prop
  conferenceActsInNameOfAllBishops : Prop
  everyDiocesanBishopConsents : Prop
  generalDecreeHasForceOfLaw : Prop

def DecreeCompetenceByCanon455p1 (c : ConferenceDecree) : Prop :=
  c.universalLawPrescribesCompetence ∨ c.specialSeeMandate

def DecreeValidityByCanon455p2 (c : ConferenceDecree) : Prop :=
  c.generalDecreeValidlyEnacted → And c.plenaryMeeting c.atLeastTwoThirdsApproval

def DecreeForceByCanon455p2 (c : ConferenceDecree) : Prop :=
  c.generalDecreeHasForceOfLaw →
    And c.generalDecreeValidlyEnacted (And c.holySeeRecognition c.promulgatedAsStatutesProvide)

def DecreeEffectByCanon455p3 (c : ConferenceDecree) : Prop :=
  c.generalDecreeValidlyEnacted →
    (c.promulgatedAsStatutesProvide ∧ c.takesEffectAsStatutesProvide)

def DecreeEffectByCanon455p4 (c : ConferenceDecree) : Prop :=
  Not c.universalOrSpecialConferenceCompetenceGranted ->
    And c.diocesanBishopCompetenceRemains
      (c.conferenceActsInNameOfAllBishops -> c.everyDiocesanBishopConsents)

def InternationalProgramByCanon459p2 (c : ConferenceDecree) : Prop :=
  c.seeConsultedOnInternationalProgram

theorem conference_general_decrees_need_universal_authorization_or_special_mandate
    (c : ConferenceDecree) (h : DecreeCompetenceByCanon455p1 c) :
    c.universalLawPrescribesCompetence ∨ c.specialSeeMandate := h

theorem conference_general_decree_valid_adoption_requires_plenary_two_thirds_vote
    (c : ConferenceDecree) (h : DecreeValidityByCanon455p2 c)
    (validlyEnacted : c.generalDecreeValidlyEnacted) :
    And c.plenaryMeeting c.atLeastTwoThirdsApproval := h validlyEnacted

theorem canon455p2_force_requires_valid_vote_recognition_and_promulgation
    (c : ConferenceDecree) (h : DecreeForceByCanon455p2 c)
    (force : c.generalDecreeHasForceOfLaw) :
    And c.generalDecreeValidlyEnacted (And c.holySeeRecognition c.promulgatedAsStatutesProvide) :=
  h force

theorem canon455p2_missing_recognition_blocks_force
    (c : ConferenceDecree) (h : DecreeForceByCanon455p2 c)
    (missing : Not c.holySeeRecognition) : Not c.generalDecreeHasForceOfLaw := by
  intro force
  exact missing (h force).2.1

theorem canon455p2_missing_promulgation_blocks_force
    (c : ConferenceDecree) (h : DecreeForceByCanon455p2 c)
    (missing : Not c.promulgatedAsStatutesProvide) : Not c.generalDecreeHasForceOfLaw := by
  intro force
  exact missing (h force).2.2

theorem canon455p3_conference_determines_decree_promulgation_and_effective_time
    (c : ConferenceDecree) (h : DecreeEffectByCanon455p3 c)
    (valid : c.generalDecreeValidlyEnacted) :
    And c.promulgatedAsStatutesProvide c.takesEffectAsStatutesProvide := h valid

theorem canon455p4_without_delegated_competence_bishops_retain_power_and_unanimity_is_needed
    (c : ConferenceDecree) (h : DecreeEffectByCanon455p4 c)
    (noGrant : Not c.universalOrSpecialConferenceCompetenceGranted) :
    And c.diocesanBishopCompetenceRemains
      (c.conferenceActsInNameOfAllBishops -> c.everyDiocesanBishopConsents) := h noGrant

theorem international_conference_program_hears_apostolic_see
    (c : ConferenceDecree) (h : InternationalProgramByCanon459p2 c) : c.seeConsultedOnInternationalProgram := h

structure DiocesanSynod where
  diocesanBishop : Prop
  bishopConvokes : Prop
  temporaryGovernorConvokes : Prop
  bishopPresides : Prop
  delegatedVicarPresides : Prop
  membersDiscussQuestions : Prop
  bishopAloneLegislates : Prop
  membersHaveConsultativeVote : Prop
  synodDeclarationsOrDecrees : Prop
  transmittedToMetropolitanAndConference : Prop
  seeVacantOrImpeded : Prop
  synodInterruptedByLaw : Prop

def SynodConvocationByCanon462p1 (c : DiocesanSynod) : Prop :=
  c.bishopConvokes ∧ ¬ c.temporaryGovernorConvokes

def SynodDiscussionByCanon465 (c : DiocesanSynod) : Prop :=
  c.membersDiscussQuestions

def SynodLegislatorByCanon466 (c : DiocesanSynod) : Prop :=
  c.bishopAloneLegislates ∧ c.membersHaveConsultativeVote

def SynodTransmissionByCanon467 (c : DiocesanSynod) : Prop :=
  c.synodDeclarationsOrDecrees → c.transmittedToMetropolitanAndConference

def SynodInterruptionByCanon468p2 (c : DiocesanSynod) : Prop :=
  c.seeVacantOrImpeded → c.synodInterruptedByLaw

theorem temporary_governor_cannot_convocate_diocesan_synod
    (c : DiocesanSynod) (h : SynodConvocationByCanon462p1 c) :
    c.bishopConvokes ∧ ¬ c.temporaryGovernorConvokes := h

theorem diocesan_synod_members_consult_but_bishop_alone_legislates
    (c : DiocesanSynod) (h : SynodLegislatorByCanon466 c) :
    c.bishopAloneLegislates ∧ c.membersHaveConsultativeVote := h

theorem synodal_texts_are_sent_to_metropolitan_and_conference
    (c : DiocesanSynod) (h : SynodTransmissionByCanon467 c)
    (texts : c.synodDeclarationsOrDecrees) : c.transmittedToMetropolitanAndConference := h texts

theorem vacancy_or_impediment_interrupts_diocesan_synod
    (c : DiocesanSynod) (h : SynodInterruptionByCanon468p2 c)
    (event : c.seeVacantOrImpeded) : c.synodInterruptedByLaw := h event

structure DiocesanCuria where
  assistsBishopInDiocesanGovernance : Prop
  bishopAppointsOfficeholders : Prop
  officeholderPromisesFaithfulService : Prop
  officeholderObservesSecrecy : Prop
  juridicEffectAct : Prop
  ordinarySignature : Prop
  notificationRequired : Prop
  properlyNotified : Prop
  actHasJuridicEffect : Prop

def CuriaPurposeByCanon469 (c : DiocesanCuria) : Prop := c.assistsBishopInDiocesanGovernance

def CuriaAppointmentByCanon470 (c : DiocesanCuria) : Prop := c.bishopAppointsOfficeholders

def CuriaOfficeDutyByCanon471 (c : DiocesanCuria) : Prop :=
  c.officeholderPromisesFaithfulService ∧ c.officeholderObservesSecrecy

def CuriaActValidityByCanon474 (c : DiocesanCuria) : Prop :=
  (c.juridicEffectAct ∧ c.ordinarySignature ∧ c.properlyNotified) → c.actHasJuridicEffect

theorem juridic_effect_curia_act_requires_signature_and_notification
    (c : DiocesanCuria) (h : CuriaActValidityByCanon474 c)
    (act : c.juridicEffectAct) (signed : c.ordinarySignature) (notified : c.properlyNotified) :
    c.actHasJuridicEffect := h ⟨act, signed, notified⟩

structure DiocesanVicar where
  appointed : Prop
  freelyAppointedByBishop : Prop
  freelyRemovableByBishop : Prop
  priest : Prop
  ageAtLeastThirty : Prop
  canonicalOrTheologicalQualification : Prop
  goodReputation : Prop
  notRelatedToBishopWithinFourthDegree : Prop
  ordinaryExecutivePower : Prop
  wholeDiocese : Prop
  properPartOfDiocese : Prop
  determinedByBishop : Prop
  specialSubjectMatter : Prop
  bishopCoordinatesVicars : Prop
  importantAffairsReported : Prop
  mandateExpired : Prop
  resignationEffective : Prop
  removalNotifiedToVicar : Prop
  episcopalSeeVacant : Prop
  canon406Or409VacancyExceptionApplies : Prop
  diocesanBishopFunctionSuspended : Prop
  vicarPowerSuspended : Prop
  powerCeased : Prop

def VicarGeneralPowerByCanon475 (c : DiocesanVicar) : Prop :=
  c.appointed → (c.ordinaryExecutivePower ∧ c.wholeDiocese)

def EpiscopalVicarScopeByCanon476 (c : DiocesanVicar) : Prop :=
  c.appointed → (c.properPartOfDiocese ∧ c.determinedByBishop ∧ c.specialSubjectMatter)

def VicarReportingByCanon480 (c : DiocesanVicar) : Prop :=
  c.importantAffairsReported

def VicarQualificationByCanon478p1 (c : DiocesanVicar) : Prop :=
  c.priest ∧ c.ageAtLeastThirty ∧ c.canonicalOrTheologicalQualification ∧
    c.goodReputation ∧ c.notRelatedToBishopWithinFourthDegree

def VicarAppointmentByCanon477p1 (c : DiocesanVicar) : Prop :=
  c.freelyAppointedByBishop ∧ c.freelyRemovableByBishop

def VicarCessationByCanon481p1 (c : DiocesanVicar) : Prop :=
  (c.mandateExpired ∨ c.resignationEffective ∨ c.removalNotifiedToVicar ∨
    (c.episcopalSeeVacant ∧ ¬ c.canon406Or409VacancyExceptionApplies)) → c.powerCeased

def VicarSuspensionByCanon481p2 (c : DiocesanVicar) : Prop :=
  c.diocesanBishopFunctionSuspended → c.vicarPowerSuspended

theorem vicar_general_has_ordinary_executive_power_over_whole_diocese
    (c : DiocesanVicar) (h : VicarGeneralPowerByCanon475 c) (appointed : c.appointed) :
    c.ordinaryExecutivePower ∧ c.wholeDiocese := h appointed

theorem episcopal_vicar_scope_is_bishop_determined_part_or_subject
    (c : DiocesanVicar) (h : EpiscopalVicarScopeByCanon476 c) (appointed : c.appointed) :
    c.properPartOfDiocese ∧ c.determinedByBishop ∧ c.specialSubjectMatter := h appointed

theorem vicar_power_ends_with_expiry_removal_or_resignation
    (c : DiocesanVicar) (h : VicarCessationByCanon481p1 c)
    (ending : c.mandateExpired ∨ c.resignationEffective ∨ c.removalNotifiedToVicar ∨
      (c.episcopalSeeVacant ∧ ¬ c.canon406Or409VacancyExceptionApplies)) : c.powerCeased := h ending

theorem canon481p1_canon406409_exception_blocks_vacancy_trigger
    (c : DiocesanVicar)
    (exception : c.canon406Or409VacancyExceptionApplies) :
    ¬ (c.episcopalSeeVacant ∧ ¬ c.canon406Or409VacancyExceptionApplies) := by
  exact fun h => h.2 exception

theorem vicar_qualification_requires_priesthood_age_learning_and_reputation
    (c : DiocesanVicar) (h : VicarQualificationByCanon478p1 c) :
    c.priest ∧ c.ageAtLeastThirty ∧ c.canonicalOrTheologicalQualification ∧
      c.goodReputation ∧ c.notRelatedToBishopWithinFourthDegree := h

theorem diocesan_bishop_may_appoint_and_remove_vicar
    (c : DiocesanVicar) (h : VicarAppointmentByCanon477p1 c) :
    c.freelyAppointedByBishop ∧ c.freelyRemovableByBishop := h

theorem vicar_power_suspends_with_bishops_function
    (c : DiocesanVicar) (h : VicarSuspensionByCanon481p2 c)
    (suspended : c.diocesanBishopFunctionSuspended) : c.vicarPowerSuspended := h suspended

structure DiocesanSynodParticipation where
  circumstancesSuggestSynod : Prop
  bishopJudgesSynodOpportune : Prop
  synodCelebrated : Prop
  bishopCaresForSeveralDioceses : Prop
  bishopConvenesOneSynodForAll : Prop
  bishopDelegatesPresidency : Prop
  mandatoryMember : Prop
  justImpediment : Prop
  memberAttends : Prop
  impededMemberSendsProxy : Prop
  synodQuestionsDiscussedFreely : Prop
  bishopSuspendsOrDissolves : Prop
  prudentJudgment : Prop
  seeVacantOrImpeded : Prop
  synodInterruptedByLaw : Prop

def SynodCelebrationByCanon461p1 (s : DiocesanSynodParticipation) : Prop :=
  (s.circumstancesSuggestSynod ∧ s.bishopJudgesSynodOpportune) → s.synodCelebrated

def OneSynodAcrossDiocesesByCanon461p2 (s : DiocesanSynodParticipation) : Prop :=
  (s.bishopCaresForSeveralDioceses ∧ s.bishopConvenesOneSynodForAll)

def SynodMandatoryAttendanceByCanon463 (s : DiocesanSynodParticipation) : Prop :=
  (s.mandatoryMember ∧ ¬ s.justImpediment) → s.memberAttends

def SynodNoProxyByCanon464 (s : DiocesanSynodParticipation) : Prop :=
  (s.justImpediment ∧ s.impededMemberSendsProxy) → False

def SynodFreeDiscussionByCanon465 (s : DiocesanSynodParticipation) : Prop :=
  s.synodQuestionsDiscussedFreely

def SynodSuspensionByCanon468 (s : DiocesanSynodParticipation) : Prop :=
  (s.bishopSuspendsOrDissolves ∧ s.prudentJudgment) ∨
    (s.seeVacantOrImpeded ∧ s.synodInterruptedByLaw)

theorem bishop_convokes_synod_when_pastoral_circumstances_suggest
    (s : DiocesanSynodParticipation) (h : SynodCelebrationByCanon461p1 s)
    (circumstances : s.circumstancesSuggestSynod) (judgment : s.bishopJudgesSynodOpportune) :
    s.synodCelebrated := h ⟨circumstances, judgment⟩

theorem mandatory_synod_member_attends_unless_legitimately_impeded
    (s : DiocesanSynodParticipation) (h : SynodMandatoryAttendanceByCanon463 s)
    (member : s.mandatoryMember) (noImpediment : ¬ s.justImpediment) : s.memberAttends :=
  h ⟨member, noImpediment⟩

theorem impeded_synod_member_cannot_send_proxy
    (s : DiocesanSynodParticipation) (h : SynodNoProxyByCanon464 s)
    (impeded : s.justImpediment) : ¬ s.impededMemberSendsProxy := by
  intro proxy
  exact h ⟨impeded, proxy⟩

theorem synod_members_have_free_discussion_of_questions
    (s : DiocesanSynodParticipation) (h : SynodFreeDiscussionByCanon465 s) :
    s.synodQuestionsDiscussedFreely := h

structure MetropolitanAuthority where
  suffraganDiocese : Prop
  safeguardsFaithAndDiscipline : Prop
  reportsAbusesToRomanPontiff : Prop
  apostolicSeeApprovedCauseForVisitation : Prop
  suffraganNeglectedVisitation : Prop
  metropolitanConductsVisitation : Prop
  seeOfSuffraganVacant : Prop
  metropolitanDesignatesAdministrator : Prop
  administratorAppointmentCaseUnderCanon421p2Or425p3 : Prop
  apostolicSeeGrantsSpecialAuthority : Prop
  specialAuthorityDefined : Prop
  metropolitanHasOtherGovernancePower : Prop
  sacredFunctionsPerformed : Prop
  palliumReceived : Prop
  palliumUsedWithinProvince : Prop
  transferredToNewMetropolitanSee : Prop
  newPalliumReceived : Prop
  patriarchalOrPrimateTitle : Prop
  governancePowerFromTitle : Prop

def NoOtherSuffraganGovernanceByCanon436p3 (m : MetropolitanAuthority) : Prop :=
  ¬ m.metropolitanHasOtherGovernancePower

def PalliumByCanon437p2 (m : MetropolitanAuthority) : Prop :=
  m.palliumReceived → m.palliumUsedWithinProvince

def HonorificTitleByCanon438 (m : MetropolitanAuthority) : Prop :=
  m.patriarchalOrPrimateTitle → ¬ m.governancePowerFromTitle

theorem metropolitan_has_no_unspecified_governance_over_suffragan_dioceses
    (m : MetropolitanAuthority) (h : NoOtherSuffraganGovernanceByCanon436p3 m) :
    ¬ m.metropolitanHasOtherGovernancePower := h

theorem patriarchal_or_primate_title_alone_does_not_grant_governance
    (m : MetropolitanAuthority) (h : HonorificTitleByCanon438 m)
    (title : m.patriarchalOrPrimateTitle) : ¬ m.governancePowerFromTitle := h title

structure ParticularCouncilProcedure where
  conferenceDecidesPlenaryCouncilNeeded : Prop
  plenaryCouncilCelebrated : Prop
  metropolitanDecidesProvincialCouncilNeeded : Prop
  provincialCouncilCelebrated : Prop
  metropolitanSeeVacant : Prop
  provincialCouncilConvoked : Prop
  conferenceConvenesPlenary : Prop
  apostolicSeeApprovesPresident : Prop
  metropolitanHasMajoritySuffraganConsent : Prop
  metropolitanConvokesProvincial : Prop
  councilAttendsWithoutImpediment : Prop
  impededVoterSendsProxy : Prop
  presidentSendsActsToApostolicSee : Prop
  councilProvidesPastoralNeedsInTerritory : Prop
  councilExercisesGovernancePower : Prop
  councilExercisesLegislativePower : Prop
  councilSubjectToUniversalLaw : Prop
  councilDecidesMattersForFaithGrowth : Prop
  councilDecidesCommonPastoralAction : Prop
  councilAddressesMorals : Prop
  councilAddressesCommonEcclesiasticalDiscipline : Prop

def PlenaryCouncilByCanon439 (c : ParticularCouncilProcedure) : Prop :=
  c.conferenceDecidesPlenaryCouncilNeeded → c.plenaryCouncilCelebrated

def ProvincialCouncilByCanon440p1 (c : ParticularCouncilProcedure) : Prop :=
  c.metropolitanDecidesProvincialCouncilNeeded → c.provincialCouncilCelebrated

def VacancyBarsCouncilByCanon440p2 (c : ParticularCouncilProcedure) : Prop :=
  c.metropolitanSeeVacant → ¬ c.provincialCouncilConvoked

def PlenaryConvocationByCanon441 (c : ParticularCouncilProcedure) : Prop :=
  c.conferenceConvenesPlenary ∧ c.apostolicSeeApprovesPresident

def ProvincialConvocationByCanon442p1 (c : ParticularCouncilProcedure) : Prop :=
  (c.metropolitanHasMajoritySuffraganConsent) → c.metropolitanConvokesProvincial

def CouncilNoProxyByCanon444p2 (c : ParticularCouncilProcedure) : Prop :=
  (¬ c.councilAttendsWithoutImpediment ∧ c.impededVoterSendsProxy) → False

def ParticularCouncilPurposeByCanon445 (c : ParticularCouncilProcedure) : Prop :=
  c.councilProvidesPastoralNeedsInTerritory /\ c.councilExercisesGovernancePower /\
    c.councilExercisesLegislativePower /\ c.councilSubjectToUniversalLaw /\
    c.councilDecidesMattersForFaithGrowth /\ c.councilDecidesCommonPastoralAction /\
    c.councilAddressesMorals /\ c.councilAddressesCommonEcclesiasticalDiscipline

def ParticularCouncilActsSentByCanon446 (c : ParticularCouncilProcedure) : Prop :=
  c.presidentSendsActsToApostolicSee

theorem vacant_metropolitan_see_bars_provincial_council_convocation
    (c : ParticularCouncilProcedure) (h : VacancyBarsCouncilByCanon440p2 c)
    (vacant : c.metropolitanSeeVacant) : ¬ c.provincialCouncilConvoked := h vacant

theorem provincial_council_convocation_requires_majority_suffragan_consent
    (c : ParticularCouncilProcedure) (h : ProvincialConvocationByCanon442p1 c)
    (consent : c.metropolitanHasMajoritySuffraganConsent) : c.metropolitanConvokesProvincial := h consent

theorem particular_council_addresses_pastoral_needs
    (c : ParticularCouncilProcedure) (h : ParticularCouncilPurposeByCanon445 c) :
    c.councilProvidesPastoralNeedsInTerritory /\ c.councilExercisesGovernancePower /\
      c.councilExercisesLegislativePower /\ c.councilSubjectToUniversalLaw /\
      c.councilDecidesMattersForFaithGrowth /\ c.councilDecidesCommonPastoralAction /\
      c.councilAddressesMorals /\ c.councilAddressesCommonEcclesiasticalDiscipline := h

structure ConferenceOperations where
  diocesanBishopMember : Prop
  equivalentOrdinaryMember : Prop
  coadjutorBishopMember : Prop
  auxiliaryBishopMember : Prop
  titularBishopMemberBySpecialStatute : Prop
  apostolicLegateMemberBySpecialStatute : Prop
  otherTitularBishop : Prop
  otherTitularMemberBySpecialStatute : Prop
  diocesanAndCoadjutorDeliberativeVote : Prop
  auxiliaryVoteDefinedByStatutes : Prop
  conferenceStatutesReviewedByApostolicSee : Prop
  plenarySessionHeldAnnually : Prop
  conferenceActsReportedToApostolicSee : Prop
  permanentCouncilPreparesAgenda : Prop
  secretariatSendsDocumentsToNeighborConference : Prop
  relationsWithNeighborConferencesFostered : Prop
  conferenceInternationalProgram : Prop
  ApostolicSeeHeardOnInternationalProgram : Prop

/- Membership by law, special participation, and voting status are distinct.
   The source's special-function condition is represented explicitly so that
   a merely titular bishop is not automatically treated as a conference
   member. -/
structure ConferenceMembershipFacts where
  inTerritory : Prop
  diocesanBishop : Prop
  equivalentOrdinary : Prop
  coadjutorBishop : Prop
  auxiliaryBishop : Prop
  titularBishop : Prop
  specialFunctionEntrustedBySeeOrConference : Prop
  otherTitularBishop : Prop
  romanPontiffLegate : Prop
  ordinaryOfAnotherRite : Prop
  invitedByConference : Prop
  statutesGiveDifferentVote : Prop

def IpsoIureConferenceMemberByCanon450p1 (f : ConferenceMembershipFacts) : Prop :=
  f.inTerritory ∧
    (f.diocesanBishop ∨ f.equivalentOrdinary ∨ f.coadjutorBishop ∨ f.auxiliaryBishop ∨
      (f.titularBishop ∧ f.specialFunctionEntrustedBySeeOrConference))

def NotIpsoIureMemberByCanon450p2 (f : ConferenceMembershipFacts) : Prop :=
  f.otherTitularBishop ∨ f.romanPontiffLegate

def OtherRiteInviteeVoteByCanon450p1 (f : ConferenceMembershipFacts) : Prop :=
  f.ordinaryOfAnotherRite ∧ f.invitedByConference ∧ ¬ f.statutesGiveDifferentVote

def StatuteDefinedOtherRiteVoteByCanon450p1 (f : ConferenceMembershipFacts) : Prop :=
  f.ordinaryOfAnotherRite ∧ f.invitedByConference ∧ f.statutesGiveDifferentVote

theorem territorial_diocesan_or_equivalent_status_yields_membership_by_law
    (f : ConferenceMembershipFacts) (territory : f.inTerritory)
    (status : f.diocesanBishop ∨ f.equivalentOrdinary) :
    IpsoIureConferenceMemberByCanon450p1 f := by
  rcases status with diocesan | equivalent
  · exact ⟨territory, Or.inl diocesan⟩
  · exact ⟨territory, Or.inr (Or.inl equivalent)⟩

theorem special_function_is_required_for_other_titular_membership
    (f : ConferenceMembershipFacts) (h : IpsoIureConferenceMemberByCanon450p1 f)
    (noOrdinaryStatus : ¬ (f.diocesanBishop ∨ f.equivalentOrdinary ∨ f.coadjutorBishop ∨ f.auxiliaryBishop)) :
    f.specialFunctionEntrustedBySeeOrConference := by
  rcases h with ⟨_, cases⟩
  rcases cases with d | e | c | a | ⟨t, task⟩
  · exact False.elim (noOrdinaryStatus (Or.inl d))
  · exact False.elim (noOrdinaryStatus (Or.inr (Or.inl e)))
  · exact False.elim (noOrdinaryStatus (Or.inr (Or.inr (Or.inl c))))
  · exact False.elim (noOrdinaryStatus (Or.inr (Or.inr (Or.inr a))))
  · exact task

theorem invited_other_rite_ordinary_has_consultative_vote_unless_statutes_provide
    (f : ConferenceMembershipFacts) (h : OtherRiteInviteeVoteByCanon450p1 f) :
    f.ordinaryOfAnotherRite ∧ f.invitedByConference ∧ ¬ f.statutesGiveDifferentVote := h

theorem other_titular_or_legate_is_not_member_by_law
    (f : ConferenceMembershipFacts) (h : NotIpsoIureMemberByCanon450p2 f) :
    f.otherTitularBishop ∨ f.romanPontiffLegate := h

structure ConferenceVoteFacts where
  diocesanOrEquivalent : Prop
  coadjutor : Prop
  auxiliaryOrOtherTitularMember : Prop
  statutesAssignVote : Prop
  draftingOrChangingStatutes : Prop

def DeliberativeVoteByCanon454p1 (v : ConferenceVoteFacts) : Prop :=
  v.diocesanOrEquivalent ∨ v.coadjutor

theorem canon454p1_auxiliary_without_listed_status_has_no_automatic_vote
    (v : ConferenceVoteFacts) (auxiliary : v.auxiliaryOrOtherTitularMember)
    (noListedStatus : ¬ (v.diocesanOrEquivalent ∨ v.coadjutor)) :
    v.auxiliaryOrOtherTitularMember ∧ ¬ DeliberativeVoteByCanon454p1 v :=
  ⟨auxiliary, noListedStatus⟩

def StatuteVoteByCanon454p2 (v : ConferenceVoteFacts) : Prop :=
  (v.draftingOrChangingStatutes → (v.diocesanOrEquivalent ∨ v.coadjutor)) ∧
    (¬ v.draftingOrChangingStatutes →
      ((v.auxiliaryOrOtherTitularMember → v.statutesAssignVote) ∧
        (v.diocesanOrEquivalent ∨ v.coadjutor)))

theorem auxiliary_or_titular_member_does_not_gain_statute_deliberative_vote
    (v : ConferenceVoteFacts) (h : StatuteVoteByCanon454p2 v)
    (statuteWork : v.draftingOrChangingStatutes) :
    v.diocesanOrEquivalent ∨ v.coadjutor := by
  exact h.1 statuteWork

structure ConferenceMeetingFacts where
  plenaryMeetingHeld : Prop
  annualMinimumMet : Prop
  particularCircumstancesRequireAdditionalMeeting : Prop
  statutesGovernMeeting : Prop

def MeetingFrequencyByCanon453 (m : ConferenceMeetingFacts) : Prop :=
  m.annualMinimumMet ∧ (m.particularCircumstancesRequireAdditionalMeeting → m.plenaryMeetingHeld) ∧
    m.statutesGovernMeeting

theorem annual_plenary_minimum_and_statutory_procedure
    (m : ConferenceMeetingFacts) (h : MeetingFrequencyByCanon453 m) :
    m.annualMinimumMet ∧ m.statutesGovernMeeting := ⟨h.1, h.2.2⟩

structure ConferenceStatuteFacts where
  conferencePreparesOwnStatutes : Prop
  apostolicSeeReview : Prop
  plenaryMeetingOrganizationSpecified : Prop
  permanentCouncilProvided : Prop
  generalSecretariatProvided : Prop
  additionalOfficeOrCommissionProvided : Prop
  conferenceJudgesAdditionalOfficeEffective : Prop

def StatuteArchitectureByCanon451 (s : ConferenceStatuteFacts) : Prop :=
  s.conferencePreparesOwnStatutes ∧ s.apostolicSeeReview ∧
    s.plenaryMeetingOrganizationSpecified ∧ s.permanentCouncilProvided ∧
    s.generalSecretariatProvided ∧
    (s.additionalOfficeOrCommissionProvided → s.conferenceJudgesAdditionalOfficeEffective)

theorem canon451_reviewed_statutes_provide_the_required_conference_organs
    (s : ConferenceStatuteFacts) (h : StatuteArchitectureByCanon451 s) :
    s.apostolicSeeReview ∧ s.plenaryMeetingOrganizationSpecified ∧
      s.permanentCouncilProvided ∧ s.generalSecretariatProvided :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

structure ConferenceReportingFacts where
  plenarySessionEnded : Prop
  presidentSendsActsReport : Prop
  presidentSendsDecrees : Prop
  apostolicSeeCanReviewDecrees : Prop

def ReportingAfterPlenaryByCanon456 (r : ConferenceReportingFacts) : Prop :=
  r.plenarySessionEnded →
    (r.presidentSendsActsReport ∧ r.presidentSendsDecrees ∧ r.apostolicSeeCanReviewDecrees)

theorem completed_plenary_triggers_report_and_decree_transmission
    (r : ConferenceReportingFacts) (h : ReportingAfterPlenaryByCanon456 r)
    (ended : r.plenarySessionEnded) :
    r.presidentSendsActsReport ∧ r.presidentSendsDecrees ∧ r.apostolicSeeCanReviewDecrees :=
  h ended

structure PermanentCouncilFunctions where
  plenaryAgendaPrepared : Prop
  plenaryDecisionsProperlyExecuted : Prop
  furtherStatutoryBusinessAssigned : Prop

def PermanentCouncilDutyByCanon457 (p : PermanentCouncilFunctions) : Prop :=
  p.plenaryAgendaPrepared ∧ p.plenaryDecisionsProperlyExecuted

theorem permanent_council_prepares_agenda_and_executes_plenary_decisions
    (p : PermanentCouncilFunctions) (h : PermanentCouncilDutyByCanon457 p) :
    p.plenaryAgendaPrepared ∧ p.plenaryDecisionsProperlyExecuted := h

structure ConferenceSecretariatFunctions where
  plenaryActsAndDecreesRecorded : Prop
  permanentCouncilActsRecorded : Prop
  recordsCommunicatedToAllMembers : Prop
  presidentOrCouncilAssignsAdditionalActs : Prop
  assignedActsRecorded : Prop
  plenaryOrCouncilTransmitsNeighborDocuments : Prop
  neighborDocumentsCommunicated : Prop

def SecretariatRecordsByCanon458i1 (s : ConferenceSecretariatFunctions) : Prop :=
  s.plenaryActsAndDecreesRecorded ∧ s.permanentCouncilActsRecorded ∧
    s.recordsCommunicatedToAllMembers ∧
    (s.presidentOrCouncilAssignsAdditionalActs → s.assignedActsRecorded)

def SecretariatNeighborTransmissionByCanon458i2 (s : ConferenceSecretariatFunctions) : Prop :=
  s.plenaryOrCouncilTransmitsNeighborDocuments → s.neighborDocumentsCommunicated

theorem entrusted_secretariat_records_are_circulated
    (s : ConferenceSecretariatFunctions) (h : SecretariatRecordsByCanon458i1 s)
    (assigned : s.presidentOrCouncilAssignsAdditionalActs) :
    s.plenaryActsAndDecreesRecorded ∧ s.permanentCouncilActsRecorded ∧
      s.recordsCommunicatedToAllMembers ∧ s.assignedActsRecorded :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 assigned⟩

theorem adopted_neighbor_documents_are_communicated
    (s : ConferenceSecretariatFunctions) (h : SecretariatNeighborTransmissionByCanon458i2 s)
    (adopted : s.plenaryOrCouncilTransmitsNeighborDocuments) :
    s.neighborDocumentsCommunicated := h adopted

def ConferenceMembershipByCanon450p1 (c : ConferenceOperations) : Prop :=
  c.diocesanBishopMember ∧ c.equivalentOrdinaryMember ∧ c.coadjutorBishopMember

def SpecialConferenceMembershipByCanon450p2 (c : ConferenceOperations) : Prop :=
  (c.otherTitularBishop ∧ c.otherTitularMemberBySpecialStatute) ∧
    (c.titularBishopMemberBySpecialStatute ∨ ¬ c.apostolicLegateMemberBySpecialStatute)

def DeliberativeConferenceVoteByCanon454p1 (c : ConferenceOperations) : Prop :=
  c.diocesanAndCoadjutorDeliberativeVote

def AuxiliaryVoteByCanon454p2 (c : ConferenceOperations) : Prop :=
  c.auxiliaryVoteDefinedByStatutes

def ConferenceStatuteReviewByCanon451 (c : ConferenceOperations) : Prop :=
  c.conferenceStatutesReviewedByApostolicSee

def AnnualConferenceMeetingByCanon453 (c : ConferenceOperations) : Prop :=
  c.plenarySessionHeldAnnually

def ConferenceReportByCanon456 (c : ConferenceOperations) : Prop :=
  c.conferenceActsReportedToApostolicSee

def PermanentCouncilAgendaByCanon457 (c : ConferenceOperations) : Prop :=
  c.permanentCouncilPreparesAgenda

def NeighborConferenceCommunicationByCanon458i2 (c : ConferenceOperations) : Prop :=
  c.secretariatSendsDocumentsToNeighborConference

def NeighborRelationsByCanon459p1 (c : ConferenceOperations) : Prop :=
  c.relationsWithNeighborConferencesFostered

def InternationalConferenceConsultationByCanon459p2 (c : ConferenceOperations) : Prop :=
  c.conferenceInternationalProgram → c.ApostolicSeeHeardOnInternationalProgram

theorem conference_membership_includes_diocesan_equivalent_and_coadjutor_ordinaries
    (c : ConferenceOperations) (h : ConferenceMembershipByCanon450p1 c) :
    c.diocesanBishopMember ∧ c.equivalentOrdinaryMember ∧ c.coadjutorBishopMember := h

theorem diocesan_and_coadjutor_bishops_have_deliberative_vote
    (c : ConferenceOperations) (h : DeliberativeConferenceVoteByCanon454p1 c) :
    c.diocesanAndCoadjutorDeliberativeVote := h

theorem plenary_meetings_are_held_at_least_annually
    (c : ConferenceOperations) (h : AnnualConferenceMeetingByCanon453 c) :
    c.plenarySessionHeldAnnually := h



/-- Competence and territorial organization of provinces, regions, and metropolitans. -/
structure ProvinceAndMetropolitan where
  neighboringParticularChurches : Prop
  commonPastoralActionPromoted : Prop
  diocesanRelationsFostered : Prop
  provinceTerritoryDefined : Prop
  exemptDiocese : Prop
  exemptionAsGeneralRuleEnded : Prop
  churchesWithinProvinceTerritory : Prop
  churchesAssignedToProvince : Prop
  provincialCouncilAuthorityByLaw : Prop
  metropolitanAuthorityByLaw : Prop
  neighboringProvinces : Prop
  conferenceProposesRegionalUnion : Prop
  apostolicSeeApprovesRegionalUnion : Prop
  regionalUnionUseful : Prop
  provincesUnitedInRegion : Prop
  regionErectedJuridicPerson : Prop
  regionalMeetingFostersCooperation : Prop
  regionalMeetingHasConferencePowers : Prop
  seeSpecificallyGrantedRegionalPower : Prop
  metropolitanIsArchbishopOfOwnDiocese : Prop
  seeDeterminedOrApprovedByPontiff : Prop
  metropolitanOfficeAttachedToSee : Prop
  metropolitanNotifiesSeeOfAbuse : Prop
  metropolitanFunctionInSuffraganChurch : Prop
  diocesanBishopConsents : Prop
  administratorAppointmentCaseUnder421or425 : Prop
  metropolitanDesignatesAdministrator : Prop
  administratorAppointmentCaseUnderCanon421p2Or425p3 : Prop
  apostolicSeeConfersSpecialMetropolitanFunction : Prop
  circumstancesDemandSpecialPower : Prop
  specialPowerDeterminedByParticularLaw : Prop
  palliumRequestedWithinThreeMonths : Prop
  consecrationOrProvisionStartsDeadline : Prop
  metropolitanRequestsPersonallyOrByProxy : Prop
  palliumSignifiesProvincialPowerInCommunion : Prop
  liturgicalNormsObserved : Prop
  palliumUsedWithinProvince : Prop
  palliumUsedOutsideProvince : Prop
  diocesanBishopAssentsOutsideUse : Prop
  transferToDifferentMetropolitanSee : Prop
  newPalliumNeeded : Prop

def PalliumRequestByCanon437p1 (p : ProvinceAndMetropolitan) : Prop :=
  (p.consecrationOrProvisionStartsDeadline -> p.palliumRequestedWithinThreeMonths) ->
    (p.metropolitanRequestsPersonallyOrByProxy -> p.palliumSignifiesProvincialPowerInCommunion)

def PalliumTerritoryByCanon437p2 (p : ProvinceAndMetropolitan) : Prop :=
  And p.liturgicalNormsObserved (And p.palliumUsedWithinProvince
    (p.palliumUsedOutsideProvince -> Not p.diocesanBishopAssentsOutsideUse))

def NewPalliumByCanon437p3 (p : ProvinceAndMetropolitan) : Prop :=
  p.transferToDifferentMetropolitanSee -> p.newPalliumNeeded

theorem canon437p1_pallium_request_deadline_and_significance
    (p : ProvinceAndMetropolitan) (h : PalliumRequestByCanon437p1 p)
    (deadlineStarts : p.consecrationOrProvisionStartsDeadline -> p.palliumRequestedWithinThreeMonths)
    (requestMethod : p.metropolitanRequestsPersonallyOrByProxy) :
    p.palliumSignifiesProvincialPowerInCommunion := h deadlineStarts requestMethod

theorem canon437p2_pallium_use_is_confined_to_own_province_even_with_assent
    (p : ProvinceAndMetropolitan) (h : PalliumTerritoryByCanon437p2 p) :
    And p.liturgicalNormsObserved (And p.palliumUsedWithinProvince
      (p.palliumUsedOutsideProvince -> Not p.diocesanBishopAssentsOutsideUse)) := h

theorem canon437p3_transfer_to_new_metropolitan_see_requires_new_pallium
    (p : ProvinceAndMetropolitan) (h : NewPalliumByCanon437p3 p)
    (transfer : p.transferToDifferentMetropolitanSee) : p.newPalliumNeeded := h transfer



/-- Particular council convocation, presidency, membership, vote, and attendance rules. -/
structure ParticularCouncilRules where
  plenaryCouncil : Prop
  sameConferenceParticularChurches : Prop
  conferenceJudgesUsefulOrNecessary : Prop
  apostolicSeeApproves : Prop
  provincialCouncil : Prop
  provinceMatchesNation : Prop
  sameProvinceChurches : Prop
  majorityDiocesanBishopsJudgeOpportune : Prop
  plenaryCouncilConvenes : Prop
  conferenceChoosesPlaceWithinTerritory : Prop
  presidentChosenFromDiocesanBishops : Prop
  apostolicSeeApprovesPresident : Prop
  conferenceSetsAgendaAndDuration : Prop
  provincialCouncilConvenes : Prop
  metropolitanConvokes : Prop
  provincialPlaceWithinProvince : Prop
  metropolitanSetsAgendaAndDuration : Prop
  metropolitanLegitimatelyImpeded : Prop
  suffraganElectedByOtherSuffragans : Prop
  electedSuffraganPresides : Prop
  diocesanBishopCalled : Prop
  coadjutorOrAuxiliaryCalled : Prop
  specialFunctionTitularBishopCalled : Prop
  specialFunctionEntrustedByApostolicSeeOrConference : Prop
  specialFunctionExercisedInTerritory : Prop
  titularResidentCalled : Prop
  deliberativeVotesGrantedToListedBishops : Prop
  vicarGeneralOrEpiscopalCalled : Prop
  majorSuperiorsElectedByTerritorialSuperiors : Prop
  ecclesiasticalOrCatholicRectorCalled : Prop
  theologyOrCanonLawDeanCalled : Prop
  someMajorSeminaryRectorsElected : Prop
  consultativeVoteOnlyForSpecifiedRoles : Prop
  presbytersOrFaithfulCalled : Prop
  presbyterFaithfulCount : Nat
  listedCouncilMemberCount : Nat
  presbyterFaithfulConsultativeOnly : Prop
  chapterInvitedToProvincialCouncil : Prop
  presbyteralCouncilInvited : Prop
  pastoralCouncilInvited : Prop
  twoRepresentativesEach : Prop
  representativesCollegiallyChosen : Prop
  councilGuestsJudgedExpedient : Prop
  guestsInvited : Prop
  calledToCouncil : Prop
  justImpediment : Prop
  attendeeInformsPresident : Prop
  attendeePresent : Prop
  deliberativeMember : Prop
  proxySent : Prop
  proxyHasConsultativeVoteOnly : Prop
  proxyHasDeliberativeVote : Prop

def PlenaryCouncilByCanon439p1 (c : ParticularCouncilRules) : Prop :=
  (And c.plenaryCouncil c.sameConferenceParticularChurches) ->
    (And c.conferenceJudgesUsefulOrNecessary c.apostolicSeeApproves) -> c.plenaryCouncilConvenes

def ProvincialCouncilByCanon439p2 (c : ParticularCouncilRules) : Prop :=
  c.provinceMatchesNation -> c.provincialCouncil

def ProvincialCouncilConveningByCanon440 (c : ParticularCouncilRules) : Prop :=
  (And c.provincialCouncil c.sameProvinceChurches) ->
    c.majorityDiocesanBishopsJudgeOpportune -> c.provincialCouncilConvenes

def PlenaryCompetenceByCanon441 (c : ParticularCouncilRules) : Prop :=
  And c.plenaryCouncilConvenes
    (And c.conferenceChoosesPlaceWithinTerritory
      (And c.presidentChosenFromDiocesanBishops
        (And c.apostolicSeeApprovesPresident c.conferenceSetsAgendaAndDuration)))

def ProvincialCompetenceByCanon442p1 (c : ParticularCouncilRules) : Prop :=
  And c.provincialCouncilConvenes
    (And c.metropolitanConvokes
      (And c.provincialPlaceWithinProvince c.metropolitanSetsAgendaAndDuration))

def ProvincialPresidencyByCanon442p2 (c : ParticularCouncilRules) : Prop :=
  c.metropolitanLegitimatelyImpeded -> c.electedSuffraganPresides

def DeliberativeMemberByCanon443p1i1 (c : ParticularCouncilRules) : Prop :=
  c.diocesanBishopCalled

def DeliberativeMemberByCanon443p1i2 (c : ParticularCouncilRules) : Prop :=
  c.coadjutorOrAuxiliaryCalled

def DeliberativeMemberByCanon443p1i3 (c : ParticularCouncilRules) : Prop :=
  (c.specialFunctionEntrustedByApostolicSeeOrConference /\
    c.specialFunctionExercisedInTerritory) ->
      (c.specialFunctionTitularBishopCalled /\ c.deliberativeVotesGrantedToListedBishops)

def DeliberativeMembershipByCanon443p1 (c : ParticularCouncilRules) : Prop :=
  And c.diocesanBishopCalled
    (And c.coadjutorOrAuxiliaryCalled
      (And (DeliberativeMemberByCanon443p1i3 c) c.deliberativeVotesGrantedToListedBishops))

def OptionalTitularByCanon443p2 (c : ParticularCouncilRules) : Prop :=
  c.titularResidentCalled -> c.deliberativeVotesGrantedToListedBishops

def ConsultativeMembershipByCanon443p3 (c : ParticularCouncilRules) : Prop :=
  And c.vicarGeneralOrEpiscopalCalled
    (And c.majorSuperiorsElectedByTerritorialSuperiors
      (And c.ecclesiasticalOrCatholicRectorCalled
        (And c.theologyOrCanonLawDeanCalled
          (And c.someMajorSeminaryRectorsElected c.consultativeVoteOnlyForSpecifiedRoles))))

def PresbytersAndFaithfulByCanon443p4 (c : ParticularCouncilRules) : Prop :=
  And c.presbyterFaithfulConsultativeOnly
    (c.presbyterFaithfulCount * 2 <= c.listedCouncilMemberCount)

def ProvincialBodiesByCanon443p5 (c : ParticularCouncilRules) : Prop :=
  And c.chapterInvitedToProvincialCouncil
    (And c.presbyteralCouncilInvited
      (And c.pastoralCouncilInvited (And c.twoRepresentativesEach
        (And c.representativesCollegiallyChosen c.consultativeVoteOnlyForSpecifiedRoles))))

def GuestInvitationByCanon443p6 (c : ParticularCouncilRules) : Prop :=
  c.councilGuestsJudgedExpedient -> c.guestsInvited

def AttendanceByCanon444p1 (c : ParticularCouncilRules) : Prop :=
  c.calledToCouncil -> (Not c.justImpediment -> c.attendeePresent)

def ImpedimentNoticeByCanon444p1 (c : ParticularCouncilRules) : Prop :=
  c.justImpediment -> c.attendeeInformsPresident

def ProxyByCanon444p2 (c : ParticularCouncilRules) : Prop :=
  (And c.calledToCouncil (And c.deliberativeMember c.justImpediment)) ->
    (And c.proxySent (And c.proxyHasConsultativeVoteOnly (Not c.proxyHasDeliberativeVote)))

theorem canon439p1_plenary_council_requires_conference_judgment_and_see_approval
    (c : ParticularCouncilRules) (h : PlenaryCouncilByCanon439p1 c)
    (scope : And c.plenaryCouncil c.sameConferenceParticularChurches)
    (judgment : And c.conferenceJudgesUsefulOrNecessary c.apostolicSeeApproves) :
    c.plenaryCouncilConvenes := h scope judgment

theorem canon439p2_national_boundary_province_uses_plenary_council_norm
    (c : ParticularCouncilRules) (h : ProvincialCouncilByCanon439p2 c)
    (matching : c.provinceMatchesNation) : c.provincialCouncil := h matching

theorem canon440_provincial_council_follows_majority_bishops_judgment
    (c : ParticularCouncilRules) (h : ProvincialCouncilConveningByCanon440 c)
    (scope : And c.provincialCouncil c.sameProvinceChurches)
    (majority : c.majorityDiocesanBishopsJudgeOpportune) : c.provincialCouncilConvenes := h scope majority

theorem canon441_conference_controls_plenary_convocation_place_president_and_agenda
    (c : ParticularCouncilRules) (h : PlenaryCompetenceByCanon441 c) :
    And c.plenaryCouncilConvenes
      (And c.conferenceChoosesPlaceWithinTerritory
        (And c.presidentChosenFromDiocesanBishops
          (And c.apostolicSeeApprovesPresident c.conferenceSetsAgendaAndDuration))) := h

theorem canon442p1_metropolitan_controls_provincial_council_convocation_and_procedure
    (c : ParticularCouncilRules) (h : ProvincialCompetenceByCanon442p1 c) :
    And c.provincialCouncilConvenes
      (And c.metropolitanConvokes (And c.provincialPlaceWithinProvince c.metropolitanSetsAgendaAndDuration)) := h

theorem canon442p2_impeded_metropolitan_is_replaced_by_elected_suffragan_president
    (c : ParticularCouncilRules) (h : ProvincialPresidencyByCanon442p2 c)
    (impeded : c.metropolitanLegitimatelyImpeded) : c.electedSuffraganPresides := h impeded

theorem canon443p1_three_bishop_classes_are_called_with_deliberative_vote
    (c : ParticularCouncilRules) (h : DeliberativeMembershipByCanon443p1 c) :
    And c.diocesanBishopCalled
      (And c.coadjutorOrAuxiliaryCalled
        (And (DeliberativeMemberByCanon443p1i3 c) c.deliberativeVotesGrantedToListedBishops)) := h

theorem canon443p1i1_diocesan_bishops_are_deliberative_members
    (c : ParticularCouncilRules) (h : DeliberativeMemberByCanon443p1i1 c) : c.diocesanBishopCalled := h

theorem canon443p1i2_coadjutor_and_auxiliary_bishops_are_deliberative_members
    (c : ParticularCouncilRules) (h : DeliberativeMemberByCanon443p1i2 c) : c.coadjutorOrAuxiliaryCalled := h

theorem canon443p1i3_special_function_titular_bishops_are_deliberative_members
    (c : ParticularCouncilRules) (h : DeliberativeMemberByCanon443p1i3 c)
    (entrusted : c.specialFunctionEntrustedByApostolicSeeOrConference)
    (inTerritory : c.specialFunctionExercisedInTerritory) :
    c.specialFunctionTitularBishopCalled /\ c.deliberativeVotesGrantedToListedBishops :=
  h ⟨entrusted, inTerritory⟩

theorem canon443p2_resident_titular_bishop_may_be_called_with_deliberative_vote
    (c : ParticularCouncilRules) (h : OptionalTitularByCanon443p2 c)
    (called : c.titularResidentCalled) : c.deliberativeVotesGrantedToListedBishops := h called

theorem canon443p3_designated_officials_and_superiors_have_consultative_vote
    (c : ParticularCouncilRules) (h : ConsultativeMembershipByCanon443p3 c) :
    And c.vicarGeneralOrEpiscopalCalled
      (And c.majorSuperiorsElectedByTerritorialSuperiors
        (And c.ecclesiasticalOrCatholicRectorCalled
          (And c.theologyOrCanonLawDeanCalled
            (And c.someMajorSeminaryRectorsElected c.consultativeVoteOnlyForSpecifiedRoles)))) := h

theorem canon443p4_presbyters_and_faithful_are_consultative_and_capped_at_half
    (c : ParticularCouncilRules) (h : PresbytersAndFaithfulByCanon443p4 c) :
    And c.presbyterFaithfulConsultativeOnly (c.presbyterFaithfulCount * 2 <= c.listedCouncilMemberCount) := h

theorem canon443p5_provincial_church_bodies_send_two_collegially_chosen_consultative_representatives
    (c : ParticularCouncilRules) (h : ProvincialBodiesByCanon443p5 c) :
    And c.chapterInvitedToProvincialCouncil
      (And c.presbyteralCouncilInvited
        (And c.pastoralCouncilInvited (And c.twoRepresentativesEach
          (And c.representativesCollegiallyChosen c.consultativeVoteOnlyForSpecifiedRoles)))) := h

theorem canon443p6_guests_may_be_invited_when_competent_judgment_finds_it_expedient
    (c : ParticularCouncilRules) (h : GuestInvitationByCanon443p6 c)
    (expedient : c.councilGuestsJudgedExpedient) : c.guestsInvited := h expedient

theorem canon444p1_called_members_attend_unless_impeded_and_notify_president
    (c : ParticularCouncilRules) (h : AttendanceByCanon444p1 c)
    (called : c.calledToCouncil) (notImpeded : Not c.justImpediment) : c.attendeePresent := h called notImpeded

theorem canon444p1_impediment_is_reported_to_council_president
    (c : ParticularCouncilRules) (h : ImpedimentNoticeByCanon444p1 c)
    (impeded : c.justImpediment) : c.attendeeInformsPresident := h impeded

theorem canon444p2_impeded_deliberative_member_proxy_has_only_consultative_vote
    (c : ParticularCouncilRules) (h : ProxyByCanon444p2 c)
    (eligibility : And c.calledToCouncil (And c.deliberativeMember c.justImpediment)) :
    And c.proxySent (And c.proxyHasConsultativeVoteOnly (Not c.proxyHasDeliberativeVote)) := h eligibility



/-- Closing acts of particular councils and territorial competence of bishops' conferences. -/
structure ConferenceTerritoryAndCouncilActs where
  particularCouncilConcluded : Prop
  actsTransmittedToApostolicSee : Prop
  councilDecreesIssued : Prop
  apostolicSeeHasReviewedDecrees : Prop
  councilDefinesPromulgationMethod : Prop
  councilDefinesBindingStartTime : Prop
  decreesMayBePromulgated : Prop
  conferencePermanentInstitution : Prop
  bishopsOfNationOrTerritory : Prop
  jointPastoralFunctions : Prop
  faithfulOfTerritoryServed : Prop
  commonGoodPromoted : Prop
  apostolateAdaptedToTimeAndPlace : Prop
  nationalConferenceScope : Prop
  headsOfAllParticularChurchesIncluded : Prop
  SeeJudgesExpandedOrReducedScopeUseful : Prop
  diocesanBishopsHeard : Prop
  circumstancesOfPersonsOrThings : Prop
  conferenceForLargerOrSmallerTerritoryErected : Prop
  conferenceAcrossDifferentNations : Prop
  seeEstablishesSpecialNorms : Prop
  supremeAuthorityAloneErectsOrSuppressesOrAlters : Prop
  interestedBishopsHeardBeforeChange : Prop

def CouncilActsAndDecreesByCanon446 (c : ConferenceTerritoryAndCouncilActs) : Prop :=
  And (c.particularCouncilConcluded -> c.actsTransmittedToApostolicSee)
    (And (c.councilDecreesIssued -> c.apostolicSeeHasReviewedDecrees)
      (And c.councilDefinesPromulgationMethod c.councilDefinesBindingStartTime))

def ConferenceNatureByCanon447 (c : ConferenceTerritoryAndCouncilActs) : Prop :=
  And c.conferencePermanentInstitution
    (And c.bishopsOfNationOrTerritory
      (And c.jointPastoralFunctions
        (And c.faithfulOfTerritoryServed
          (And c.commonGoodPromoted c.apostolateAdaptedToTimeAndPlace))))

def ConferenceDefaultTerritoryByCanon448p1 (c : ConferenceTerritoryAndCouncilActs) : Prop :=
  c.nationalConferenceScope -> c.headsOfAllParticularChurchesIncluded

def ConferenceAlternativeTerritoryByCanon448p2 (c : ConferenceTerritoryAndCouncilActs) : Prop :=
  (And c.SeeJudgesExpandedOrReducedScopeUseful
    (And c.diocesanBishopsHeard c.circumstancesOfPersonsOrThings)) ->
    (And c.conferenceForLargerOrSmallerTerritoryErected c.seeEstablishesSpecialNorms)

def ConferenceErectionReservationByCanon449p1 (c : ConferenceTerritoryAndCouncilActs) : Prop :=
  And c.supremeAuthorityAloneErectsOrSuppressesOrAlters c.interestedBishopsHeardBeforeChange

theorem canon446_particular_council_sends_acts_and_waits_for_review_before_decrees
    (c : ConferenceTerritoryAndCouncilActs) (h : CouncilActsAndDecreesByCanon446 c) :
    And (c.particularCouncilConcluded -> c.actsTransmittedToApostolicSee)
      (And (c.councilDecreesIssued -> c.apostolicSeeHasReviewedDecrees)
        (And c.councilDefinesPromulgationMethod c.councilDefinesBindingStartTime)) := h

theorem canon447_conference_is_permanent_group_jointly_serving_territorial_faithful
    (c : ConferenceTerritoryAndCouncilActs) (h : ConferenceNatureByCanon447 c) :
    And c.conferencePermanentInstitution
      (And c.bishopsOfNationOrTerritory
        (And c.jointPastoralFunctions
          (And c.faithfulOfTerritoryServed
            (And c.commonGoodPromoted c.apostolateAdaptedToTimeAndPlace)))) := h

theorem canon448p1_conference_generally_includes_all_national_particular_church_heads
    (c : ConferenceTerritoryAndCouncilActs) (h : ConferenceDefaultTerritoryByCanon448p1 c)
    (national : c.nationalConferenceScope) : c.headsOfAllParticularChurchesIncluded := h national

theorem canon448p2_see_may_establish_conference_scope_after_hearing_bishops
    (c : ConferenceTerritoryAndCouncilActs) (h : ConferenceAlternativeTerritoryByCanon448p2 c)
    (conditions : And c.SeeJudgesExpandedOrReducedScopeUseful
      (And c.diocesanBishopsHeard c.circumstancesOfPersonsOrThings)) :
    And c.conferenceForLargerOrSmallerTerritoryErected c.seeEstablishesSpecialNorms := h conditions

theorem canon449p1_supreme_authority_alone_changes_conference_after_hearing_bishops
    (c : ConferenceTerritoryAndCouncilActs) (h : ConferenceErectionReservationByCanon449p1 c) :
    And c.supremeAuthorityAloneErectsOrSuppressesOrAlters c.interestedBishopsHeardBeforeChange := h



/-- Canonical membership and vote statuses of members called to a diocesan synod. -/
structure DiocesanSynodParticipants where
  allCalledRequiredMembersOweParticipation : Prop
  coadjutorAndAuxiliariesCalled : Prop
  vicarsAndJudicialVicarCalled : Prop
  cathedralCanonsCalled : Prop
  presbyteralCouncilMembersCalled : Prop
  layFaithfulAndConsecratedMembersChosen : Prop
  pastoralCouncilExists : Prop
  pastoralCouncilSelectsLayMembers : Prop
  bishopDeterminesChosenMannerAndNumber : Prop
  bishopDeterminesLaySelectionMannerWhenNoPastoralCouncil : Prop
  majorSeminaryRectorCalled : Prop
  vicarsForaneCalled : Prop
  atLeastOnePresbyterPerForaneVicariateChosen : Prop
  allWithCareOfSoulsInVicariateChooseRepresentative : Prop
  substitutePresbyterChosenForImpediment : Prop
  superiorsWithDiocesanHouseCalled : Prop
  bishopDeterminesSuperiorNumberAndMethod : Prop
  otherClericsOrFaithfulMayBeCalled : Prop
  observerInvitationJudgedOpportune : Prop
  nonCatholicObserverInvited : Prop

def SynodLayMemberSelectionByCanon463p1 (s : DiocesanSynodParticipants) : Prop :=
  s.layFaithfulAndConsecratedMembersChosen /\
    ((s.pastoralCouncilExists ->
        (s.pastoralCouncilSelectsLayMembers /\ s.bishopDeterminesChosenMannerAndNumber)) /\
      (Not s.pastoralCouncilExists -> s.bishopDeterminesLaySelectionMannerWhenNoPastoralCouncil))

def SynodForanePresbyterSelectionByCanon463p1 (s : DiocesanSynodParticipants) : Prop :=
  s.atLeastOnePresbyterPerForaneVicariateChosen /\
    (s.allWithCareOfSoulsInVicariateChooseRepresentative /\
      s.substitutePresbyterChosenForImpediment)

def SynodReligiousSuperiorSelectionByCanon463p1 (s : DiocesanSynodParticipants) : Prop :=
  s.superiorsWithDiocesanHouseCalled /\ s.bishopDeterminesSuperiorNumberAndMethod

def SynodParticipantSelectionRulesByCanon463p1 (s : DiocesanSynodParticipants) : Prop :=
  SynodLayMemberSelectionByCanon463p1 s /\
    (SynodForanePresbyterSelectionByCanon463p1 s /\
      SynodReligiousSuperiorSelectionByCanon463p1 s)

def SynodOtherRequiredMembersByCanon463p1 (s : DiocesanSynodParticipants) : Prop :=
  s.coadjutorAndAuxiliariesCalled /\
    (s.vicarsAndJudicialVicarCalled /\
      (s.cathedralCanonsCalled /\
        (s.presbyteralCouncilMembersCalled /\
          (s.majorSeminaryRectorCalled /\ s.vicarsForaneCalled))))

def SynodRequiredParticipantsByCanon463p1 (s : DiocesanSynodParticipants) : Prop :=
  s.allCalledRequiredMembersOweParticipation /\
    (SynodParticipantSelectionRulesByCanon463p1 s /\ SynodOtherRequiredMembersByCanon463p1 s)

def SynodOtherMembersByCanon463p2 (s : DiocesanSynodParticipants) : Prop :=
  s.otherClericsOrFaithfulMayBeCalled

def SynodObserversByCanon463p3 (s : DiocesanSynodParticipants) : Prop :=
  s.observerInvitationJudgedOpportune -> s.nonCatholicObserverInvited

theorem canon463p1_required_members_owe_participation
    (s : DiocesanSynodParticipants) (h : SynodRequiredParticipantsByCanon463p1 s) :
    s.allCalledRequiredMembersOweParticipation := h.1

theorem canon463p1_member_selection_obeys_source_criteria
    (s : DiocesanSynodParticipants) (h : SynodRequiredParticipantsByCanon463p1 s) :
    SynodParticipantSelectionRulesByCanon463p1 s := h.2.1

theorem canon463p1_lay_member_selection_uses_council_or_bishop_route
    (s : DiocesanSynodParticipants) (h : SynodParticipantSelectionRulesByCanon463p1 s) :
    SynodLayMemberSelectionByCanon463p1 s := h.1

theorem canon463p1_forane_presbyter_selection_uses_local_souls_pastors
    (s : DiocesanSynodParticipants) (h : SynodParticipantSelectionRulesByCanon463p1 s) :
    SynodForanePresbyterSelectionByCanon463p1 s := h.2.1

theorem canon463p1_religious_superior_selection_number_and_method_are_set_by_bishop
    (s : DiocesanSynodParticipants) (h : SynodParticipantSelectionRulesByCanon463p1 s) :
    SynodReligiousSuperiorSelectionByCanon463p1 s := h.2.2

theorem canon463p1i1_coadjutor_and_auxiliary_bishops_are_called
    (s : DiocesanSynodParticipants) (h : SynodOtherRequiredMembersByCanon463p1 s) :
    s.coadjutorAndAuxiliariesCalled := h.1

theorem canon463p1i2_general_episcopal_and_judicial_vicars_are_called
    (s : DiocesanSynodParticipants) (h : SynodOtherRequiredMembersByCanon463p1 s) :
    s.vicarsAndJudicialVicarCalled := h.2.1

theorem canon463p1i3_cathedral_canons_are_called
    (s : DiocesanSynodParticipants) (h : SynodOtherRequiredMembersByCanon463p1 s) :
    s.cathedralCanonsCalled := h.2.2.1

theorem canon463p1i4_presbyteral_council_members_are_called
    (s : DiocesanSynodParticipants) (h : SynodOtherRequiredMembersByCanon463p1 s) :
    s.presbyteralCouncilMembersCalled := h.2.2.2.1

theorem canon463p1i6_major_seminary_rector_is_called
    (s : DiocesanSynodParticipants) (h : SynodOtherRequiredMembersByCanon463p1 s) :
    s.majorSeminaryRectorCalled := h.2.2.2.2.1

theorem canon463p1i7_forane_vicars_are_called
    (s : DiocesanSynodParticipants) (h : SynodOtherRequiredMembersByCanon463p1 s) :
    s.vicarsForaneCalled := h.2.2.2.2.2

theorem canon463p2_bishop_may_call_other_clerics_consecrated_or_lay_faithful
    (s : DiocesanSynodParticipants) (h : SynodOtherMembersByCanon463p2 s) :
    s.otherClericsOrFaithfulMayBeCalled := h

theorem canon463p3_non_catholic_observers_require_bishops_judgment_of_opportunity
    (s : DiocesanSynodParticipants) (h : SynodObserversByCanon463p3 s)
    (opportune : s.observerInvitationJudgedOpportune) : s.nonCatholicObserverInvited := h opportune

/-- Multi-diocese synod permission, diocesan presidency delegation, and synod discontinuance. -/
structure DiocesanSynodGovernance where
  bishopCaresForSeveralDioceses : Prop
  bishopOwnsOneAndAdministersAnother : Prop
  oneSynodForAllEntrustedDioceses : Prop
  bishopPresidesAtSynod : Prop
  vicarDelegatedForIndividualSession : Prop
  synodSuspendedOrDissolved : Prop
  bishopPrudentJudgment : Prop
  seeVacantOrImpeded : Prop
  synodInterruptedByLaw : Prop

def MultipleDioceseSynodByCanon461p2 (s : DiocesanSynodGovernance) : Prop :=
  (Or s.bishopCaresForSeveralDioceses s.bishopOwnsOneAndAdministersAnother) ->
    s.oneSynodForAllEntrustedDioceses

def SynodDelegatedPresidencyByCanon462p2 (s : DiocesanSynodGovernance) : Prop :=
  And s.bishopPresidesAtSynod s.vicarDelegatedForIndividualSession

def BishopSuspendsSynodByCanon468p1 (s : DiocesanSynodGovernance) : Prop :=
  s.bishopPrudentJudgment -> s.synodSuspendedOrDissolved

theorem canon461p2_bishop_with_multiple_trusts_may_convocate_one_synod
    (s : DiocesanSynodGovernance) (h : MultipleDioceseSynodByCanon461p2 s)
    (multiple : Or s.bishopCaresForSeveralDioceses s.bishopOwnsOneAndAdministersAnother) :
    s.oneSynodForAllEntrustedDioceses := h multiple

theorem canon462p2_bishop_presides_but_may_delegate_individual_sessions
    (s : DiocesanSynodGovernance) (h : SynodDelegatedPresidencyByCanon462p2 s) :
    And s.bishopPresidesAtSynod s.vicarDelegatedForIndividualSession := h

theorem canon468p1_bishop_may_suspend_or_dissolve_synod_by_prudent_judgment
    (s : DiocesanSynodGovernance) (h : BishopSuspendsSynodByCanon468p1 s)
    (judgment : s.bishopPrudentJudgment) : s.synodSuspendedOrDissolved := h judgment

/-- Curial case-routing and episcopal coordination powers in canons 472-473. -/
structure CuriaCaseRoutingAndCoordination where
  judicialCaseOrPerson : Prop
  followsBookSevenProcessLaw : Prop
  diocesanAdministrativeMatter : Prop
  followsAdministrativeCanons : Prop
  diocesanBusinessCoordinated : Prop
  diocesanGoodAdvanced : Prop
  bishopCoordinatesVicarPastoralAction : Prop
  moderatorAppointedWhenExpedient : Prop
  moderatorIsPriest : Prop
  moderatorCoordinatesAdministrativeBusiness : Prop
  moderatorEnsuresCuriaOfficeholdersPerform : Prop
  bishopJudgesLocalCircumstancesOtherwise : Prop
  vicarGeneralAppointedModeratorByDefault : Prop
  episcopalCouncilEstablishedWhenExpedient : Prop
  episcopalCouncilComposedOfGeneralAndEpiscopalVicars : Prop

def CuriaCaseRoutingByCanon472 (c : CuriaCaseRoutingAndCoordination) : Prop :=
  And (c.judicialCaseOrPerson -> c.followsBookSevenProcessLaw)
    (c.diocesanAdministrativeMatter -> c.followsAdministrativeCanons)

def CuriaAdministrationByCanon473p1 (c : CuriaCaseRoutingAndCoordination) : Prop :=
  And c.diocesanBusinessCoordinated c.diocesanGoodAdvanced

def CuriaPastoralCoordinationByCanon473p2 (c : CuriaCaseRoutingAndCoordination) : Prop :=
  And c.bishopCoordinatesVicarPastoralAction
    (c.moderatorAppointedWhenExpedient ->
      And c.moderatorIsPriest
        (And c.moderatorCoordinatesAdministrativeBusiness c.moderatorEnsuresCuriaOfficeholdersPerform))

def CuriaModeratorDefaultByCanon473p3 (c : CuriaCaseRoutingAndCoordination) : Prop :=
  Not c.bishopJudgesLocalCircumstancesOtherwise -> c.vicarGeneralAppointedModeratorByDefault

def EpiscopalCouncilByCanon473p4 (c : CuriaCaseRoutingAndCoordination) : Prop :=
  c.episcopalCouncilEstablishedWhenExpedient -> c.episcopalCouncilComposedOfGeneralAndEpiscopalVicars

theorem canon472_judicial_and_administrative_curial_matters_follow_distinct_books
    (c : CuriaCaseRoutingAndCoordination) (h : CuriaCaseRoutingByCanon472 c) :
    And (c.judicialCaseOrPerson -> c.followsBookSevenProcessLaw)
      (c.diocesanAdministrativeMatter -> c.followsAdministrativeCanons) := h

theorem canon473p1_diocesan_bishop_coordinates_business_for_people_of_god
    (c : CuriaCaseRoutingAndCoordination) (h : CuriaAdministrationByCanon473p1 c) :
    And c.diocesanBusinessCoordinated c.diocesanGoodAdvanced := h

theorem canon473p2_bishop_coordinates_vicars_and_priest_moderator_curia
    (c : CuriaCaseRoutingAndCoordination) (h : CuriaPastoralCoordinationByCanon473p2 c) :
    And c.bishopCoordinatesVicarPastoralAction
      (c.moderatorAppointedWhenExpedient ->
        And c.moderatorIsPriest
          (And c.moderatorCoordinatesAdministrativeBusiness c.moderatorEnsuresCuriaOfficeholdersPerform)) := h

theorem canon473p3_vicar_general_is_moderator_unless_local_circumstances_counsel_otherwise
    (c : CuriaCaseRoutingAndCoordination) (h : CuriaModeratorDefaultByCanon473p3 c)
    (noLocalException : Not c.bishopJudgesLocalCircumstancesOtherwise) :
    c.vicarGeneralAppointedModeratorByDefault := h noLocalException

theorem canon473p4_bishop_may_create_council_of_general_and_episcopal_vicars
    (c : CuriaCaseRoutingAndCoordination) (h : EpiscopalCouncilByCanon473p4 c)
    (expedient : c.episcopalCouncilEstablishedWhenExpedient) :
    c.episcopalCouncilComposedOfGeneralAndEpiscopalVicars := h expedient

/-- Vicar-general number, replacement, incompatibility, and delegated faculties. -/
structure VicarGeneralSupplement where
  oneGeneralVicarAsRule : Prop
  diocesanSizeOrPastoralNeedForMore : Prop
  absenceOrLegitimateImpediment : Prop
  bishopAppointsSubstitute : Prop
  sameRuleForEpiscopalVicar : Prop
  holdsCanonPenitentiaryOffice : Prop
  relatedToBishopWithinFourthDegree : Prop
  incompatibleAssignmentMade : Prop
  apostolicSeeHabitualFacultyGrantedToBishop : Prop
  vicarWithinCompetence : Prop
  habitualFacultyTransferred : Prop
  apostolicRescriptToBeExecuted : Prop
  rescriptExecutionTransferred : Prop
  expressReservationOrPersonalChoice : Prop

def GeneralVicarNumberByCanon475p2 (v : VicarGeneralSupplement) : Prop :=
  v.diocesanSizeOrPastoralNeedForMore -> Not v.oneGeneralVicarAsRule

def VicarReplacementByCanon477p2 (v : VicarGeneralSupplement) : Prop :=
  v.absenceOrLegitimateImpediment -> v.bishopAppointsSubstitute

def VicarIncompatibilityByCanon478p2 (v : VicarGeneralSupplement) : Prop :=
  Or v.holdsCanonPenitentiaryOffice v.relatedToBishopWithinFourthDegree -> Not v.incompatibleAssignmentMade

def VicarFacultiesByCanon479p3 (v : VicarGeneralSupplement) : Prop :=
  (And v.apostolicSeeHabitualFacultyGrantedToBishop v.vicarWithinCompetence) ->
    ((Not v.expressReservationOrPersonalChoice) ->
      And v.habitualFacultyTransferred (v.apostolicRescriptToBeExecuted -> v.rescriptExecutionTransferred))

theorem canon475p2_one_vicar_general_is_default_with_pastoral_exceptions
    (v : VicarGeneralSupplement) (h : GeneralVicarNumberByCanon475p2 v)
    (exception : v.diocesanSizeOrPastoralNeedForMore) : Not v.oneGeneralVicarAsRule := h exception

theorem canon477p2_bishop_may_replace_absent_or_impeded_vicar
    (v : VicarGeneralSupplement) (h : VicarReplacementByCanon477p2 v)
    (condition : v.absenceOrLegitimateImpediment) : v.bishopAppointsSubstitute := h condition

theorem canon478p2_penitentiary_or_close_relative_cannot_receive_incompatible_vicar_office
    (v : VicarGeneralSupplement) (h : VicarIncompatibilityByCanon478p2 v)
    (incompatibility : Or v.holdsCanonPenitentiaryOffice v.relatedToBishopWithinFourthDegree) :
    Not v.incompatibleAssignmentMade := h incompatibility

theorem canon479p3_habitual_faculties_and_rescripts_pass_to_vicar_within_competence
    (v : VicarGeneralSupplement) (h : VicarFacultiesByCanon479p3 v)
    (granted : And v.apostolicSeeHabitualFacultyGrantedToBishop v.vicarWithinCompetence)
    (notReserved : Not v.expressReservationOrPersonalChoice) :
    And v.habitualFacultyTransferred (v.apostolicRescriptToBeExecuted -> v.rescriptExecutionTransferred) := h granted notReserved



structure ConferenceOfficersByCanon452 where
  conferenceStatutesApply : Prop
  presidentElected : Prop
  proPresidentDetermined : Prop
  presidentLegitimatelyImpeded : Prop
  secretaryGeneralDesignated : Prop
  presidentPresidesGeneralMeetings : Prop
  presidentPresidesPermanentCouncil : Prop
  proPresidentPresidesDuringImpediment : Prop

def ConferenceOfficersAndPresidencyByCanon452p1 (c : ConferenceOfficersByCanon452) : Prop :=
  And c.conferenceStatutesApply (And c.presidentElected
    (And c.proPresidentDetermined c.secretaryGeneralDesignated))

def ConferencePresidencyByCanon452p2 (c : ConferenceOfficersByCanon452) : Prop :=
  And c.presidentPresidesGeneralMeetings
    (And c.presidentPresidesPermanentCouncil
      (c.presidentLegitimatelyImpeded -> c.proPresidentPresidesDuringImpediment))

theorem canon452p1_conference_elects_officers_by_statutes
    (c : ConferenceOfficersByCanon452) (h : ConferenceOfficersAndPresidencyByCanon452p1 c) :
    And c.conferenceStatutesApply (And c.presidentElected
      (And c.proPresidentDetermined c.secretaryGeneralDesignated)) := h

theorem canon452p2_president_or_impediment_replacement_presides_over_both_organs
    (c : ConferenceOfficersByCanon452) (h : ConferencePresidencyByCanon452p2 c) :
    And c.presidentPresidesGeneralMeetings
      (And c.presidentPresidesPermanentCouncil
        (c.presidentLegitimatelyImpeded -> c.proPresidentPresidesDuringImpediment)) := h

structure SynodNatureByCanon460 where
  selectedPriestsAndFaithful : Prop
  particularChurch : Prop
  assistsDiocesanBishop : Prop
  servesWholeDiocesanCommunity : Prop
  followsSubsequentCanons : Prop

def SynodDefinitionByCanon460 (s : SynodNatureByCanon460) : Prop :=
  And s.selectedPriestsAndFaithful
    (And s.particularChurch
      (And s.assistsDiocesanBishop (And s.servesWholeDiocesanCommunity s.followsSubsequentCanons)))

theorem canon460_diocesan_synod_is_selected_assistance_for_whole_community
    (s : SynodNatureByCanon460) (h : SynodDefinitionByCanon460 s) :
    And s.selectedPriestsAndFaithful
      (And s.particularChurch
        (And s.assistsDiocesanBishop (And s.servesWholeDiocesanCommunity s.followsSubsequentCanons))) := h

theorem canon459p1_conferences_foster_relations_for_shared_good
    (c : ConferenceOperations) (h : NeighborRelationsByCanon459p1 c) :
    c.relationsWithNeighborConferencesFostered := h



/-- Composite membership and appointment rules defining the diocesan curia. -/
structure CuriaCompositionByCanon469 where
  institutionsAssistBishop : Prop
  personsAssistBishop : Prop
  governanceOfWholeDiocese : Prop
  pastoralActionDirected : Prop
  diocesanAdministrationHandled : Prop
  judicialPowerExercised : Prop

def CuriaCompositionRuleByCanon469 (c : CuriaCompositionByCanon469) : Prop :=
  And c.institutionsAssistBishop
    (And c.personsAssistBishop
      (And c.governanceOfWholeDiocese
        (And c.pastoralActionDirected (And c.diocesanAdministrationHandled c.judicialPowerExercised))))

theorem canon469_curia_assists_bishop_in_governance_pastoral_administration_and_judicial_power
    (c : CuriaCompositionByCanon469) (h : CuriaCompositionRuleByCanon469 c) :
    And c.institutionsAssistBishop
      (And c.personsAssistBishop
        (And c.governanceOfWholeDiocese
          (And c.pastoralActionDirected (And c.diocesanAdministrationHandled c.judicialPowerExercised)))) := h

theorem canon470_diocesan_bishop_appoints_curial_officeholders
    (c : DiocesanCuria) (h : CuriaAppointmentByCanon470 c) : c.bishopAppointsOfficeholders := h

theorem canon471_curial_officeholders_promise_fidelity_and_observe_defined_secrecy
    (c : DiocesanCuria) (h : CuriaOfficeDutyByCanon471 c) :
    And c.officeholderPromisesFaithfulService c.officeholderObservesSecrecy := h

structure VicarReportingByCanon480Facts where
  majorAffairToBeHandledOrCompleted : Prop
  importantAffairsReported : Prop
  actsAgainstBishopWillOrMind : Prop
  vicarActsContraryToBishopMind : Prop

def VicarReportingAndConformityByCanon480 (v : VicarReportingByCanon480Facts) : Prop :=
  And (v.majorAffairToBeHandledOrCompleted -> v.importantAffairsReported)
    (v.actsAgainstBishopWillOrMind -> Not v.vicarActsContraryToBishopMind)

theorem canon480_vicars_report_major_affairs_and_never_act_against_bishop_mind
    (v : VicarReportingByCanon480Facts) (h : VicarReportingAndConformityByCanon480 v) :
    And (v.majorAffairToBeHandledOrCompleted -> v.importantAffairsReported)
      (v.actsAgainstBishopWillOrMind -> Not v.vicarActsContraryToBishopMind) := h

end CanonLaw.Stage4.RegionalAndDiocesanCouncils
