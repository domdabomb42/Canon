import CanonLaw.Stage4.GroupPresentationCompromise
import CanonLaw.Stage4.GroupPresentationAlternativeRule
import CanonLaw.Stage4.ElectionConfirmation

/-! C.158 §2 has separate ordinary, compromise, and contrary-rule ways to
identify a person to be presented. These are conditional mathematical routes;
the contrary law's substantive text and scope are external premises. -/
namespace CanonLaw.Stage4.GroupPresentationRoutes

open CanonLaw.Ontology

inductive DesignationRoute where
  | ordinary : GroupPresentationElection.OrdinaryGroupCase → DesignationRoute
  | compromise : GroupPresentationCompromise.CompromisePresentationCase →
      DesignationRoute
  | contraryRule : GroupPresentationAlternativeRule.AlternativeGroupCase →
      DesignationRoute

def DesignationRoute.presentation : DesignationRoute →
    PresentationAndElectionTime.PresentationCase
  | .ordinary c => c.presentation
  | .compromise c => c.presentation
  | .contraryRule c => c.presentation

def DesignationRoute.body : DesignationRoute →
    GroupPresentationElection.PresentingBody
  | .ordinary c => c.body
  | .compromise c => c.body
  | .contraryRule c => c.body

def DesignationRoute.response : DesignationRoute →
    ElectionResponse.ElectionResponseCase
  | .ordinary c => c.response
  | .compromise c => c.response
  | .contraryRule c => c.response

def DesignationRoute.requirements : DesignationRoute → Prop
  | .ordinary c => GroupPresentationElection.OrdinaryDesignationRequirements c
  | .compromise c => GroupPresentationCompromise.CompromiseSelectionRequirements c
  | .contraryRule c =>
      GroupPresentationAlternativeRule.AlternativeSelectionRequirements c

structure DemonstratedGroupDesignation where
  route : DesignationRoute
  requirements : route.requirements
  accepted : ElectionAcceptance.AcceptedElectionCase
  sameResponse : accepted.response = route.response
  sameElection : accepted.election = route.response.election
  samePerson : accepted.person = route.presentation.candidate
  sameOffice : accepted.office = route.presentation.office
  responseMatchesAcceptance : ElectionResponse.TimelyResponseActByCanon177p1 route.response
    accepted.acceptance.id .accepts accepted.acceptanceEvent.occurredAt
  notificationPrompt : ElectionResponse.ImmediateNotificationByCanon177p1 route.response
  acceptanceClock : PresentationAndElectionTime.UsefulTimeClock
  actualFirstNotice : EventId
  actualFirstNoticeAt : Instant
  firstNoticeEstablished : ElectionResponse.FirstReceivedNoticeByCanon177p1 route.response actualFirstNotice actualFirstNoticeAt
  acceptanceClockStartsAtNotice : acceptanceClock.start = actualFirstNoticeAt
  sameResponseClock : acceptanceClock = route.response.responseClock
  electedAwareOfSelectionAt : PhysicalPersonId → EventId → Instant → Prop
  electedAbleToAcceptAt : PhysicalPersonId → EventId → Instant → Prop
  acceptanceClockAwareness : ∀ t, acceptanceClock.awareAt t ↔
    electedAwareOfSelectionAt accepted.person accepted.resultEvent t
  acceptanceClockAbility : ∀ t, acceptanceClock.ableAt t ↔
    electedAbleToAcceptAt accepted.person accepted.resultEvent t
  actualAcceptanceTimely : acceptanceClock.withinDays accepted.acceptanceEvent.occurredAt 8
  acceptanceBeforePresentation :
    accepted.acceptanceEvent.occurredAt.tick ≤ route.presentation.presentedAt.tick
  reviewedConfirmationRequirement : accepted.confirmationSurveyComplete
  confirmation : Option ElectionConfirmation.ConfirmationCase
  confirmationMatches : ∀ c, confirmation = some c → c.accepted = accepted
  confirmationWhenRequired : accepted.confirmationRequired →
    ∃ c, confirmation = some c ∧
      (ElectionConfirmation.TimelyConfirmationRequestByCanon179p1 c ∨
        ElectionConfirmation.JustImpedimentProvedByCanon179p1 c) ∧
      ∃ time, ElectionConfirmation.NotifiedConfirmationByCanon179 c time ∧
        time.tick ≤ route.presentation.presentedAt.tick

/-- The right-holder's obligation to select under cc.165–179 is distinct
from an identified lawful designation. This context permits the duty to be
assessed while no selection has been demonstrated. -/
structure GroupDesignationCase where
  presentation : PresentationAndElectionTime.PresentationCase
  body : GroupPresentationElection.PresentingBody
  sameHolder : presentation.rightHolder = body.rightHolder
  designations : List DemonstratedGroupDesignation

def GroupDesignationDutyByCanon158p2 (c : GroupDesignationCase) : Prop :=
  c.presentation.rightOfPresentation c.presentation.rightHolder
    c.presentation.office c.presentation.presentedAt

def GroupDesignationByCanon158p2 (c : GroupDesignationCase) : Prop :=
  ∃ d ∈ c.designations, d.route.body = c.body ∧ d.route.presentation = c.presentation

def GroupDesignationCompliesByCanon158p2 (c : GroupDesignationCase) : Prop :=
  GroupDesignationDutyByCanon158p2 c → GroupDesignationByCanon158p2 c

theorem missing_demonstrated_designation_blocks_compliance
    (c : GroupDesignationCase)
    (duty : GroupDesignationDutyByCanon158p2 c)
    (none : ∀ d ∈ c.designations,
      d.route.body ≠ c.body ∨ d.route.presentation ≠ c.presentation) :
    ¬ GroupDesignationCompliesByCanon158p2 c := by
  intro compliance
  obtain ⟨d,member,body,presentation⟩ := compliance duty
  exact (none d member).elim (fun wrong => wrong body) (fun wrong => wrong presentation)

theorem demonstrated_designation_is_scoped_to_same_holder_and_presentation
    (c : GroupDesignationCase) (designated : GroupDesignationByCanon158p2 c) :
    ∃ d ∈ c.designations, d.route.body = c.body ∧ d.route.presentation = c.presentation :=
  designated

theorem demonstrated_designation_has_identified_presentation
    (d : DemonstratedGroupDesignation) :
    d.route.presentation.presentationFor
      d.route.presentation.presentation
      d.route.presentation.office
      d.route.presentation.candidate := by
  cases d.route with
  | ordinary c => exact c.presentation.actualPresentation
  | compromise c => exact c.presentation.actualPresentation
  | contraryRule c => exact c.presentation.actualPresentation

theorem demonstrated_designation_has_identified_selection
    (d : DemonstratedGroupDesignation) :
    (∃ c : GroupPresentationElection.OrdinaryGroupCase,
      d.route = .ordinary c ∧
        ElectionProclamation.ElectedByCanon176 c.proclamation
          c.presentation.candidate) ∨
    (∃ c : GroupPresentationCompromise.CompromisePresentationCase,
      d.route = .compromise c ∧
        c.exercise.actualResult c.exercise.actualElection c.exercise.transfer.office c.presentation.candidate c.exercise.electedAt) ∨
    (∃ c : GroupPresentationAlternativeRule.AlternativeGroupCase,
      d.route = .contraryRule c ∧
        GroupPresentationAlternativeRule.SelectionByAlternativeRule c) := by
  have requirements := d.requirements
  cases h : d.route with
  | ordinary c =>
      rw [h] at requirements
      exact Or.inl ⟨c,rfl,requirements.2.2.2.1⟩
  | compromise c =>
      rw [h] at requirements
      exact Or.inr (Or.inl ⟨c,rfl,
        GroupPresentationCompromise.compromise_candidate_matches_actual_commission_election c requirements⟩)
  | contraryRule c =>
      rw [h] at requirements
      exact Or.inr (Or.inr ⟨c,rfl,requirements.2.2.2.1⟩)

/-- C.158 §2: each demonstrated statutory route identifies both the act of
presentation and the candidate selected by that route. The theorem leaves
the content and scope of a contrary statute as an explicit route input. -/
theorem canon158p2_demonstrated_route_yields_presentation_and_selection
    (d : DemonstratedGroupDesignation) :
    d.route.presentation.presentationFor
      d.route.presentation.presentation
      d.route.presentation.office
      d.route.presentation.candidate ∧
    ((∃ c : GroupPresentationElection.OrdinaryGroupCase,
        d.route = .ordinary c ∧
          ElectionProclamation.ElectedByCanon176 c.proclamation
            c.presentation.candidate) ∨
      (∃ c : GroupPresentationCompromise.CompromisePresentationCase,
        d.route = .compromise c ∧
          c.exercise.actualResult c.exercise.actualElection c.exercise.transfer.office c.presentation.candidate c.exercise.electedAt) ∨
      (∃ c : GroupPresentationAlternativeRule.AlternativeGroupCase,
        d.route = .contraryRule c ∧
          GroupPresentationAlternativeRule.SelectionByAlternativeRule c)) := by
  exact ⟨demonstrated_designation_has_identified_presentation d,
    demonstrated_designation_has_identified_selection d⟩

end CanonLaw.Stage4.GroupPresentationRoutes
