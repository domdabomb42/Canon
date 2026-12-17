import CanonLaw.Stage4.GroupPresentationRoutes
import CanonLaw.Stage4.ElectionAcceptance
import CanonLaw.Stage4.ElectionConfirmation

/-! C.158 §2's reference to cc.165–179 includes provisions governing
consequences after the vote. The local witness does not itself resolve how
those office effects interact with institution after presentation. This
module keeps two readings explicit and proves only conditional consequences. -/
namespace CanonLaw.Stage4.GroupPresentationAftermath

open CanonLaw.Ontology
open CanonLaw.Stage4.GroupPresentationRoutes

inductive ReferenceScope where
  | designationProcedure
  | electionAndOfficeEffects
  deriving DecidableEq

structure AftermathCase where
  group : DemonstratedGroupDesignation
  accepted : ElectionAcceptance.AcceptedElectionCase
  sameElection : accepted.election = group.route.response.election
  samePerson : accepted.person = group.route.presentation.candidate
  sameOffice : accepted.office = group.route.presentation.office
  responseAct : group.route.response.response = some
    (accepted.acceptance.id, .accepts, accepted.acceptanceEvent.occurredAt)
  confirmation : Option ElectionConfirmation.ConfirmationCase
  confirmationLinked : ∀ check,
    confirmation = some check → check.accepted = accepted

/-- This is a scope choice, not a legislative applicability finding. -/
def ScopeObligation (c : AftermathCase) : ReferenceScope → Prop
  | .designationProcedure => c.group.route.requirements
  | .electionAndOfficeEffects =>
      c.group.route.requirements ∧
      (c.accepted.confirmationRequired →
        ∃ check, c.confirmation = some check ∧
          ElectionConfirmation.TimelyConfirmationRequestByCanon179p1 check ∧
          ElectionConfirmation.ConfirmationWritingDutyByCanon179p3 check) ∧
      (¬ c.accepted.confirmationRequired → c.confirmation = none)

theorem full_effects_reading_without_confirmation_gives_office
    (c : AftermathCase)
    (scope : ScopeObligation c .electionAndOfficeEffects)
    (notRequired : ¬ c.accepted.confirmationRequired) :
    ElectionAcceptance.ObtainsOfficeInFullRightByCanon178 c.accepted
      c.accepted.acceptanceEvent.occurredAt ∧
    c.confirmation = none := by
  exact ⟨ElectionAcceptance.accepted_election_without_confirmation_gives_office_immediately
    c.accepted notRequired, scope.2.2 notRequired⟩

theorem full_effects_reading_requiring_confirmation_has_identified_request
    (c : AftermathCase)
    (scope : ScopeObligation c .electionAndOfficeEffects)
    (required : c.accepted.confirmationRequired) :
    ∃ check, c.confirmation = some check ∧
      ElectionConfirmation.TimelyConfirmationRequestByCanon179p1 check ∧
      ElectionConfirmation.ConfirmationWritingDutyByCanon179p3 check :=
  scope.2.1 required

end CanonLaw.Stage4.GroupPresentationAftermath
