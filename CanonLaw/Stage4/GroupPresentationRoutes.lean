import CanonLaw.Stage4.GroupPresentationCompromise
import CanonLaw.Stage4.GroupPresentationAlternativeRule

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
        CollegialVoting.ElectedByCanon119n1 c.proclamation.election
          c.presentation.candidate) ∨
    (∃ c : GroupPresentationCompromise.CompromisePresentationCase,
      d.route = .compromise c ∧
        CollegialVoting.ElectedByCanon119n1 c.selection.election
          c.presentation.candidate) ∨
    (∃ c : GroupPresentationAlternativeRule.AlternativeGroupCase,
      d.route = .contraryRule c ∧
        GroupPresentationAlternativeRule.SelectionByAlternativeRule c) := by
  cases d with
  | mk route requirements =>
      cases route with
      | ordinary c =>
          exact Or.inl ⟨c, rfl, requirements.2.2.2.1⟩
      | compromise c =>
          exact Or.inr (Or.inl ⟨c, rfl,
            GroupPresentationCompromise.compromise_candidate_matches_counted_election
              c requirements⟩)
      | contraryRule c =>
          exact Or.inr (Or.inr ⟨c, rfl, requirements.2.2.2.1⟩)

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
          CollegialVoting.ElectedByCanon119n1 c.proclamation.election
            c.presentation.candidate) ∨
      (∃ c : GroupPresentationCompromise.CompromisePresentationCase,
        d.route = .compromise c ∧
          CollegialVoting.ElectedByCanon119n1 c.selection.election
            c.presentation.candidate) ∨
      (∃ c : GroupPresentationAlternativeRule.AlternativeGroupCase,
        d.route = .contraryRule c ∧
          GroupPresentationAlternativeRule.SelectionByAlternativeRule c)) := by
  exact ⟨demonstrated_designation_has_identified_presentation d,
    demonstrated_designation_has_identified_selection d⟩

end CanonLaw.Stage4.GroupPresentationRoutes
