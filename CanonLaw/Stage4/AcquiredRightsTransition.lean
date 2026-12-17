import CanonLaw.BookI.Canon4
import CanonLaw.Sources.Identity
import CanonLaw.Core.Time

/-! C.4, local witness in
`data/processed/reconciled-candidate-inventory.json`. This typed
transition case reuses the existing Title, Holder and Reading definitions.
The competing relative-clause readings remain explicit. Prior validity,
use, grant and revocation are adjudicated contextual facts, not defaults
from absent reports. -/
namespace CanonLaw.Stage4.AcquiredRightsTransition

open CanonLaw.Ontology
open CanonLaw.BookI.Canon4

structure TransitionTitleCase where
  title : Title
  code : CodeId
  transition : Instant
  effectiveCode : CodeId → Instant → Prop
  actualTransition : effectiveCode code transition
  acquiredRight : Title → Prop
  privilege : Title → Prop
  existedBefore : Title → Instant → Prop
  validBefore : Title → Instant → Prop
  apostolicGrant : Title → Prop
  inUse : Title → Instant → Prop
  priorRevoked : Title → Instant → Prop
  expressCodeRevocation : VersionId → Title → Prop
  selectedRevocation : Option VersionId
  revocationSurveyComplete : Prop

def PrivilegeRoute (c : TransitionTitleCase) : Prop :=
  c.privilege c.title ∧ c.apostolicGrant c.title ∧
  c.inUse c.title c.transition

def RightRoute (reading : Reading) (c : TransitionTitleCase) : Prop :=
  match reading with
  | .independentRights => c.acquiredRight c.title
  | .sharedConditions => c.acquiredRight c.title ∧
      c.apostolicGrant c.title ∧ c.inUse c.title c.transition

def NoExpressRevocation (c : TransitionTitleCase) : Prop :=
  c.revocationSurveyComplete ∧
  ∀ version, c.selectedRevocation = some version →
    ¬ c.expressCodeRevocation version c.title

def ProtectedByCanon4 (reading : Reading)
    (c : TransitionTitleCase) : Prop :=
  c.existedBefore c.title c.transition ∧
  c.validBefore c.title c.transition ∧
  ¬ c.priorRevoked c.title c.transition ∧
  NoExpressRevocation c ∧
  (RightRoute reading c ∨ PrivilegeRoute c)

def IntactByCanon4 (reading : Reading) (c : TransitionTitleCase)
    (outcome : Option Title) : Prop :=
  ProtectedByCanon4 reading c → outcome = some c.title

theorem protected_title_retains_exact_terms
    (reading : Reading) (c : TransitionTitleCase)
    (post : Option Title) (protection : ProtectedByCanon4 reading c)
    (intact : IntactByCanon4 reading c post) :
    post = some c.title := intact protection

theorem express_revocation_blocks_both_readings
    (reading : Reading) (c : TransitionTitleCase)
    (version : VersionId)
    (selected : c.selectedRevocation = some version)
    (express : c.expressCodeRevocation version c.title) :
    ¬ ProtectedByCanon4 reading c := by
  intro protection
  exact protection.2.2.2.1.2 version selected express

theorem shared_conditions_protection_implies_independent_protection
    (c : TransitionTitleCase)
    (protection : ProtectedByCanon4 .sharedConditions c) :
    ProtectedByCanon4 .independentRights c := by
  rcases protection with ⟨prior, valid, notRevoked, noExpress, route⟩
  refine ⟨prior, valid, notRevoked, noExpress, ?_⟩
  rcases route with right | privilege
  · exact Or.inl right.1
  · exact Or.inr privilege

end CanonLaw.Stage4.AcquiredRightsTransition
