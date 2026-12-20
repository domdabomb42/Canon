import CanonLaw.Stage4.AdministrativeActs

/-! C.67 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. Priority is for one
identified matter. A stated exception to the earlier-rescript preference
does not by itself prove that the later rescript is valid. -/
namespace CanonLaw.Stage4.RescriptPriorityAndRecourse

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

inductive ScopeBreadth where | particular | general deriving DecidableEq
inductive PreferredRescript where | earlier | later deriving DecidableEq

structure ContraryRescripts where
  earlier : SingularAct
  later : SingularAct
  earlierRescript : earlier.kind = .rescript
  laterRescript : later.kind = .rescript
  distinctAct : earlier.identity ≠ later.identity
  timeOrder : earlier.issuedAt.tick ≤ later.issuedAt.tick
  matter : String
  concerns : ActId → String → Prop
  earlierConcerns : concerns earlier.identity matter
  laterConcerns : concerns later.identity matter
  breadth : ActId → ScopeBreadth
  particularlyExpresses : ActId → String → Prop
  equalSpecificityOn : ActId → ActId → String → Prop
  contraryOn : ActId → ActId → String → Prop
  expresslyMentions : ActId → ActId → Prop
  earlierObtainer : SubjectId
  obtainedBy : ActId → SubjectId → Prop
  earlierObtained : obtainedBy earlier.identity earlierObtainer
  usedAt : ActId → SubjectId → Instant → Prop
  maliceInNonuse : SubjectId → ActId → Prop
  notableNegligenceInNonuse : SubjectId → ActId → Prop

def CulpableEarlierNonuse (c : ContraryRescripts) : Prop :=
  ¬ (∃ t, c.earlier.issuedAt.tick ≤ t.tick ∧
    t.tick ≤ c.later.issuedAt.tick ∧ c.usedAt c.earlier.identity c.earlierObtainer t) ∧
  (c.maliceInNonuse c.earlierObtainer c.earlier.identity ∨
   c.notableNegligenceInNonuse c.earlierObtainer c.earlier.identity)

inductive PriorityByCanon67 (c : ContraryRescripts) :
    PreferredRescript → Prop where
  | earlierParticular :
      c.breadth c.earlier.identity = .particular →
      c.breadth c.later.identity = .general →
      c.particularlyExpresses c.earlier.identity c.matter →
      c.contraryOn c.earlier.identity c.later.identity c.matter →
      PriorityByCanon67 c .earlier
  | laterParticular :
      c.breadth c.later.identity = .particular →
      c.breadth c.earlier.identity = .general →
      c.particularlyExpresses c.later.identity c.matter →
      c.contraryOn c.later.identity c.earlier.identity c.matter →
      PriorityByCanon67 c .later
  | equalBreadthEarlier :
      c.earlier.issuedAt.tick < c.later.issuedAt.tick →
      c.breadth c.earlier.identity = c.breadth c.later.identity →
      c.equalSpecificityOn c.earlier.identity c.later.identity c.matter →
      c.contraryOn c.earlier.identity c.later.identity c.matter →
      ¬ c.expresslyMentions c.later.identity c.earlier.identity →
      ¬ CulpableEarlierNonuse c →
      PriorityByCanon67 c .earlier

theorem particularly_expressed_later_rescript_precedes_general_earlier
    (c : ContraryRescripts)
    (particular : c.breadth c.later.identity = .particular)
    (general : c.breadth c.earlier.identity = .general)
    (expressed : c.particularlyExpresses c.later.identity c.matter)
    (contrary : c.contraryOn c.later.identity c.earlier.identity c.matter) :
    PriorityByCanon67 c .later :=
  .laterParticular particular general expressed contrary

theorem equal_breadth_earlier_rescript_preferred_absent_exceptions
    (c : ContraryRescripts)
    (earlierInTime : c.earlier.issuedAt.tick < c.later.issuedAt.tick)
    (equalBreadth : c.breadth c.earlier.identity = c.breadth c.later.identity)
    (equalSpecificity : c.equalSpecificityOn c.earlier.identity c.later.identity c.matter)
    (contrary : c.contraryOn c.earlier.identity c.later.identity c.matter)
    (notMentioned : ¬ c.expresslyMentions c.later.identity c.earlier.identity)
    (notCulpable : ¬ CulpableEarlierNonuse c) :
    PriorityByCanon67 c .earlier :=
  .equalBreadthEarlier earlierInTime equalBreadth equalSpecificity contrary notMentioned notCulpable

theorem later_express_mention_blocks_equal_breadth_default
    (c : ContraryRescripts)
    (equalBreadth : c.breadth c.earlier.identity = c.breadth c.later.identity)
    (mention : c.expresslyMentions c.later.identity c.earlier.identity) :
    ¬ PriorityByCanon67 c .earlier := by
  intro priority
  cases priority with
  | earlierParticular particular general _ _ =>
      rw [particular, general] at equalBreadth
      cases equalBreadth
  | equalBreadthEarlier _ _ _ _ notMentioned _ => exact notMentioned mention

theorem culpable_nonuse_blocks_equal_breadth_default
    (c : ContraryRescripts)
    (equalBreadth : c.breadth c.earlier.identity = c.breadth c.later.identity)
    (culpable : CulpableEarlierNonuse c) :
    ¬ PriorityByCanon67 c .earlier := by
  intro priority
  cases priority with
  | earlierParticular particular general _ _ =>
      rw [particular, general] at equalBreadth
      cases equalBreadth
  | equalBreadthEarlier _ _ _ _ _ notCulpable => exact notCulpable culpable

structure RescriptValidityDoubt where
  rescript : SingularAct
  isRescript : rescript.kind = .rescript
  doubtAboutValidity : ActId → Prop

inductive RecourseToIssuerByCanon67p3 (c : RescriptValidityDoubt) :
    SubjectId → Prop where
  | doubt :
      c.doubtAboutValidity c.rescript.identity →
      RecourseToIssuerByCanon67p3 c c.rescript.issuer

theorem validity_doubt_directs_recourse_to_actual_issuer
    (c : RescriptValidityDoubt)
    (doubt : c.doubtAboutValidity c.rescript.identity) :
    RecourseToIssuerByCanon67p3 c c.rescript.issuer :=
  .doubt doubt

theorem no_doubt_no_canon67_recourse_route
    (c : RescriptValidityDoubt)
    (noDoubt : ¬ c.doubtAboutValidity c.rescript.identity)
    (authority : SubjectId) :
    ¬ RecourseToIssuerByCanon67p3 c authority := by
  intro route
  cases route with
  | doubt h => exact noDoubt h

end CanonLaw.Stage4.RescriptPriorityAndRecourse
