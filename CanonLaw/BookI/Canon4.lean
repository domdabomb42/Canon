import Std
import CanonLaw.Core.Types
import CanonLaw.BookI.Canon1
import CanonLaw.BookI.Canon2
import CanonLaw.BookI.Canon3

namespace CanonLaw.BookI.Canon4

/- Original 1983 transition only. Inputs are adjudicated legal facts, not
   evidence defaults. No claim about current consolidation or later survival.
   Latin source: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English source: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann1-6_en.html -/
inductive Holder where
  | physical (person : Person)
  | juridic (person : JuridicPerson)
  deriving DecidableEq, Repr

/-- One legally indivisible entitlement, with an opaque identifier for its
    adjudicated content. Origin need not be a particular juridic act. -/
structure Title where
  key : String
  holder : Holder
  origin : Option JuridicAct
  terms : String
  deriving DecidableEq, Repr

/-- Competing readings of the relative clause in the Latin witness.
    `independentRights` is the grammatical working reading, not an authentic
    interpretation. Both readings apply the express exception to both routes. -/
inductive Reading where
  | independentRights | sharedConditions
  deriving DecidableEq, Repr

/-- All fields are classified for the same entitlement and transition.
    `inUse` is juridically adjudicated, not a count of recent exercises.
    `expressRevocation = none` means established absence of an applicable
    express revocation, NOT failure to locate evidence. A reference alone
    cannot establish applicability. `validBefore` includes subsistence at
    the cutoff apart from the separately recorded prior-revocation test. -/
structure Facts where
  title : Title
  acquiredRight : Bool
  privilege : Bool
  beforeTransition : Bool
  validBefore : Bool
  apostolicGrant : Bool
  inUse : Bool
  revokedBefore : Bool
  expressRevocation : Option CanonRef
  contrary : Bool
  deriving Repr

def privilegeRoute (f : Facts) : Prop :=
  f.privilege = true ∧ f.apostolicGrant = true ∧ f.inUse = true

def rightRoute (r : Reading) (f : Facts) : Prop :=
  match r with
  | .independentRights => f.acquiredRight = true
  | .sharedConditions =>
      f.acquiredRight = true ∧ f.apostolicGrant = true ∧ f.inUse = true

def isProtected (r : Reading) (f : Facts) : Prop :=
  f.beforeTransition = true ∧ f.validBefore = true ∧
  f.revokedBefore = false ∧ f.expressRevocation = none ∧
  (rightRoute r f ∨ privilegeRoute f)

instance isProtectedDecidable (r : Reading) (f : Facts) : Decidable (isProtected r f) := by
  cases r <;> unfold isProtected rightRoute privilegeRoute <;> infer_instance

/-- A positive output specifies the unchanged title. None is abstention. -/
def preservation (r : Reading) (f : Facts) : Option Title :=
  if isProtected r f then some f.title else none

/-- An independently supplied post-Code legal state, for the same title and
    the effect of this Code alone. This is a model constraint, not an axiom. -/
def Complies (r : Reading) (f : Facts) (post : Option Title) : Prop :=
  isProtected r f → post = some f.title

theorem output_sound (r : Reading) (f : Facts) (t : Title)
    (h : preservation r f = some t) : isProtected r f ∧ t = f.title := by
  by_cases hp : isProtected r f
  · have he : f.title = t := by simpa [preservation, hp] using h
    exact ⟨hp, he.symm⟩
  · simp [preservation, hp] at h

theorem output_complete (r : Reading) (f : Facts)
    (h : isProtected r f) : preservation r f = some f.title := by
  simp [preservation, h]

/-- The stricter reading cannot protect something the broader reading rejects. -/
theorem shared_implies_independent (f : Facts)
    (h : isProtected .sharedConditions f) : isProtected .independentRights f := by
  rcases h with ⟨ht, hv, hr, he, route⟩
  refine ⟨ht, hv, hr, he, ?_⟩
  cases route with
  | inl hright => exact Or.inl hright.1
  | inr hpriv => exact Or.inr hpriv

/-- For a privilege that is not independently an acquired right, the readings agree. -/
theorem privilege_only_readings_agree (f : Facts) (h : f.acquiredRight = false) :
    isProtected .sharedConditions f ↔ isProtected .independentRights f := by
  simp [isProtected, rightRoute, h]

/-- Mere incompatibility with new legislation is not an express exception. -/
theorem mere_contrariety_irrelevant (r : Reading) (f : Facts) :
    isProtected r {f with contrary := true} ↔ isProtected r {f with contrary := false} := by
  cases r <;> rfl

/-- An applicable express exception defeats both routes, even if they overlap. -/
theorem express_exception_blocks (r : Reading) (f : Facts) (c : CanonRef) :
    preservation r {f with expressRevocation := some c} = none := by
  simp [preservation, isProtected]

theorem prior_revocation_blocks (r : Reading) (f : Facts) :
    preservation r {f with revokedBefore := true} = none := by
  simp [preservation, isProtected]

theorem later_acquisition_not_covered (r : Reading) (f : Facts) :
    preservation r {f with beforeTransition := false} = none := by
  simp [preservation, isProtected]

theorem invalid_prior_title_not_created (r : Reading) (f : Facts) :
    preservation r {f with validBefore := false} = none := by
  simp [preservation, isProtected]

/-- An independently proposed outcome that removes a protected title fails
    the model constraint; this is not a claim of empirical compliance. -/
theorem loss_incompatible (r : Reading) (f : Facts) (h : isProtected r f) :
    ¬ Complies r f none := by
  intro hc
  have he := hc h
  cases he

/-- Protection forbids changing the adjudicated legal content, not just loss. -/
theorem impairment_incompatible (r : Reading) (f : Facts) (t : Title)
    (h : isProtected r f) (different : t.terms ≠ f.title.terms) :
    ¬ Complies r f (some t) := by
  intro hc
  have he : some t = some f.title := hc h
  have ht : t = f.title := Option.some.inj he
  exact different (congrArg Title.terms ht)

/-- In the absence of protection, the rule alone permits both a surviving
    title and a missing title in the abstract outcome domain. Other canons
    may exclude one of these outcomes. This is a genuine two-model witness. -/
theorem abstention_two_models (r : Reading) (f : Facts)
    (h : ¬ isProtected r f) :
    Complies r f none ∧ Complies r f (some f.title) ∧
    (none : Option Title) ≠ some f.title := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    exact (h hp).elim
  · intro _
    rfl
  · intro he
    cases he

/-- Existence of a compliant outcome for every completely classified input. -/
theorem model_satisfiable (r : Reading) (f : Facts) :
    ∃ post : Option Title, Complies r f post := by
  exact ⟨some f.title, fun _ => rfl⟩

/-- A narrowly scoped application of the express privilege-revocation
    clause of original c. 526 §2. The specific contrariety judgment must
    concern the single pastor/moderator rule, not merely another canon.
    An independent title must be represented separately. -/
def apply526 (specificContrariety : Bool) (f : Facts) : Facts :=
  if f.privilege && specificContrariety then
    {f with expressRevocation := some {canon := 526, paragraph := some 2}}
  else f

theorem canon526_exception_blocks (r : Reading) (f : Facts)
    (hp : f.privilege = true) :
    preservation r (apply526 true f) = none := by
  simpa [apply526, hp] using
    (express_exception_blocks r f {canon := 526, paragraph := some 2})

theorem canon526_no_specific_conflict (f : Facts) :
    apply526 false f = f := by
  simp [apply526]

/-- Canon 1 is an external scope gate, not evidence of personal obligation. -/
def scopedProtection {Church : Type} (latin church : Church)
    (r : Reading) (f : Facts) : Prop :=
  CanonLaw.BookI.Canon1.concerns latin church ∧ isProtected r f

theorem outside_scope {Church : Type} (latin church : Church)
    (r : Reading) (f : Facts) (h : church ≠ latin) :
    ¬ scopedProtection latin church r f := by
  intro hs
  exact h hs.1

end CanonLaw.BookI.Canon4
