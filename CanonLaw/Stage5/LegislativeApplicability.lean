import CanonLaw.Versions.Basic
import CanonLaw.Stage4.LawPromulgationAndForce
import CanonLaw.Stage4.TerritorialLawScope
import CanonLaw.Stage4.LawSuccessionAndReception
import CanonLaw.Stage4.DispensationAuthorityAndLimits
import CanonLaw.Stage4.GeneralDecreesAndInstructions
import CanonLaw.Stage4.GovernancePowerKinds

/-! A composition of recorded version evidence and canon-specific judgments.
The four outcomes describe the supplied evidence, not a certified statement
about current law. In particular, an absent finding is not a negative finding.
Cc. 7-9, 11-14, 16-21, 29-30, 85-90, 135 are relevant local rules; the
reviewed source witnesses and their limits are recorded in the Stage 5 report.
-/
namespace CanonLaw.Stage5.LegislativeApplicability

open CanonLaw.Ontology
open CanonLaw.Stage4

inductive Finding where
  | confirmed | excluded | unresolved | contested
  deriving Repr, DecidableEq

/-- A conservative conjunction of independently assessed prerequisites.
Contestation is preserved even when another prerequisite is excluded. -/
def combine (findings : List Finding) : Finding :=
  if findings.contains .contested then .contested
  else if findings.contains .excluded then .excluded
  else if findings.all (· == .confirmed) then .confirmed
  else .unresolved

/-- Recorded selection is one input. Neither `none` nor selection of a
different key certifies that a provision was legally inapplicable. -/
def recordedVersion (history : List CanonLaw.Versions.Version)
    (provision : String) (day : Nat) (key : String) : Finding :=
  match CanonLaw.Versions.select history provision day with
  | some version => if version.key == key then .confirmed else .excluded
  | none => .unresolved

/-- The scope gate is different for universal and particular legislation.
Its arguments are reviewed assessments of the c.11-13 routes, including
traveler and transient exceptions where relevant. -/
def personalTerritorialScope (reach : LawPromulgationAndForce.LawReach)
    (personal universal particular : Finding) : Finding :=
  combine [personal, if reach == .universal then universal else particular]

/-- Each field is an evidence assessment of the named legal prerequisite.
`precedence` covers only a demonstrated c.20 displacement or c.21 unresolved
revocation; `exception` and `dispensation` are matter-specific assessments.
No field is inferred merely from date order or legislative rank. -/
structure Case where
  history : List CanonLaw.Versions.Version
  provision : String
  versionKey : String
  decisionDay : Nat
  promulgation : Finding
  forceAtDecision : Finding
  temporalMatter : Finding
  personalScope : Finding
  reach : LawPromulgationAndForce.LawReach
  universalScope : Finding
  particularScope : Finding
  legislativeCompetence : Finding
  exceptionClear : Finding
  dispensationClear : Finding
  precedenceClear : Finding

def gates (c : Case) : List Finding :=
  [recordedVersion c.history c.provision c.decisionDay c.versionKey,
   c.promulgation, c.forceAtDecision, c.temporalMatter,
   personalTerritorialScope c.reach c.personalScope c.universalScope
     c.particularScope,
   c.legislativeCompetence, c.exceptionClear, c.dispensationClear,
   c.precedenceClear]

def assess (c : Case) : Finding := combine (gates c)

theorem combined_confirmed_requires_all (xs : List Finding)
    (h : combine xs = .confirmed) :
    xs.all (· == .confirmed) = true := by
  unfold combine at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · assumption
      · cases h

theorem all_confirmed_member (xs : List Finding)
    (h : xs.all (· == .confirmed) = true) (gate : Finding)
    (member : gate ∈ xs) : gate = .confirmed := by
  induction xs with
  | nil => cases member
  | cons head tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have headConfirmed : head = .confirmed := by
      simpa using h.1
    simp only [List.mem_cons] at member
    rcases member with same | later
    · exact same ▸ headConfirmed
    · exact ih h.2 later

theorem confirmed_requires_recorded_selection (c : Case)
    (h : assess c = .confirmed) :
    recordedVersion c.history c.provision c.decisionDay c.versionKey =
      .confirmed := by
  have all := combined_confirmed_requires_all (gates c) h
  have first := all_confirmed_member (gates c) all
    (recordedVersion c.history c.provision c.decisionDay c.versionKey)
    (by simp [gates])
  simpa using first

theorem unknown_recorded_version_not_confirmed (c : Case)
    (h : CanonLaw.Versions.select c.history c.provision c.decisionDay = none) :
    assess c ≠ .confirmed := by
  intro confirmed
  have selected := confirmed_requires_recorded_selection c confirmed
  simp [recordedVersion, h] at selected

theorem recorded_unknown_is_unresolved (history : List CanonLaw.Versions.Version)
    (provision : String) (day : Nat) (key : String)
    (h : CanonLaw.Versions.select history provision day = none) :
    recordedVersion history provision day key = .unresolved := by
  simp [recordedVersion, h]

theorem confirmed_requires_each_gate (c : Case)
    (h : assess c = .confirmed) (gate : Finding)
    (member : gate ∈ gates c) : gate = .confirmed := by
  have all := combined_confirmed_requires_all (gates c) h
  exact all_confirmed_member (gates c) all gate member

theorem excluded_gate_blocks_confirmation (c : Case) (gate : Finding)
    (member : gate ∈ gates c) (negative : gate = .excluded) :
    assess c ≠ .confirmed := by
  intro confirmed
  have required := confirmed_requires_each_gate c confirmed gate member
  rw [negative] at required
  cases required

theorem contested_gate_blocks_confirmation (c : Case) (gate : Finding)
    (member : gate ∈ gates c) (conflict : gate = .contested) :
    assess c ≠ .confirmed := by
  intro confirmed
  have required := confirmed_requires_each_gate c confirmed gate member
  rw [conflict] at required
  cases required

/-- A soundness bridge must be supplied by source and factual review. Its
fields are assumptions about this case, and remain visible in every result. -/
structure ReviewedCase where
  caseData : Case
  canon8 : LawPromulgationAndForce.Canon8Case
  canon9 : TemporalLawNorms.TemporalScope
  territory : TerritorialLawScope.TerritorialLawCase
  decisionTime : Instant
  matterTime : Instant
  keyMatches : canon8.version.key = caseData.versionKey
  temporalVersionMatches : canon9.version = canon8.version
  territorialVersionMatches : territory.law = canon8.version
  promulgationSound : caseData.promulgation = .confirmed →
    LawPromulgationAndForce.PromulgatedByCanon8 canon8
  forceSound : caseData.forceAtDecision = .confirmed →
    LawPromulgationAndForce.InForceByCanon8 canon8 decisionTime
  temporalSound : caseData.temporalMatter = .confirmed →
    TemporalLawNorms.WithinCanon9Scope canon9 matterTime
  universalSound : caseData.universalScope = .confirmed →
    TerritorialLawScope.BoundByCanon12p1 territory ∨
      TerritorialLawScope.BoundTransientByCanon13p3 territory
  particularSound : caseData.particularScope = .confirmed →
    TerritorialLawScope.BoundByCanon12p3 territory ∨
      TerritorialLawScope.BoundTravelerByCanon13n1 territory ∨
      TerritorialLawScope.BoundTravelerByCanon13n2 territory ∨
      TerritorialLawScope.BoundTransientByCanon13p3 territory

theorem confirmed_reviewed_case_has_temporal_and_spatial_routes
    (r : ReviewedCase) (h : assess r.caseData = .confirmed) :
    LawPromulgationAndForce.PromulgatedByCanon8 r.canon8 ∧
    LawPromulgationAndForce.InForceByCanon8 r.canon8 r.decisionTime ∧
    TemporalLawNorms.WithinCanon9Scope r.canon9 r.matterTime ∧
    (TerritorialLawScope.BoundByCanon12p1 r.territory ∨
      TerritorialLawScope.BoundByCanon12p3 r.territory ∨
      TerritorialLawScope.BoundTravelerByCanon13n1 r.territory ∨
      TerritorialLawScope.BoundTravelerByCanon13n2 r.territory ∨
      TerritorialLawScope.BoundTransientByCanon13p3 r.territory) := by
  have req := confirmed_requires_each_gate r.caseData h
  have prom := req r.caseData.promulgation (by simp [gates])
  have force := req r.caseData.forceAtDecision (by simp [gates])
  have temporal := req r.caseData.temporalMatter (by simp [gates])
  have scope := req (personalTerritorialScope r.caseData.reach
    r.caseData.personalScope r.caseData.universalScope
    r.caseData.particularScope) (by simp [gates])
  have scopeAll := combined_confirmed_requires_all _ scope
  have scopeGate := all_confirmed_member _ scopeAll
    (if r.caseData.reach == .universal then r.caseData.universalScope
      else r.caseData.particularScope) (by simp)
  constructor
  · exact r.promulgationSound prom
  constructor
  · exact r.forceSound force
  constructor
  · exact r.temporalSound temporal
  · cases reach : r.caseData.reach with
    | universal =>
      have universal : r.caseData.universalScope = .confirmed := by
        simpa [reach] using scopeGate
      rcases r.universalSound universal with ordinary | transient
      · exact Or.inl ordinary
      · exact Or.inr (Or.inr (Or.inr (Or.inr transient)))
    | particular =>
      have particular : r.caseData.particularScope = .confirmed := by
        simpa [reach] using scopeGate
      rcases r.particularSound particular with ordinary | homeTraveler | destinationTraveler | transient
      · exact Or.inr (Or.inl ordinary)
      · exact Or.inr (Or.inr (Or.inl homeTraveler))
      · exact Or.inr (Or.inr (Or.inr (Or.inl destinationTraveler)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr transient)))

/-- These adapters state exactly what a positive local judgment supplies.
They do not construct its converse from a missing proof. -/
theorem canon8_force_support (c : LawPromulgationAndForce.Canon8Case)
    (t : Instant) (h : LawPromulgationAndForce.InForceByCanon8 c t) :
    ∃ start, LawPromulgationAndForce.ForceBeginsByCanon8 c start ∧
      start.tick ≤ t.tick := h

theorem canon9_past_support (s : TemporalLawNorms.TemporalScope)
    (t : Instant) (past : t.tick < s.effectiveFrom.tick)
    (h : TemporalLawNorms.WithinCanon9Scope s t) :
    s.expresslyRetroactive ∧ s.retroactiveMatter t :=
  TemporalLawNorms.past_matter_requires_express_scope s t past h

theorem canon20_protection_blocks_displacement
    (c : LawSuccessionAndReception.LawSuccessionCase)
    (isProtected : LawSuccessionAndReception.ProtectedEarlierLawByCanon20 c) :
    ¬ LawSuccessionAndReception.DisplacedByCanon20 c :=
  fun displaced => displaced.2.1 isProtected

theorem canon21_doubt_does_not_supply_revocation
    (c : LawSuccessionAndReception.RevocationDoubtCase) :
    ¬ LawSuccessionAndReception.DispositionByCanon21 c .presumeRevoked :=
  LawSuccessionAndReception.doubtful_revocation_cannot_be_presumed c

/-- For a general legislative decree, a confirmed competence gate needs an
identified c.29-30 authorization. This does not classify every instrument as
a decree. -/
theorem confirmed_decree_requires_authority
    (c : Case)
    (decree : GeneralDecreesAndInstructions.LegislativeDecreeCase)
    (sound : c.legislativeCompetence = .confirmed →
      GeneralDecreesAndInstructions.LawProperByCanon29 decree)
    (h : assess c = .confirmed) :
    GeneralDecreesAndInstructions.LawProperByCanon29 decree := by
  apply sound
  exact confirmed_requires_each_gate c h c.legislativeCompetence
    (by simp [gates])

/-- A proven lower-rank conflict is a negative competence assessment for
that act; rank by itself does not produce a precedence decision. -/
theorem higher_law_conflict_blocks_legislative_route
    (c : GovernancePowerKinds.LegislativeExerciseCase)
    (higher : VersionId)
    (lower : c.rank = .lower)
    (applies : c.higherLawApplies higher c.law c.event.occurredAt)
    (conflict : c.contraryToHigherLaw c.law higher) :
    GovernancePowerKinds.InvalidLegislativeExerciseByCanon135p2 c :=
  GovernancePowerKinds.higher_law_conflict_invalidates_lower_legislative_act
    c higher lower applies conflict

end CanonLaw.Stage5.LegislativeApplicability
