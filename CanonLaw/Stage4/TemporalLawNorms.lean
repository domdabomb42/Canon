import CanonLaw.Core.Coherence
import CanonLaw.Sources.Identity

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
cc.7 and 9. Establishment, temporal scope and actual force are distinct. -/
namespace CanonLaw.Stage4.TemporalLawNorms

open CanonLaw.Ontology

/-- Promulgation is a supplied public event tied to a particular legislative
version. Event occurrence is checked in the same coherent factual model. -/
structure PromulgationContext where
  facts : CoherentFacts
  instrumentOf : VersionId → InstrumentId → Prop
  publiclyPromulgates : InstrumentId → EventId → Prop

def PromulgatedAt (c : PromulgationContext) (v : VersionId) (t : Instant) : Prop :=
  ∃ instrument event, c.instrumentOf v instrument ∧
    c.publiclyPromulgates instrument event ∧ c.facts.facts.eventOccurred event t

/-- C.7's establishment effect persists after the promulgation event. This
does not assert that the law has entered into force at the later instant. -/
def EstablishedBy (c : PromulgationContext) (v : VersionId) (t : Instant) : Prop :=
  ∃ promulgatedTime, PromulgatedAt c v promulgatedTime ∧
    promulgatedTime.tick ≤ t.tick

theorem promulgation_establishes_version (c : PromulgationContext)
    (v : VersionId) (instrument : InstrumentId) (event : EventId)
    (t : Instant) (belongs : c.instrumentOf v instrument)
    (publication : c.publiclyPromulgates instrument event)
    (occurred : c.facts.facts.eventOccurred event t)
    (later : Instant) (order : t.tick ≤ later.tick) :
    EstablishedBy c v later :=
  ⟨t, ⟨instrument, event, belongs, publication, occurred⟩, order⟩

theorem no_prior_promulgation_does_not_establish (c : PromulgationContext)
    (v : VersionId) (t : Instant)
    (noneOccurred : ∀ instrument event issueTime,
      c.instrumentOf v instrument → c.publiclyPromulgates instrument event →
        issueTime.tick ≤ t.tick →
        ¬ c.facts.facts.eventOccurred event issueTime) :
    ¬ EstablishedBy c v t := by
  intro established
  rcases established with ⟨issueTime, ⟨instrument, event, belongs, publication,
    occurred⟩, order⟩
  exact noneOccurred instrument event issueTime belongs publication order occurred

theorem established_status_persists (c : PromulgationContext)
    (v : VersionId) (earlier later : Instant)
    (established : EstablishedBy c v earlier)
    (order : earlier.tick ≤ later.tick) : EstablishedBy c v later := by
  rcases established with ⟨issueTime, promulgated, before⟩
  exact ⟨issueTime, promulgated, Nat.le_trans before order⟩

theorem promulgation_event_time_coherent (c : PromulgationContext)
    (e : EventId) (t u : Instant)
    (atT : c.facts.facts.eventOccurred e t)
    (atU : c.facts.facts.eventOccurred e u) : t = u :=
  event_unique c.facts e t u atT atU

/-- An explicit retroactivity clause may cover only part of the past.
`retroactiveMatter` supplies that stated scope; it is not inferred from a
generic declaration of retroactivity. -/
structure TemporalScope where
  version : VersionId
  effectiveFrom : Instant
  expresslyRetroactive : Prop
  matter : String
  retroactiveMatterFor : VersionId → String → Instant → Prop

def TemporalScope.retroactiveMatter (s : TemporalScope) (t : Instant) : Prop :=
  s.retroactiveMatterFor s.version s.matter t

def WithinCanon9Scope (s : TemporalScope) (matterTime : Instant) : Prop :=
  s.effectiveFrom.tick ≤ matterTime.tick ∨
    (s.expresslyRetroactive ∧ s.retroactiveMatter matterTime)

theorem future_matter_within_canon9_scope (s : TemporalScope) (t : Instant)
    (future : s.effectiveFrom.tick ≤ t.tick) : WithinCanon9Scope s t :=
  Or.inl future

theorem past_matter_requires_express_scope (s : TemporalScope) (t : Instant)
    (past : t.tick < s.effectiveFrom.tick)
    (included : WithinCanon9Scope s t) :
    s.expresslyRetroactive ∧ s.retroactiveMatter t := by
  rcases included with future | expressly
  · exact False.elim ((Nat.not_le_of_gt past) future)
  · exact expressly

theorem nonretroactive_law_excludes_past (s : TemporalScope) (t : Instant)
    (past : t.tick < s.effectiveFrom.tick)
    (noExpress : ¬ s.expresslyRetroactive) :
    ¬ WithinCanon9Scope s t := by
  intro included
  exact noExpress (past_matter_requires_express_scope s t past included).1

theorem express_clause_does_not_cover_unstated_past (s : TemporalScope)
    (t : Instant) (past : t.tick < s.effectiveFrom.tick)
    (outside : ¬ s.retroactiveMatter t) :
    ¬ WithinCanon9Scope s t := by
  intro included
  exact outside (past_matter_requires_express_scope s t past included).2

end CanonLaw.Stage4.TemporalLawNorms
