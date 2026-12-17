import CanonLaw

open CanonLaw.Ontology
open CanonLaw.Ontology.FoundationAdapters
open CanonLaw.Ontology.Stage3GPilots
open CanonLaw.Ontology.Stage3IRemediation

-- Raw syntax still counts a repeated path; validation rejects it.
example (a : PhysicalPersonId) :
    kinshipMeasure (.direct a [a]) = (.direct, 2) := rfl

example (v : ValidatedLine) (a : PhysicalPersonId)
    (h : v.line = .direct a [a]) : False :=
  repeated_direct_node_rejected v a h

example (v : ValidatedLine) (a b : PhysicalPersonId)
    (h : v.line = .collateral a [] a [b]) : False :=
  overlapping_collateral_rejected v a b h

example (v : ValidatedLine) (a b : PhysicalPersonId)
    (ab : v.Parent a b) (ba : v.Parent b a) : False :=
  parent_cycle_rejected v a b ab ba

example (v : ValidatedLine) (a b c : PhysicalPersonId)
    (ab : v.Parent a b) (bc : v.Parent b c)
    (ca : v.Parent c a) : False :=
  three_edge_cycle_rejected v a b c ab bc ca

example (m : FactualModel) (e : TypedEvidenceModel)
    (positiveSound : ∀ f, e.accepted f → f.polarity = .positive → f.content.holds m)
    (negativeSound : ∀ f, e.accepted f → f.polarity = .negative → ¬ f.content.holds m)
    (positive negative : FactualFinding)
    (same : positive.content = negative.content)
    (hp : positive.polarity = .positive) (hn : negative.polarity = .negative)
    (ap : e.accepted positive) (an : e.accepted negative) : False :=
  contradictory_accepted_findings_not_both_sound m e positiveSound negativeSound
    positive negative same hp hn ap an

example (m : FactualModel) (p : CanonLaw.Person) (t : Instant) :
    roleAtPartial m ⟨p, .bishop⟩ t = none :=
  unsupported_role_unresolved m p t

example (a b : EvidenceItem) :
    let c := positiveMarriageCase
    let claim := FactualClaim.participant c.act.id (.physical c.parties.1) .actor
    c.typedEvidence.reported ⟨a, claim, .positive⟩ ∧
    c.typedEvidence.reported ⟨b, claim, .negative⟩ ∧
    claim.holds c.model.facts :=
  concrete_marriage_typed_evidence a b

example (p : PenalCase) (a : AgeCase)
    (hp : p.accused = a.person) (ht : p.instant = a.instant)
    (hm : p.model = a.model) (h16 : 16 ≤ a.age.completedYears)
    (h18 : a.age.completedYears < 18) :
    CanonLaw.BookI.Canon97.minor p.age.completedYears = true ∧
    CanonLaw.BookI.Canon98.minorSubjectToGuardian
      (CanonLaw.BookI.Canon97.minor p.age.completedYears) false = true ∧
    CanonLaw.BookVI.Canon1324.minorMitigation p.age.completedYears = true :=
  shared_minor_age_local_gates p a hp ht hm h16 h18
