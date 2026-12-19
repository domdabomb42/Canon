import CanonLaw.Core.Identity
import CanonLaw.BookIV.Canon842
import CanonLaw.BookVII.ProceduralRules

/-! Stage 7 bridge: a person’s baptismal status is shared across sacramental
and procedural contexts without making their legal effects interchangeable.
The status correspondence below is an explicit case fact, not an inferred
source or factual judgment. -/
namespace CanonLaw.Stage7.SacramentalProcedure

open CanonLaw.Ontology

structure PersonBaptismCase where
  person : PhysicalPersonId
  baptized : Bool
  proceduralStatus : CanonLaw.BookVII.ProceduralRules.BaptismalStatus
  statusCorrespondsToPerson :
    (baptized = true → proceduralStatus = .baptized) ∧
    (baptized = false → proceduralStatus = .unbaptized)

def MayBringCanonicalAction (p : PersonBaptismCase) : Bool :=
  CanonLaw.BookVII.ProceduralRules.mayBringCanonicalAction p.proceduralStatus

def OtherSacramentValidityGate (p : PersonBaptismCase) : Bool :=
  CanonLaw.BookIV.Canon842.otherSacramentValidityGate p.baptized

/-- For one identified person, the unbaptized classification leaves the
judicial-action route available while failing the separate validity gate for
reception of another sacrament. -/
theorem unbaptized_person_may_act_without_other_sacrament_validity
    (p : PersonBaptismCase) (unbaptized : p.baptized = false) :
    MayBringCanonicalAction p = true ∧
      OtherSacramentValidityGate p = false ∧
      p.proceduralStatus = .unbaptized := by
  have status := p.statusCorrespondsToPerson.2 unbaptized
  exact ⟨rfl, by simp [OtherSacramentValidityGate,
    CanonLaw.BookIV.Canon842.otherSacramentValidityGate, unbaptized], status⟩

/-- A case with mismatched status evidence cannot pass the explicit coherence
gate; no baptismal fact is inferred from the procedural result alone. -/
theorem contradictory_baptism_status_is_rejected
    (p : PersonBaptismCase) (unbaptized : p.baptized = false)
    (claimsBaptized : p.proceduralStatus = .baptized) : False := by
  have status := p.statusCorrespondsToPerson.2 unbaptized
  rw [claimsBaptized] at status
  cases status

end CanonLaw.Stage7.SacramentalProcedure
