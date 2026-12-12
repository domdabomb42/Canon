import CanonLaw.BookI.Canon4

open CanonLaw
open CanonLaw.BookI.Canon4

namespace Canon4Tests

/-- Synthetic, not an assertion about an actual historical grant. -/
def baseline : Facts := {
  title := { key := "test-title", holder := .physical ⟨"test-person"⟩,
             origin := some ⟨"test-grant"⟩, terms := "full benefit" }
  acquiredRight := false
  privilege := true
  beforeTransition := true
  validBefore := true
  apostolicGrant := true
  inUse := true
  revokedBefore := false
  expressRevocation := none
  contrary := false
}

-- Both holder types and both routes are inhabited.
example : isProtected .sharedConditions baseline := by decide
example : isProtected .independentRights
    {baseline with title := {baseline.title with holder := .juridic ⟨"test-entity"⟩}} := by decide

-- Each failure of a privilege-only gate removes the guarantee.
example : ¬ isProtected .independentRights {baseline with apostolicGrant := false} := by decide
example : ¬ isProtected .independentRights {baseline with inUse := false} := by decide
example : ¬ isProtected .independentRights {baseline with revokedBefore := true} := by decide
example : ¬ isProtected .independentRights {baseline with beforeTransition := false} := by decide
example : ¬ isProtected .independentRights {baseline with validBefore := false} := by decide
example : ¬ isProtected .independentRights {baseline with privilege := false} := by decide

-- c. 526 §2 is a real express clause. Applicability is hypothetical here.
def revoked526 : Facts := apply526 true {baseline with contrary := true}
example : ¬ isProtected .independentRights revoked526 := by decide
example : ¬ isProtected .sharedConditions {revoked526 with acquiredRight := true} := by decide

-- A non-apostolic acquired right distinguishes the two readings.
def localRight : Facts := {baseline with acquiredRight := true, privilege := false,
  apostolicGrant := false}
example : isProtected .independentRights localRight ∧
    ¬ isProtected .sharedConditions localRight := by decide

-- Non-use can also distinguish the readings, for a subsisting acquired right.
example : isProtected .independentRights {baseline with acquiredRight := true, inUse := false} ∧
    ¬ isProtected .sharedConditions {baseline with acquiredRight := true, inUse := false} := by decide

-- Countermodels for non-use: no guarantee does not imply extinction.
example : Complies .independentRights {baseline with inUse := false} none ∧
    Complies .independentRights {baseline with inUse := false} (some baseline.title) := by
  constructor
  · intro h
    have hn : ¬ isProtected .independentRights {baseline with inUse := false} := by decide
    exact (hn h).elim
  · intro _
    rfl

-- A fully qualifying title must not be diminished.
example : ¬ Complies .sharedConditions baseline
    (some {baseline.title with terms := "reduced benefit"}) := by
  apply impairment_incompatible
  · decide
  · decide

-- Canon 2 can abstain on a contrary liturgical law while Canon 4 protects
-- a distinct title associated with that law. Neither implies the other.
example : CanonLaw.BookI.Canon2.preservation true true true = none ∧
    isProtected .sharedConditions {baseline with contrary := true} := by
  constructor
  · rfl
  · decide

-- Canon 3 protects an agreement; Canon 4's exception concerns a title.
-- The outputs are about distinct legal objects, not opposite truth values.
example : CanonLaw.BookI.Canon3.effect true true true = some ⟨false, false, true⟩ ∧
    ¬ isProtected .sharedConditions revoked526 := by
  constructor
  · rfl
  · decide

-- Scope is not age or personal capacity: no age test is introduced here.
example : ¬ scopedProtection (0 : Nat) 1 .sharedConditions baseline := by
  apply outside_scope
  decide

end Canon4Tests
