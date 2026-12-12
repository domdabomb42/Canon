import Std

namespace CanonLaw.BookI.Canon2

/- Canon 2's preservation rule, relative to the supplied prior legal state.
   The source's "generally" about defining rites is not a universal denial.
   Contrariety requires interpretation and is an input, not string matching.
   None means this rule supplies no conclusion; it does not mean repeal. -/
inductive Conclusion where
  | retainsForce
  deriving DecidableEq, Repr

def preservation (liturgical previouslyInForce contraryToCode : Bool) : Option Conclusion :=
  if liturgical && previouslyInForce && !contraryToCode then some .retainsForce else none

theorem preserved : preservation true true false = some .retainsForce := rfl

theorem contrary_undetermined (liturgical prior : Bool) :
    preservation liturgical prior true = none := by
  cases liturgical <;> cases prior <;> rfl

theorem no_new_force (liturgical contrary : Bool) :
    preservation liturgical false contrary = none := by
  cases liturgical <;> cases contrary <;> rfl

theorem preservation_iff (liturgical prior contrary : Bool) :
    preservation liturgical prior contrary = some .retainsForce ↔
      liturgical = true ∧ prior = true ∧ contrary = false := by
  cases liturgical <;> cases prior <;> cases contrary <;>
    simp [preservation]

end CanonLaw.BookI.Canon2
