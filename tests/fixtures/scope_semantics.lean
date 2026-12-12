import CanonLaw.BookI.Canon1
import CanonLaw.BookI.Canon2
import CanonLaw.BookI.Canon3

-- Independent finite church domain: no enumeration of actual churches implied.
example : CanonLaw.BookI.Canon1.concerns (0 : Nat) 0 := by
  unfold CanonLaw.BookI.Canon1.concerns
  decide
example : ¬ CanonLaw.BookI.Canon1.concerns (0 : Nat) 1 := by
  unfold CanonLaw.BookI.Canon1.concerns
  decide

-- No false converse: lack of a preservation conclusion is not abrogation.
#guard CanonLaw.BookI.Canon2.preservation true true false == some .retainsForce
#guard CanonLaw.BookI.Canon2.preservation true true true == none
#guard CanonLaw.BookI.Canon2.preservation true false false == none
#guard CanonLaw.BookI.Canon2.preservation false true false == none

-- An otherwise qualifying agreement is preserved even with contrary Code text.
#guard CanonLaw.BookI.Canon3.effect true true true == some ⟨false, false, true⟩
#guard CanonLaw.BookI.Canon3.effect true true false == some ⟨false, false, true⟩
#guard CanonLaw.BookI.Canon3.effect false true true == none
#guard CanonLaw.BookI.Canon3.effect true false false == none
