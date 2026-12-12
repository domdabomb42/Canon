import Std

namespace CanonLaw.BookI.Canon3

/- Canon 3: agreements already entered into by the Apostolic See with nations
   or other political societies. Qualification and the prior force are supplied.
   The result describes effects of this Code only, not all later legislation. -/
structure CodeEffect where
  abrogates : Bool
  derogates : Bool
  continuesAsBefore : Bool
  deriving DecidableEq, Repr

def effect (enteredByApostolicSee politicalCounterparty : Bool)
    (_contraryCodePrescription : Bool) : Option CodeEffect :=
  if enteredByApostolicSee && politicalCounterparty then
    some ⟨false, false, true⟩
  else none

theorem qualifying_preserved (contrary : Bool) :
    effect true true contrary = some ⟨false, false, true⟩ := rfl

theorem contrary_does_not_override (see political : Bool) :
    effect see political true = effect see political false := rfl

theorem no_extension_to_other_parties (contrary : Bool) :
    effect true false contrary = none := rfl

theorem no_extension_to_other_makers (political contrary : Bool) :
    effect false political contrary = none := by cases political <;> rfl

theorem preservation_iff (see political contrary : Bool) :
    effect see political contrary = some ⟨false, false, true⟩ ↔
      see = true ∧ political = true := by
  cases see <;> cases political <;> simp [effect]

end CanonLaw.BookI.Canon3
