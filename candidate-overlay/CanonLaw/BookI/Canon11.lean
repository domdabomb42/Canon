import Std

namespace CanonLaw.BookI.Canon11

/- Canon 11: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Merely ecclesiastical law; alternative age rule may raise or lower threshold. No other scope judgment inferred. -/
def personalBindingGate (baptizedCatholic : Bool) (received : Bool) (sufficientReason : Bool) (completedYears : Nat) (expressAgeRule : Bool) (overrideSatisfied : Bool) : Bool :=
  ((baptizedCatholic || received) && sufficientReason && (((!expressAgeRule) && (decide (completedYears ≥ 7))) || (expressAgeRule && overrideSatisfied)))

end CanonLaw.BookI.Canon11
