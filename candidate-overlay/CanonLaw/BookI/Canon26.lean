import Std

namespace CanonLaw.BookI.Canon26

/- Canon 26: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann23-28_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duration and heightened barrier for contrary/beyond law; centenary/immemorial legal classifications supplied. Special approval does not by itself defeat the future-custom barrier in this working reading. -/
def durationGate (specialApproval : Bool) (legitimate : Bool) (continuous : Bool) (completedYears : Nat) (futureCustomProhibited : Bool) (centenary : Bool) (immemorial : Bool) : Bool :=
  ((specialApproval || (legitimate && continuous && (decide (completedYears ≥ 30)))) && ((!futureCustomProhibited) || centenary || immemorial))

end CanonLaw.BookI.Canon26
