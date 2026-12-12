import Std

namespace CanonLaw.BookII.Canon315

/- Canon 315: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Own initiative subject to higher direction. -/
def initiativeGate (publicAssociation : Bool) (inKeepingWithCharacter : Bool) (accordingToStatutes : Bool) : Bool :=
  (publicAssociation && inKeepingWithCharacter && accordingToStatutes)

/-- Sufficient local test: fixing accordingToStatutes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem initiativeGate_blocked (publicAssociation : Bool) (inKeepingWithCharacter : Bool) :
    initiativeGate publicAssociation inKeepingWithCharacter false = false := by
  cases publicAssociation <;> cases inKeepingWithCharacter <;> decide

end CanonLaw.BookII.Canon315
