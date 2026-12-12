import Std

namespace CanonLaw.BookIV.Canon1228

/- Canon 1228: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Exception and permission route. -/
def privateChapelCelebrationGate (bishopOwnChapel : Bool) (localOrdinaryPermission : Bool) : Bool :=
  (bishopOwnChapel || localOrdinaryPermission)

/-- Sufficient local test: fixing localOrdinaryPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateChapelCelebrationGate_sufficient (bishopOwnChapel : Bool) :
    privateChapelCelebrationGate bishopOwnChapel true = true := by
  cases bishopOwnChapel <;> decide

end CanonLaw.BookIV.Canon1228
