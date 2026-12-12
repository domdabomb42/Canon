import Std

namespace CanonLaw.BookV.Canon1258

/- Canon 1258: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Book V term includes public juridic person unless context otherwise. -/
def churchTermScope (publicJuridicPerson : Bool) (contextNotContrary : Bool) : Bool :=
  (publicJuridicPerson && contextNotContrary)

/-- Sufficient local test: fixing contextNotContrary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem churchTermScope_blocked (publicJuridicPerson : Bool) :
    churchTermScope publicJuridicPerson false = false := by
  cases publicJuridicPerson <;> decide

end CanonLaw.BookV.Canon1258
