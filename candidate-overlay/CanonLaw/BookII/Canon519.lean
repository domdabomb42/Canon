import Std

namespace CanonLaw.BookII.Canon519

/- Canon 519: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Functions exercised under bishop's authority. -/
def pastoralFunction (pastor : Bool) (entrustedParish : Bool) : Bool :=
  (pastor && entrustedParish)

/-- Sufficient local test: fixing entrustedParish = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastoralFunction_blocked (pastor : Bool) :
    pastoralFunction pastor false = false := by
  cases pastor <;> decide

end CanonLaw.BookII.Canon519
