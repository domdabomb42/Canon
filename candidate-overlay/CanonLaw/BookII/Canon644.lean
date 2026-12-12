import Std

namespace CanonLaw.BookII.Canon644

/- Canon 644: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Liceity prohibition; not stated invalidity. -/
def admissionProhibited (secularCleric : Bool) (ordinaryConsulted : Bool) (unpayableDebts : Bool) : Bool :=
  ((secularCleric && (!ordinaryConsulted)) || unpayableDebts)

/-- Sufficient local test: fixing ordinaryConsulted = true, unpayableDebts = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem admissionProhibited_blocked (secularCleric : Bool) :
    admissionProhibited secularCleric true false = false := by
  cases secularCleric <;> decide

/-- Sufficient local test: fixing unpayableDebts = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem admissionProhibited_sufficient (secularCleric : Bool) (ordinaryConsulted : Bool) :
    admissionProhibited secularCleric ordinaryConsulted true = true := by
  cases secularCleric <;> cases ordinaryConsulted <;> decide

end CanonLaw.BookII.Canon644
