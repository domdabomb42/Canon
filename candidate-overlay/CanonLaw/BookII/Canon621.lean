import Std

namespace CanonLaw.BookII.Canon621

/- Canon 621: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Definition of province. -/
def provinceGate (groupOfHouses : Bool) (immediatePart : Bool) (commonSuperior : Bool) (canonicalErection : Bool) : Bool :=
  (groupOfHouses && immediatePart && commonSuperior && canonicalErection)

/-- Sufficient local test: fixing canonicalErection = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provinceGate_blocked (groupOfHouses : Bool) (immediatePart : Bool) (commonSuperior : Bool) :
    provinceGate groupOfHouses immediatePart commonSuperior false = false := by
  cases groupOfHouses <;> cases immediatePart <;> cases commonSuperior <;> decide

end CanonLaw.BookII.Canon621
