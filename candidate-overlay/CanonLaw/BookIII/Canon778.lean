import Std

namespace CanonLaw.BookIII.Canon778

/- Canon 778: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Catechesis in entrusted institutions. -/
def superiorCatechesisDuty (religiousOrSocietySuperior : Bool) (entrustedWork : Bool) : Bool :=
  (religiousOrSocietySuperior && entrustedWork)

/-- Sufficient local test: fixing entrustedWork = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem superiorCatechesisDuty_blocked (religiousOrSocietySuperior : Bool) :
    superiorCatechesisDuty religiousOrSocietySuperior false = false := by
  cases religiousOrSocietySuperior <;> decide

end CanonLaw.BookIII.Canon778
