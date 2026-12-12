import Std

namespace CanonLaw.BookIV.Canon843

/- Canon 843: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ministers cannot deny sacraments when conditions hold. -/
def nonDenialDuty (appropriateRequest : Bool) (properlyDisposed : Bool) (notProhibited : Bool) : Bool :=
  (appropriateRequest && properlyDisposed && notProhibited)

/-- Sufficient local test: fixing notProhibited = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonDenialDuty_blocked (appropriateRequest : Bool) (properlyDisposed : Bool) :
    nonDenialDuty appropriateRequest properlyDisposed false = false := by
  cases appropriateRequest <;> cases properlyDisposed <;> decide

/-- §2: preparation under competent norms. -/
def preparationDuty (pastorOrFaithful : Bool) (responsibleFunction : Bool) (sacramentApplicant : Bool) : Bool :=
  (pastorOrFaithful && responsibleFunction && sacramentApplicant)

/-- Sufficient local test: fixing sacramentApplicant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preparationDuty_blocked (pastorOrFaithful : Bool) (responsibleFunction : Bool) :
    preparationDuty pastorOrFaithful responsibleFunction false = false := by
  cases pastorOrFaithful <;> cases responsibleFunction <;> decide

end CanonLaw.BookIV.Canon843
