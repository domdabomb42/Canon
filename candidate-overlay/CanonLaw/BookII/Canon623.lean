import Std

namespace CanonLaw.BookII.Canon623

/- Canon 623: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No invented universal time threshold. -/
def superiorValidityGate (perpetualOrDefinitiveProfession : Bool) (properMinimumElapsed : Bool) : Bool :=
  (perpetualOrDefinitiveProfession && properMinimumElapsed)

/-- Sufficient local test: fixing properMinimumElapsed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem superiorValidityGate_blocked (perpetualOrDefinitiveProfession : Bool) :
    superiorValidityGate perpetualOrDefinitiveProfession false = false := by
  cases perpetualOrDefinitiveProfession <;> decide

end CanonLaw.BookII.Canon623
