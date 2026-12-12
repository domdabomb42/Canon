import Std

namespace CanonLaw.BookII.Canon511

/- Canon 511: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Qualified duty of constitution. -/
def pastoralCouncilDuty (diocese : Bool) (pastoralCircumstancesSuggest : Bool) : Bool :=
  (diocese && pastoralCircumstancesSuggest)

/-- Sufficient local test: fixing pastoralCircumstancesSuggest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastoralCouncilDuty_blocked (diocese : Bool) :
    pastoralCouncilDuty diocese false = false := by
  cases diocese <;> decide

end CanonLaw.BookII.Canon511
