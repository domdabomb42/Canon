import Std

namespace CanonLaw.BookII.Canon414

/- Canon 414: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Temporary power limited to period of impediment. -/
def temporaryAdministratorPowers (designatedUnder413 : Bool) (seeImpeded : Bool) : Bool :=
  (designatedUnder413 && seeImpeded)

/-- Sufficient local test: fixing seeImpeded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporaryAdministratorPowers_blocked (designatedUnder413 : Bool) :
    temporaryAdministratorPowers designatedUnder413 false = false := by
  cases designatedUnder413 <;> decide

end CanonLaw.BookII.Canon414
