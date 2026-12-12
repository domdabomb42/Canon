import Std

namespace CanonLaw.BookII.Canon303

/- Canon 303: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Third-order or equivalent classification. -/
def thirdOrderClassification (religiousInstituteSpirit : Bool) (secularLife : Bool) (apostolate : Bool) (perfection : Bool) (higherDirectionOfInstitute : Bool) : Bool :=
  (religiousInstituteSpirit && secularLife && apostolate && perfection && higherDirectionOfInstitute)

/-- Sufficient local test: fixing higherDirectionOfInstitute = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem thirdOrderClassification_blocked (religiousInstituteSpirit : Bool) (secularLife : Bool) (apostolate : Bool) (perfection : Bool) :
    thirdOrderClassification religiousInstituteSpirit secularLife apostolate perfection false = false := by
  cases religiousInstituteSpirit <;> cases secularLife <;> cases apostolate <;> cases perfection <;> decide

end CanonLaw.BookII.Canon303
