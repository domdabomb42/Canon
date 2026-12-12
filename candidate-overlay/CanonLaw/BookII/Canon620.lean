import Std

namespace CanonLaw.BookII.Canon620

/- Canon 620: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Enumerated category; analogous offices separate. -/
def majorSuperiorCategory (governsInstitute : Bool) (provinceOrEquivalent : Bool) (autonomousHouse : Bool) (vicarOfSuchSuperior : Bool) : Bool :=
  (governsInstitute || provinceOrEquivalent || autonomousHouse || vicarOfSuchSuperior)

/-- Sufficient local test: fixing vicarOfSuchSuperior = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem majorSuperiorCategory_sufficient (governsInstitute : Bool) (provinceOrEquivalent : Bool) (autonomousHouse : Bool) :
    majorSuperiorCategory governsInstitute provinceOrEquivalent autonomousHouse true = true := by
  cases governsInstitute <;> cases provinceOrEquivalent <;> cases autonomousHouse <;> decide

end CanonLaw.BookII.Canon620
