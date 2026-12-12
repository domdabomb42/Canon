import Std

namespace CanonLaw.BookII.Canon335

/- Canon 335: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Non-innovation rule; special legislation must separately be applied. -/
def innovationProhibited (romanSeeVacant : Bool) (entirelyImpeded : Bool) (governanceInnovation : Bool) : Bool :=
  ((romanSeeVacant || entirelyImpeded) && governanceInnovation)

/-- Sufficient local test: fixing governanceInnovation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem innovationProhibited_blocked (romanSeeVacant : Bool) (entirelyImpeded : Bool) :
    innovationProhibited romanSeeVacant entirelyImpeded false = false := by
  cases romanSeeVacant <;> cases entirelyImpeded <;> decide

/-- Sufficient local test: fixing entirelyImpeded = true, governanceInnovation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem innovationProhibited_sufficient (romanSeeVacant : Bool) :
    innovationProhibited romanSeeVacant true true = true := by
  cases romanSeeVacant <;> decide

/-- Special laws govern vacancy or complete impediment. -/
def vacancySpecialLawDuty (romanSeeVacant : Bool) (orEntirelyImpeded : Bool) : Bool :=
  (romanSeeVacant || orEntirelyImpeded)

/-- Sufficient local test: fixing orEntirelyImpeded = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vacancySpecialLawDuty_sufficient (romanSeeVacant : Bool) :
    vacancySpecialLawDuty romanSeeVacant true = true := by
  cases romanSeeVacant <;> decide

end CanonLaw.BookII.Canon335
