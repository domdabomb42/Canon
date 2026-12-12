import Std

namespace CanonLaw.BookII.Canon610

/- Canon 610: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: necessary erection condition. -/
def needsProvisionGate (prudentlyAdequateProvision : Bool) : Bool :=
  prudentlyAdequateProvision

/-- [p1] Prudent assessment of conditions for institute life. -/
def religiousHousePastoralBenefitGate (erectingHouse : Bool) (churchBenefit : Bool) (instituteBenefit : Bool) (conditionsForLife : Bool) : Bool :=
  (erectingHouse && churchBenefit && instituteBenefit && conditionsForLife)

/-- Sufficient local test: fixing conditionsForLife = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousHousePastoralBenefitGate_blocked (erectingHouse : Bool) (churchBenefit : Bool) (instituteBenefit : Bool) :
    religiousHousePastoralBenefitGate erectingHouse churchBenefit instituteBenefit false = false := by
  cases erectingHouse <;> cases churchBenefit <;> cases instituteBenefit <;> decide

end CanonLaw.BookII.Canon610
