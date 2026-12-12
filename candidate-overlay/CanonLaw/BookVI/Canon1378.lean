import Std

namespace CanonLaw.BookVI.Canon1378

/- Canon 1378: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: offence ground. -/
def negligentOfficeOffenceGround (culpableNegligence : Bool) (unlawfulOfficeActOrOmission : Bool) (harmOrScandal : Bool) : Bool :=
  (culpableNegligence && unlawfulOfficeActOrOmission && harmOrScandal)

/-- Sufficient local test: fixing harmOrScandal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem negligentOfficeOffenceGround_blocked (culpableNegligence : Bool) (unlawfulOfficeActOrOmission : Bool) :
    negligentOfficeOffenceGround culpableNegligence unlawfulOfficeActOrOmission false = false := by
  cases culpableNegligence <;> cases unlawfulOfficeActOrOmission <;> decide

/-- Residual abuse ground; gravity and repair relevant. -/
def residualOfficeAbuseGround (abusesEcclesiasticalPowerOfficeOrFunction : Bool) (notOtherwiseProvided : Bool) : Bool :=
  (abusesEcclesiasticalPowerOfficeOrFunction && notOtherwiseProvided)

/-- Sufficient local test: fixing notOtherwiseProvided = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residualOfficeAbuseGround_blocked (abusesEcclesiasticalPowerOfficeOrFunction : Bool) :
    residualOfficeAbuseGround abusesEcclesiasticalPowerOfficeOrFunction false = false := by
  cases abusesEcclesiasticalPowerOfficeOrFunction <;> decide

end CanonLaw.BookVI.Canon1378
