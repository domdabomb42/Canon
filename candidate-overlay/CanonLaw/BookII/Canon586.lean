import Std

namespace CanonLaw.BookII.Canon586

/- Canon 586: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: safeguard just autonomy. -/
def autonomyProtectionDuty (localOrdinary : Bool) (institute : Bool) : Bool :=
  (localOrdinary && institute)

/-- Sufficient local test: fixing institute = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem autonomyProtectionDuty_blocked (localOrdinary : Bool) :
    autonomyProtectionDuty localOrdinary false = false := by
  cases localOrdinary <;> decide

/-- [p1] Legitimate autonomy of life/governance and patrimony, not immunity from universal law. -/
def instituteAutonomyRecognition (instituteOfConsecratedLife : Bool) : Bool :=
  instituteOfConsecratedLife

end CanonLaw.BookII.Canon586
