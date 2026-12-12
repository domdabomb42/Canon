import Std

namespace CanonLaw.BookI.Canon98

/- Canon 98: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: age-based rule, subject to other legal limitations including c.99; not absolute capacity. -/
def majorFullExerciseRule (major : Bool) : Bool :=
  major

/-- §2: parental/guardian authority unless exempt on specific matter. -/
def minorSubjectToGuardian (minor : Bool) (divineOrCanonExemption : Bool) : Bool :=
  (minor && (!divineOrCanonExemption))

/-- Sufficient local test: fixing divineOrCanonExemption = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem minorSubjectToGuardian_blocked (minor : Bool) :
    minorSubjectToGuardian minor true = false := by
  cases minor <;> decide

/-- §2: civil norms for guardian appointment/power subject to stated overrides. -/
def civilGuardianRules (canonOtherwise : Bool) (bishopAppointsOtherJustCause : Bool) : Bool :=
  ((!canonOtherwise) && (!bishopAppointsOtherJustCause))

/-- Sufficient local test: fixing bishopAppointsOtherJustCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilGuardianRules_blocked (canonOtherwise : Bool) :
    civilGuardianRules canonOtherwise true = false := by
  cases canonOtherwise <;> decide

/-- §2: bishop's appointment of another guardian under stated conditions. -/
def bishopGuardianException (diocesanBishop : Bool) (particularCase : Bool) (justCause : Bool) (otherGuardianAppointed : Bool) : Bool :=
  (diocesanBishop && particularCase && justCause && otherGuardianAppointed)

/-- Sufficient local test: fixing otherGuardianAppointed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopGuardianException_blocked (diocesanBishop : Bool) (particularCase : Bool) (justCause : Bool) :
    bishopGuardianException diocesanBishop particularCase justCause false = false := by
  cases diocesanBishop <;> cases particularCase <;> cases justCause <;> decide

end CanonLaw.BookI.Canon98
