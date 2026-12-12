import Std

namespace CanonLaw.BookII.Canon405

/- Canon 405: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: substitution for absent or impeded bishop. -/
def substitutionFunction (coadjutorOrSpecialAuxiliary : Bool) (bishopAbsentOrImpeded : Bool) : Bool :=
  (coadjutorOrSpecialAuxiliary && bishopAbsentOrImpeded)

/-- Sufficient local test: fixing bishopAbsentOrImpeded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem substitutionFunction_blocked (coadjutorOrSpecialAuxiliary : Bool) :
    substitutionFunction coadjutorOrSpecialAuxiliary false = false := by
  cases coadjutorOrSpecialAuxiliary <;> decide

/-- [p1] Rights and duties from canons and appointment letter, not identical across offices. -/
def appointmentLetterRightsDuties (coadjutorOrAuxiliary : Bool) : Bool :=
  coadjutorOrAuxiliary

end CanonLaw.BookII.Canon405
