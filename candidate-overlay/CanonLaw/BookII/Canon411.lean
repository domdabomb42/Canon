import Std

namespace CanonLaw.BookII.Canon411

/- Canon 411: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Imports age rule of c.401; not automatic loss. -/
def resignationRequest (coadjutorOrAuxiliary : Bool) (age : Nat) : Bool :=
  (coadjutorOrAuxiliary && (decide (age ≥ 75)))

/-- Imports c.401 §2 as well as age rule. -/
def auxiliaryIllHealthResignationRequest (coadjutorOrAuxiliary : Bool) (impairedByHealthOrGraveCause : Bool) : Bool :=
  (coadjutorOrAuxiliary && impairedByHealthOrGraveCause)

/-- Sufficient local test: fixing impairedByHealthOrGraveCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem auxiliaryIllHealthResignationRequest_blocked (coadjutorOrAuxiliary : Bool) :
    auxiliaryIllHealthResignationRequest coadjutorOrAuxiliary false = false := by
  cases coadjutorOrAuxiliary <;> decide

end CanonLaw.BookII.Canon411
