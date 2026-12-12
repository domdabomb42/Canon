import Std

namespace CanonLaw.BookII.Canon477

/- Canon 477: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: fixed appointment term. -/
def fixedTermDuty (episcopalVicar : Bool) (notAuxiliary : Bool) : Bool :=
  (episcopalVicar && notAuxiliary)

/-- Sufficient local test: fixing notAuxiliary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fixedTermDuty_blocked (episcopalVicar : Bool) :
    fixedTermDuty episcopalVicar false = false := by
  cases episcopalVicar <;> decide

/-- [p2] Temporary replacement allowed. -/
def substituteVicarGate (diocesanBishop : Bool) (vicarAbsentOrImpeded : Bool) : Bool :=
  (diocesanBishop && vicarAbsentOrImpeded)

/-- Sufficient local test: fixing vicarAbsentOrImpeded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem substituteVicarGate_blocked (diocesanBishop : Bool) :
    substituteVicarGate diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon477
