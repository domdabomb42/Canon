import Std

namespace CanonLaw.BookII.Canon267

/- Canon 267: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: required letters for inter-particular-church transfer validity. -/
def transferLettersGate (signedExcardination : Bool) (signedIncardination : Bool) : Bool :=
  (signedExcardination && signedIncardination)

/-- Sufficient local test: fixing signedIncardination = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transferLettersGate_blocked (signedExcardination : Bool) :
    transferLettersGate signedExcardination false = false := by
  cases signedExcardination <;> decide

/-- §2: prior excardination not effective before new incardination. -/
def excardinationEffectiveGate (incardinationObtained : Bool) : Bool :=
  incardinationObtained

end CanonLaw.BookII.Canon267
