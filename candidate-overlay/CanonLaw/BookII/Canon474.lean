import Std

namespace CanonLaw.BookII.Canon474

/- Canon 474: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Explicit signature validity requirement. -/
def signatureGate (juridicEffect : Bool) (ordinarySigned : Bool) (chancellorOrNotarySigned : Bool) : Bool :=
  (juridicEffect && ordinarySigned && chancellorOrNotarySigned)

/-- Sufficient local test: fixing chancellorOrNotarySigned = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem signatureGate_blocked (juridicEffect : Bool) (ordinarySigned : Bool) :
    signatureGate juridicEffect ordinarySigned false = false := by
  cases juridicEffect <;> cases ordinarySigned <;> decide

/-- [main] Information duty separate from validity signatures. -/
def curialActInformModeratorDuty (chancellor : Bool) (curialJuridicalAct : Bool) : Bool :=
  (chancellor && curialJuridicalAct)

/-- Sufficient local test: fixing curialJuridicalAct = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem curialActInformModeratorDuty_blocked (chancellor : Bool) :
    curialActInformModeratorDuty chancellor false = false := by
  cases chancellor <;> decide

end CanonLaw.BookII.Canon474
