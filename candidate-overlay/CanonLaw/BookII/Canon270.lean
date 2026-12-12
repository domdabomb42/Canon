import Std

namespace CanonLaw.BookII.Canon270

/- Canon 270: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Grant only for just cause; refusal requires evident grave cause. -/
def excardinationLiceityGate (justCause : Bool) : Bool :=
  justCause

/-- Restriction on refusal; recourse separate. -/
def refusalGate (evidentGraveCause : Bool) : Bool :=
  evidentGraveCause

/-- [main] Permission to seek recourse; no automatic success. -/
def excardinationRecourseGate (cleric : Bool) (considersWronged : Bool) (acceptingBishop : Bool) : Bool :=
  (cleric && considersWronged && acceptingBishop)

/-- Sufficient local test: fixing acceptingBishop = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem excardinationRecourseGate_blocked (cleric : Bool) (considersWronged : Bool) :
    excardinationRecourseGate cleric considersWronged false = false := by
  cases cleric <;> cases considersWronged <;> decide

end CanonLaw.BookII.Canon270
