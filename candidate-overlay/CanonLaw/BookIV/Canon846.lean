import Std

namespace CanonLaw.BookIV.Canon846

/- Canon 846: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: no unilateral liturgical additions omissions or alterations. -/
def noUnauthorizedAlteration (liturgicalBookNorm : Bool) (noAuthorityForChange : Bool) : Bool :=
  (liturgicalBookNorm && noAuthorityForChange)

/-- Sufficient local test: fixing noAuthorityForChange = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem noUnauthorizedAlteration_blocked (liturgicalBookNorm : Bool) :
    noUnauthorizedAlteration liturgicalBookNorm false = false := by
  cases liturgicalBookNorm <;> decide

/-- §2: separate own-rite requirement. -/
def ownRiteCelebrationDuty (minister : Bool) (celebratesSacrament : Bool) : Bool :=
  (minister && celebratesSacrament)

/-- Sufficient local test: fixing celebratesSacrament = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ownRiteCelebrationDuty_blocked (minister : Bool) :
    ownRiteCelebrationDuty minister false = false := by
  cases minister <;> decide

end CanonLaw.BookIV.Canon846
