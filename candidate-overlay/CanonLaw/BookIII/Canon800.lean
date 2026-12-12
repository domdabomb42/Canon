import Std

namespace CanonLaw.BookIII.Canon800

/- Canon 800: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: assistance according to means. -/
def schoolSupportDuty (faithful : Bool) (meansAvailable : Bool) : Bool :=
  (faithful && meansAvailable)

/-- Sufficient local test: fixing meansAvailable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem schoolSupportDuty_blocked (faithful : Bool) :
    schoolSupportDuty faithful false = false := by
  cases faithful <;> decide

/-- [p1] Right to establish and direct schools at any level or discipline. -/
def churchSchoolEstablishmentRight (church : Bool) : Bool :=
  church

end CanonLaw.BookIII.Canon800
