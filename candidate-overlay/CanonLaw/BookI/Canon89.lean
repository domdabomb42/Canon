import Std

namespace CanonLaw.BookI.Canon89

/- Canon 89: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Express power required for universal/particular law; grant scope externally supplied. -/
def clericMayDispense (pastorPresbyterOrDeacon : Bool) (expressGrant : Bool) : Bool :=
  (pastorPresbyterOrDeacon && expressGrant)

/-- Sufficient local test: fixing expressGrant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericMayDispense_blocked (pastorPresbyterOrDeacon : Bool) :
    clericMayDispense pastorPresbyterOrDeacon false = false := by
  cases pastorPresbyterOrDeacon <;> decide

end CanonLaw.BookI.Canon89
