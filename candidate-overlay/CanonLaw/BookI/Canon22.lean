import Std

namespace CanonLaw.BookI.Canon22

/- Canon 22: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Canonical reception of civil effects, subject to divine law and contrary canonical provision. -/
def civilEffectsReceived (canonRefers : Bool) (contraryDivine : Bool) (canonOtherwise : Bool) : Bool :=
  (canonRefers && (!contraryDivine) && (!canonOtherwise))

/-- Sufficient local test: fixing canonOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilEffectsReceived_blocked (canonRefers : Bool) (contraryDivine : Bool) :
    civilEffectsReceived canonRefers contraryDivine true = false := by
  cases canonRefers <;> cases contraryDivine <;> decide

end CanonLaw.BookI.Canon22
