import Std

namespace CanonLaw.BookII.Canon260

/- Canon 260: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty to obey rector within proper functions and rule. -/
def rectorObedienceDuty (seminaryMember : Bool) (properFunction : Bool) : Bool :=
  (seminaryMember && properFunction)

/-- Sufficient local test: fixing properFunction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rectorObedienceDuty_blocked (seminaryMember : Bool) :
    rectorObedienceDuty seminaryMember false = false := by
  cases seminaryMember <;> decide

end CanonLaw.BookII.Canon260
