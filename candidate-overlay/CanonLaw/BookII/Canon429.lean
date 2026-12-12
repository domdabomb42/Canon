import Std

namespace CanonLaw.BookII.Canon429

/- Canon 429: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Residence and c.388 Mass obligation. -/
def residenceDuty (diocesanAdministrator : Bool) : Bool :=
  diocesanAdministrator

/-- [main] Incorporates c.388, distinct from residency. -/
def administratorMassDuty (diocesanAdministrator : Bool) (massForPeopleDueUnder388 : Bool) : Bool :=
  (diocesanAdministrator && massForPeopleDueUnder388)

/-- Sufficient local test: fixing massForPeopleDueUnder388 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorMassDuty_blocked (diocesanAdministrator : Bool) :
    administratorMassDuty diocesanAdministrator false = false := by
  cases diocesanAdministrator <;> decide

end CanonLaw.BookII.Canon429
