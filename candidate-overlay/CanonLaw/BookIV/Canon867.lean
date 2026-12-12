import Std

namespace CanonLaw.BookIV.Canon867

/- Canon 867: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: baptize without delay. -/
def infantEmergencyDuty (infant : Bool) (dangerOfDeath : Bool) : Bool :=
  (infant && dangerOfDeath)

/-- Sufficient local test: fixing dangerOfDeath = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem infantEmergencyDuty_blocked (infant : Bool) :
    infantEmergencyDuty infant false = false := by
  cases infant <;> decide

/-- p1: Duty to arrange baptism in first weeks and contact pastor promptly; exact calendar not reduced to a fixed number. -/
def parentEarlyBaptismDuty (infant : Bool) (parents : Bool) : Bool :=
  (infant && parents)

/-- Sufficient local test: fixing parents = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parentEarlyBaptismDuty_blocked (infant : Bool) :
    parentEarlyBaptismDuty infant false = false := by
  cases infant <;> decide

end CanonLaw.BookIV.Canon867
