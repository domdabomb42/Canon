import Std

namespace CanonLaw.BookII.Canon427

/- Canon 427: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: no confirmation requirement; profession obligation separate. -/
def obtainsPower (legitimateElection : Bool) (accepted : Bool) : Bool :=
  (legitimateElection && accepted)

/-- Sufficient local test: fixing accepted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem obtainsPower_blocked (legitimateElection : Bool) :
    obtainsPower legitimateElection false = false := by
  cases legitimateElection <;> decide

/-- [p1] Administrator lacks powers excluded by nature or law. -/
def administratorPowerLimit (diocesanAdministrator : Bool) (powerExcludedByNatureOrLaw : Bool) : Bool :=
  (diocesanAdministrator && powerExcludedByNatureOrLaw)

/-- Sufficient local test: fixing powerExcludedByNatureOrLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorPowerLimit_blocked (diocesanAdministrator : Bool) :
    administratorPowerLimit diocesanAdministrator false = false := by
  cases diocesanAdministrator <;> decide

end CanonLaw.BookII.Canon427
