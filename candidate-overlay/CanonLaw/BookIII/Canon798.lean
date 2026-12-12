import Std

namespace CanonLaw.BookIII.Canon798

/- Canon 798: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Alternative education when school option impossible. -/
def outsideSchoolEducationDuty (parent : Bool) (catholicSchoolUnavailable : Bool) : Bool :=
  (parent && catholicSchoolUnavailable)

/-- Sufficient local test: fixing catholicSchoolUnavailable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem outsideSchoolEducationDuty_blocked (parent : Bool) :
    outsideSchoolEducationDuty parent false = false := by
  cases parent <;> decide

/-- [main] Primary duty to entrust children to suitable Catholic education where possible. -/
def catholicSchoolingDuty (parent : Bool) (catholicEducationSchoolPossible : Bool) : Bool :=
  (parent && catholicEducationSchoolPossible)

/-- Sufficient local test: fixing catholicEducationSchoolPossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicSchoolingDuty_blocked (parent : Bool) :
    catholicSchoolingDuty parent false = false := by
  cases parent <;> decide

end CanonLaw.BookIII.Canon798
