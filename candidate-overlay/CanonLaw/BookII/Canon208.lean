import Std

namespace CanonLaw.BookII.Canon208

/- Canon 208: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Equality of dignity among faithful; functions and legal competence need not be identical. -/
def equalDignity (faithfulA : Bool) (faithfulB : Bool) : Bool :=
  (faithfulA && faithfulB)

/-- Sufficient local test: fixing faithfulB = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem equalDignity_blocked (faithfulA : Bool) :
    equalDignity faithfulA false = false := by
  cases faithfulA <;> decide

/-- [main] Equality is compatible with differentiated functions. -/
def cooperationDuty (faithful : Bool) (roleAppropriateWork : Bool) : Bool :=
  (faithful && roleAppropriateWork)

/-- Sufficient local test: fixing roleAppropriateWork = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cooperationDuty_blocked (faithful : Bool) :
    cooperationDuty faithful false = false := by
  cases faithful <;> decide

end CanonLaw.BookII.Canon208
