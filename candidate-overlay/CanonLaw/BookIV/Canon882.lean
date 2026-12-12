import Std

namespace CanonLaw.BookIV.Canon882

/- Canon 882: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Ministerial validity gate; other validity requirements remain. -/
def ministerValidityGate (bishop : Bool) (priest : Bool) (priestHasFaculty : Bool) : Bool :=
  (bishop || (priest && priestHasFaculty))

/-- Sufficient local test: fixing bishop = false, priestHasFaculty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ministerValidityGate_blocked (priest : Bool) :
    ministerValidityGate false priest false = false := by
  cases priest <;> decide

/-- Sufficient local test: fixing bishop = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ministerValidityGate_sufficient (priest : Bool) (priestHasFaculty : Bool) :
    ministerValidityGate true priest priestHasFaculty = true := by
  cases priest <;> cases priestHasFaculty <;> decide

end CanonLaw.BookIV.Canon882
