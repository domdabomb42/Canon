import Std

namespace CanonLaw.BookII.Canon262

/- Canon 262: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Default pastor function of rector/delegate; reservation c.985 supplied. -/
def rectorPastorGate (inSeminary : Bool) (rectorOrDelegate : Bool) (matrimonialMatter : Bool) (exception985 : Bool) : Bool :=
  (inSeminary && rectorOrDelegate && (!matrimonialMatter) && (!exception985))

/-- Sufficient local test: fixing exception985 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rectorPastorGate_blocked (inSeminary : Bool) (rectorOrDelegate : Bool) (matrimonialMatter : Bool) :
    rectorPastorGate inSeminary rectorOrDelegate matrimonialMatter true = false := by
  cases inSeminary <;> cases rectorOrDelegate <;> cases matrimonialMatter <;> decide

/-- [main] Institution exempt from parochial governance; rector's functions qualified separately. -/
def seminaryParochialExemption (seminary : Bool) : Bool :=
  seminary

end CanonLaw.BookII.Canon262
