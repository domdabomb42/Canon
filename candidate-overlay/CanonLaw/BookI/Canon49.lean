import Std

namespace CanonLaw.BookI.Canon49

/- Canon 49: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Classification of binding particular command/omission. -/
def singularPrecept (decree : Bool) (direct : Bool) (lawful : Bool) (specificPersons : Bool) (commandsOrForbids : Bool) : Bool :=
  (decree && direct && lawful && specificPersons && commandsOrForbids)

/-- Sufficient local test: fixing commandsOrForbids = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem singularPrecept_blocked (decree : Bool) (direct : Bool) (lawful : Bool) (specificPersons : Bool) :
    singularPrecept decree direct lawful specificPersons false = false := by
  cases decree <;> cases direct <;> cases lawful <;> cases specificPersons <;> decide

end CanonLaw.BookI.Canon49
