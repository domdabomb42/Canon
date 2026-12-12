import Std

namespace CanonLaw.BookII.Canon361

/- Canon 361: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Default extension of term, not equivalence in every context. -/
def holySeeIncludesCuria (curialInstitution : Bool) (contextExcludes : Bool) : Bool :=
  (curialInstitution && (!contextExcludes))

/-- Sufficient local test: fixing contextExcludes = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem holySeeIncludesCuria_blocked (curialInstitution : Bool) :
    holySeeIncludesCuria curialInstitution true = false := by
  cases curialInstitution <;> decide

end CanonLaw.BookII.Canon361
