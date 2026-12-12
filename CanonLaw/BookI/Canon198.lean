import Std

namespace CanonLaw.BookI.Canon198

/- Canon 198: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann197-199_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Necessary good faith for ordinary prescription; penal prescription reservation c.1362. -/
def ordinaryGoodFaithGate (goodFaithThroughout : Bool) : Bool :=
  goodFaithThroughout

end CanonLaw.BookI.Canon198
