import Std

namespace CanonLaw.BookI.Canon27

/- Canon 27: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann23-28_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Marks custom as preferred interpretive evidence; no automatic resolution of ambiguous competing customs. -/
def customInterpretivePriority (establishedRelevantCustom : Bool) : Bool :=
  establishedRelevantCustom

end CanonLaw.BookI.Canon27
