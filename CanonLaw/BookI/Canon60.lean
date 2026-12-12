import Std

namespace CanonLaw.BookI.Canon60

/- Canon 60: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Permission to request, not right to grant. -/
def mayRequest (expresslyProhibited : Bool) : Bool :=
  (!expresslyProhibited)

end CanonLaw.BookI.Canon60
