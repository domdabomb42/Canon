import Std

namespace CanonLaw.BookI.Canon70

/- Canon 70: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Grant/denial entrusted to prudent judgment and conscience; outcome not compelled. -/
def executorDiscretion (grantEntrusted : Bool) : Bool :=
  grantEntrusted

end CanonLaw.BookI.Canon70
