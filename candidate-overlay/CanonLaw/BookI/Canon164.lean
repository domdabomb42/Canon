import Std

namespace CanonLaw.BookI.Canon164

/- Canon 164: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Default applicability of following election provisions. -/
def defaultElectionRules (lawOtherwise : Bool) : Bool :=
  (!lawOtherwise)

end CanonLaw.BookI.Canon164
