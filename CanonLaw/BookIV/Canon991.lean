import Std

namespace CanonLaw.BookIV.Canon991

/- Canon 991: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Free choice even of other rite. -/
def confessorChoice (legitimatelyApprovedConfessor : Bool) : Bool :=
  legitimatelyApprovedConfessor

end CanonLaw.BookIV.Canon991
