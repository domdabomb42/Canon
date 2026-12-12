import Std

namespace CanonLaw.BookIV.Canon1187

/- Canon 1187: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Only recognized saints or blesseds publicly venerated. -/
def publicVenerationGate (listedAsSaintOrBlessed : Bool) : Bool :=
  listedAsSaintOrBlessed

end CanonLaw.BookIV.Canon1187
