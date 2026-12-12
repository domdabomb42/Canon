import Std

namespace CanonLaw.BookVII.Canon1537

/- Canon 1537: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Judge weighs all circumstances. -/
def extrajudicialConfessionEvaluation (extrajudicialConfessionIntroduced : Bool) : Bool :=
  extrajudicialConfessionIntroduced

end CanonLaw.BookVII.Canon1537
