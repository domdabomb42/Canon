import Std

namespace CanonLaw.BookII.Canon386

/- Canon 386: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: duty to transmit doctrine. -/
def doctrinalTeachingDuty (diocesanBishop : Bool) : Bool :=
  diocesanBishop

/-- [p2] Protect faith and unity with legitimate inquiry freedom. -/
def faithIntegrityDuty (diocesanBishop : Bool) : Bool :=
  diocesanBishop

end CanonLaw.BookII.Canon386
