import Std

namespace CanonLaw.BookVII.Canon1663

/- Canon 1663: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: may attend examination. -/
def oralHearingPresenceRight (partyOrAdvocate : Bool) : Bool :=
  partyOrAdvocate

/-- p1: Collect proofs at hearing subject to tribunal assistance 1418. -/
def oralHearingProofCollectionDuty (oralHearing : Bool) : Bool :=
  oralHearing

end CanonLaw.BookVII.Canon1663
