import Std

namespace CanonLaw.BookVII.Canon1681

/- Canon 1681: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Third instance request; further requirements of c1644 apply. -/
def newPropositionDeadlineGate (effectiveSentence : Bool) (newAndGraveProofsOrArguments : Bool) (days : Nat) : Bool :=
  (effectiveSentence && newAndGraveProofsOrArguments && (decide (days ≤ 30)))

end CanonLaw.BookVII.Canon1681
