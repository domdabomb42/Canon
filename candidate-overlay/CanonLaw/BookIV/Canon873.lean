import Std

namespace CanonLaw.BookIV.Canon873

/- Canon 873: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- One sponsor or one of each sex; separate witness distinction. -/
def sponsorCountGate (male : Nat) (female : Nat) : Bool :=
  ((decide (male ≤ 1)) && (decide (female ≤ 1)) && ((decide (male ≥ 1)) || (decide (female ≥ 1))))

end CanonLaw.BookIV.Canon873
