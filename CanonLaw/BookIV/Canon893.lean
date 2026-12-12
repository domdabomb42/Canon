import Std

namespace CanonLaw.BookIV.Canon893

/- Canon 893: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: applicable baptism sponsor requirements. -/
def sponsorEligibilityGate (satisfiesCanon874 : Bool) : Bool :=
  satisfiesCanon874

/-- p2: Recommendation, not eligibility condition. -/
def sameBaptismSponsorPreference (formerBaptismSponsor : Bool) : Bool :=
  formerBaptismSponsor

end CanonLaw.BookIV.Canon893
