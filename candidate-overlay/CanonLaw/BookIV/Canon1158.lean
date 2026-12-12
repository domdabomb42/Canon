import Std

namespace CanonLaw.BookIV.Canon1158

/- Canon 1158: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: public impediment renewal requirements. -/
def publicImpedimentRenewalGate (publicImpediment : Bool) (bothRenew : Bool) (canonicalFormOrLawfulException : Bool) : Bool :=
  (publicImpediment && bothRenew && canonicalFormOrLawfulException)

/-- Sufficient local test: fixing canonicalFormOrLawfulException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicImpedimentRenewalGate_blocked (publicImpediment : Bool) (bothRenew : Bool) :
    publicImpedimentRenewalGate publicImpediment bothRenew false = false := by
  cases publicImpediment <;> cases bothRenew <;> decide

/-- p2: Private renewal route. -/
def occultImpedimentPrivateRenewalGate (impedimentUnprovable : Bool) (knowledgeablePartyRenews : Bool) (otherConsentPersists : Bool) (bothKnow : Bool) (bothRenew : Bool) : Bool :=
  (impedimentUnprovable && knowledgeablePartyRenews && otherConsentPersists && ((!bothKnow) || bothRenew))

/-- Sufficient local test: fixing otherConsentPersists = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem occultImpedimentPrivateRenewalGate_blocked (impedimentUnprovable : Bool) (knowledgeablePartyRenews : Bool) (bothKnow : Bool) (bothRenew : Bool) :
    occultImpedimentPrivateRenewalGate impedimentUnprovable knowledgeablePartyRenews false bothKnow bothRenew = false := by
  cases impedimentUnprovable <;> cases knowledgeablePartyRenews <;> cases bothKnow <;> cases bothRenew <;> decide

end CanonLaw.BookIV.Canon1158
