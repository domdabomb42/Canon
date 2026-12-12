import Std

namespace CanonLaw.BookVII.Canon1645

/- Canon 1645: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: extraordinary restitution conditions. -/
def restitutioGate (resJudicata : Bool) (clearInjusticeOnStatutoryGround : Bool) : Bool :=
  (resJudicata && clearInjusticeOnStatutoryGround)

/-- Sufficient local test: fixing clearInjusticeOnStatutoryGround = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem restitutioGate_blocked (resJudicata : Bool) :
    restitutioGate resJudicata false = false := by
  cases resJudicata <;> decide

/-- p2i1: Clear injustice ground. -/
def falseProofRestitutionGround (proofLaterFoundFalse : Bool) (dispositiveUnsupportedWithoutIt : Bool) : Bool :=
  (proofLaterFoundFalse && dispositiveUnsupportedWithoutIt)

/-- Sufficient local test: fixing dispositiveUnsupportedWithoutIt = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem falseProofRestitutionGround_blocked (proofLaterFoundFalse : Bool) :
    falseProofRestitutionGround proofLaterFoundFalse false = false := by
  cases proofLaterFoundFalse <;> decide

/-- p2i2: Clear injustice ground. -/
def newDocumentRestitutionGround (laterDocuments : Bool) (certainlyNewFacts : Bool) (requireContraryDecision : Bool) : Bool :=
  (laterDocuments && certainlyNewFacts && requireContraryDecision)

/-- Sufficient local test: fixing requireContraryDecision = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem newDocumentRestitutionGround_blocked (laterDocuments : Bool) (certainlyNewFacts : Bool) :
    newDocumentRestitutionGround laterDocuments certainlyNewFacts false = false := by
  cases laterDocuments <;> cases certainlyNewFacts <;> decide

/-- p2i3: Clear injustice ground. -/
def partyMaliceRestitutionGround (sentenceDueToPartyMalice : Bool) (otherPartyHarmed : Bool) : Bool :=
  (sentenceDueToPartyMalice && otherPartyHarmed)

/-- Sufficient local test: fixing otherPartyHarmed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem partyMaliceRestitutionGround_blocked (sentenceDueToPartyMalice : Bool) :
    partyMaliceRestitutionGround sentenceDueToPartyMalice false = false := by
  cases sentenceDueToPartyMalice <;> decide

/-- p2i4: Clear injustice ground. -/
def substantiveLawRestitutionGround (nonMerelyProceduralLaw : Bool) (clearlyNeglected : Bool) : Bool :=
  (nonMerelyProceduralLaw && clearlyNeglected)

/-- Sufficient local test: fixing clearlyNeglected = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem substantiveLawRestitutionGround_blocked (nonMerelyProceduralLaw : Bool) :
    substantiveLawRestitutionGround nonMerelyProceduralLaw false = false := by
  cases nonMerelyProceduralLaw <;> decide

/-- p2i5: Clear injustice ground. -/
def contraryFinalDecisionRestitutionGround (contraryPriorDecision : Bool) (priorDecisionResJudicata : Bool) : Bool :=
  (contraryPriorDecision && priorDecisionResJudicata)

/-- Sufficient local test: fixing priorDecisionResJudicata = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contraryFinalDecisionRestitutionGround_blocked (contraryPriorDecision : Bool) :
    contraryFinalDecisionRestitutionGround contraryPriorDecision false = false := by
  cases contraryPriorDecision <;> decide

end CanonLaw.BookVII.Canon1645
