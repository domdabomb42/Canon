import Std

namespace CanonLaw.BookVII.Canon1504

/- Canon 1504: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Four listed content requirements. -/
def libellusContentGate (judgeClaimAndClaimant : Bool) (identifiedRightFactsProof : Bool) (signatureDateAddress : Bool) (respondentResidence : Bool) : Bool :=
  (judgeClaimAndClaimant && identifiedRightFactsProof && signatureDateAddress && respondentResidence)

/-- Sufficient local test: fixing respondentResidence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem libellusContentGate_blocked (judgeClaimAndClaimant : Bool) (identifiedRightFactsProof : Bool) (signatureDateAddress : Bool) :
    libellusContentGate judgeClaimAndClaimant identifiedRightFactsProof signatureDateAddress false = false := by
  cases judgeClaimAndClaimant <;> cases identifiedRightFactsProof <;> cases signatureDateAddress <;> decide

/-- maini1: First item of pleading contents. -/
def libellusForumReliefIdentification (judgeIdentified : Bool) (reliefIdentified : Bool) (claimantIdentified : Bool) : Bool :=
  (judgeIdentified && reliefIdentified && claimantIdentified)

/-- Sufficient local test: fixing claimantIdentified = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem libellusForumReliefIdentification_blocked (judgeIdentified : Bool) (reliefIdentified : Bool) :
    libellusForumReliefIdentification judgeIdentified reliefIdentified false = false := by
  cases judgeIdentified <;> cases reliefIdentified <;> decide

/-- maini2: Second item. -/
def libellusBasisEvidenceIdentification (legalBasisIdentified : Bool) (factsAndProofsGenerallyIndicated : Bool) : Bool :=
  (legalBasisIdentified && factsAndProofsGenerallyIndicated)

/-- Sufficient local test: fixing factsAndProofsGenerallyIndicated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem libellusBasisEvidenceIdentification_blocked (legalBasisIdentified : Bool) :
    libellusBasisEvidenceIdentification legalBasisIdentified false = false := by
  cases legalBasisIdentified <;> decide

/-- maini3: Third item. -/
def libellusSignatureDateAddress (partyOrProcuratorSigns : Bool) (dateIndicated : Bool) (serviceAddressIndicated : Bool) : Bool :=
  (partyOrProcuratorSigns && dateIndicated && serviceAddressIndicated)

/-- Sufficient local test: fixing serviceAddressIndicated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem libellusSignatureDateAddress_blocked (partyOrProcuratorSigns : Bool) (dateIndicated : Bool) :
    libellusSignatureDateAddress partyOrProcuratorSigns dateIndicated false = false := by
  cases partyOrProcuratorSigns <;> cases dateIndicated <;> decide

/-- maini4: Fourth item; rejection rule covers only first three items as such. -/
def libellusRespondentResidence (respondentDomicileOrQuasiDomicileIndicated : Bool) : Bool :=
  respondentDomicileOrQuasiDomicileIndicated

end CanonLaw.BookVII.Canon1504
