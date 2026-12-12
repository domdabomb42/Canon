import Std

namespace CanonLaw.BookIV.Canon1052

/- Canon 1052: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: not promote candidate despite other evidence. -/
def doubtOrdinationBar (specificReasonForSuitabilityDoubt : Bool) : Bool :=
  specificReasonForSuitabilityDoubt

/-- p1: Ordination by own right evidence condition. -/
def ownSubjectOrdinationEvidenceGate (documentsAvailable : Bool) (investigationComplete : Bool) (positiveSuitabilityEvidence : Bool) : Bool :=
  (documentsAvailable && investigationComplete && positiveSuitabilityEvidence)

/-- Sufficient local test: fixing positiveSuitabilityEvidence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ownSubjectOrdinationEvidenceGate_blocked (documentsAvailable : Bool) (investigationComplete : Bool) :
    ownSubjectOrdinationEvidenceGate documentsAvailable investigationComplete false = false := by
  cases documentsAvailable <;> cases investigationComplete <;> decide

/-- p2: Dimissorial letters evidence route. -/
def externalSubjectOrdinationEvidenceGate (lettersAttestDocumentsInvestigationSuitability : Bool) (religiousOrSocietyMember : Bool) (definitiveReceptionAndSubjectionAttested : Bool) : Bool :=
  (lettersAttestDocumentsInvestigationSuitability && ((!religiousOrSocietyMember) || definitiveReceptionAndSubjectionAttested))

/-- Sufficient local test: fixing lettersAttestDocumentsInvestigationSuitability = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem externalSubjectOrdinationEvidenceGate_blocked (religiousOrSocietyMember : Bool) (definitiveReceptionAndSubjectionAttested : Bool) :
    externalSubjectOrdinationEvidenceGate false religiousOrSocietyMember definitiveReceptionAndSubjectionAttested = false := by
  cases religiousOrSocietyMember <;> cases definitiveReceptionAndSubjectionAttested <;> decide

/-- Sufficient local test: fixing lettersAttestDocumentsInvestigationSuitability = true, definitiveReceptionAndSubjectionAttested = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem externalSubjectOrdinationEvidenceGate_sufficient (religiousOrSocietyMember : Bool) :
    externalSubjectOrdinationEvidenceGate true religiousOrSocietyMember true = true := by
  cases religiousOrSocietyMember <;> decide

end CanonLaw.BookIV.Canon1052
