import Std

namespace CanonLaw.BookVII.Canon1683

/- Canon 1683: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 2015: joint consent and manifest evidentiary grounds for briefer process. -/
def brieferProcessGate (jointPetition : Bool) (onePetitionOtherConsents : Bool) (manifestNullity : Bool) (evidenceNeedsNoFurtherInquiry : Bool) : Bool :=
  ((jointPetition || onePetitionOtherConsents) && manifestNullity && evidenceNeedsNoFurtherInquiry)

/- Sufficient local test: fixing evidenceNeedsNoFurtherInquiry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem brieferProcessGate_blocked (jointPetition : Bool) (onePetitionOtherConsents : Bool) (manifestNullity : Bool) :
    brieferProcessGate jointPetition onePetitionOtherConsents manifestNullity false = false := by
  cases jointPetition <;> cases onePetitionOtherConsents <;> cases manifestNullity <;> decide

/- Sufficient local test: fixing onePetitionOtherConsents = true, manifestNullity = true, evidenceNeedsNoFurtherInquiry = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem brieferProcessGate_sufficient (jointPetition : Bool) :
    brieferProcessGate jointPetition true true true = true := by
  cases jointPetition <;> decide

/-- [maini1] Joint petition or consent of the other spouse. -/
def brieferJointConsentGate (jointPetition : Bool) (onePetitionOtherConsents : Bool) : Bool :=
  (jointPetition || onePetitionOtherConsents)

/- Sufficient local test: fixing onePetitionOtherConsents = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem brieferJointConsentGate_sufficient (jointPetition : Bool) :
    brieferJointConsentGate jointPetition true = true := by
  cases jointPetition <;> decide

/-- [maini2] Evidentiary conditions for briefer procedure. -/
def brieferManifestEvidenceGate (supportedByTestimonyOrDocuments : Bool) (manifestNullity : Bool) (evidenceNeedsNoFurtherInquiry : Bool) : Bool :=
  (supportedByTestimonyOrDocuments && manifestNullity && evidenceNeedsNoFurtherInquiry)

/- Sufficient local test: fixing evidenceNeedsNoFurtherInquiry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem brieferManifestEvidenceGate_blocked (supportedByTestimonyOrDocuments : Bool) (manifestNullity : Bool) :
    brieferManifestEvidenceGate supportedByTestimonyOrDocuments manifestNullity false = false := by
  cases supportedByTestimonyOrDocuments <;> cases manifestNullity <;> decide

/-- [main] Competence of diocesan bishop under the specified briefer procedure conditions. -/
def brieferDiocesanBishopCompetenceGate (diocesanBishop : Bool) (jointPetition : Bool) (onePetitionOtherConsents : Bool) (supportedByTestimonyOrDocuments : Bool) (manifestNullity : Bool) (evidenceNeedsNoFurtherInquiry : Bool) : Bool :=
  (diocesanBishop && (jointPetition || onePetitionOtherConsents) && supportedByTestimonyOrDocuments && manifestNullity && evidenceNeedsNoFurtherInquiry)

/- Sufficient local test: fixing evidenceNeedsNoFurtherInquiry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem brieferDiocesanBishopCompetenceGate_blocked (diocesanBishop : Bool) (jointPetition : Bool) (onePetitionOtherConsents : Bool) (supportedByTestimonyOrDocuments : Bool) (manifestNullity : Bool) :
    brieferDiocesanBishopCompetenceGate diocesanBishop jointPetition onePetitionOtherConsents supportedByTestimonyOrDocuments manifestNullity false = false := by
  cases diocesanBishop <;> cases jointPetition <;> cases onePetitionOtherConsents <;> cases supportedByTestimonyOrDocuments <;> cases manifestNullity <;> decide

end CanonLaw.BookVII.Canon1683
