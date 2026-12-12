import Std

namespace CanonLaw.BookIII.Canon827

/- Canon 827: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann822-833_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: approval may be original or subsequent. -/
def schoolTextGate (coveredDiscipline : Bool) (usedAsInstructionText : Bool) (competentApproval : Bool) : Bool :=
  (coveredDiscipline && usedAsInstructionText && competentApproval)

/-- Sufficient local test: fixing competentApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem schoolTextGate_blocked (coveredDiscipline : Bool) (usedAsInstructionText : Bool) :
    schoolTextGate coveredDiscipline usedAsInstructionText false = false := by
  cases coveredDiscipline <;> cases usedAsInstructionText <;> decide

/-- [p1] Separate ordinary publication rule and c.775 §2 special conference route; no claim all other requirements fulfilled. -/
def catecheticalPublicationGate (catecheticalWritingOrTranslation : Bool) (localOrdinaryApproval : Bool) (conferenceCatechism : Bool) (conferenceConfirmation : Bool) : Bool :=
  (catecheticalWritingOrTranslation && (((!conferenceCatechism) && localOrdinaryApproval) || (conferenceCatechism && conferenceConfirmation)))

/-- Sufficient local test: fixing catecheticalWritingOrTranslation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catecheticalPublicationGate_blocked (localOrdinaryApproval : Bool) (conferenceCatechism : Bool) (conferenceConfirmation : Bool) :
    catecheticalPublicationGate false localOrdinaryApproval conferenceCatechism conferenceConfirmation = false := by
  cases localOrdinaryApproval <;> cases conferenceCatechism <;> cases conferenceConfirmation <;> decide

/-- Sufficient local test: fixing catecheticalWritingOrTranslation = true, conferenceCatechism = true, conferenceConfirmation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catecheticalPublicationGate_sufficient (localOrdinaryApproval : Bool) :
    catecheticalPublicationGate true localOrdinaryApproval true true = true := by
  cases localOrdinaryApproval <;> decide

/-- [p3] Recommendation to submit to local ordinary, not universal prohibition. -/
def nonTextSubmissionRecommended (coveredDiscipline : Bool) (notInstructionText : Bool) (specialReligionOrMoralsInterest : Bool) : Bool :=
  ((coveredDiscipline && notInstructionText) || specialReligionOrMoralsInterest)

/-- Sufficient local test: fixing notInstructionText = false, specialReligionOrMoralsInterest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonTextSubmissionRecommended_blocked (coveredDiscipline : Bool) :
    nonTextSubmissionRecommended coveredDiscipline false false = false := by
  cases coveredDiscipline <;> decide

/-- Sufficient local test: fixing specialReligionOrMoralsInterest = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonTextSubmissionRecommended_sufficient (coveredDiscipline : Bool) (notInstructionText : Bool) :
    nonTextSubmissionRecommended coveredDiscipline notInstructionText true = true := by
  cases coveredDiscipline <;> cases notInstructionText <;> decide

/-- [p4] Display, sale or distribution requires publication permission or subsequent approval. -/
def churchDistributionGate (religionOrMoralsWriting : Bool) (churchOrOratory : Bool) (priorPermission : Bool) (laterApproval : Bool) : Bool :=
  (religionOrMoralsWriting && churchOrOratory && (priorPermission || laterApproval))

/-- Sufficient local test: fixing churchOrOratory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem churchDistributionGate_blocked (religionOrMoralsWriting : Bool) (priorPermission : Bool) (laterApproval : Bool) :
    churchDistributionGate religionOrMoralsWriting false priorPermission laterApproval = false := by
  cases religionOrMoralsWriting <;> cases priorPermission <;> cases laterApproval <;> decide

/-- Sufficient local test: fixing religionOrMoralsWriting = true, churchOrOratory = true, laterApproval = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem churchDistributionGate_sufficient (priorPermission : Bool) :
    churchDistributionGate true true priorPermission true = true := by
  cases priorPermission <;> decide

end CanonLaw.BookIII.Canon827
