import Std

namespace CanonLaw.BookVII.Canon1445

/- Canon 1445: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: administrative contention jurisdiction; special law separate. -/
def signaturaAdministrativeReviewGate (administrativePowerControversy : Bool) (legitimatelyBrought : Bool) : Bool :=
  (administrativePowerControversy && legitimatelyBrought)

/-- Sufficient local test: fixing legitimatelyBrought = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem signaturaAdministrativeReviewGate_blocked (administrativePowerControversy : Bool) :
    signaturaAdministrativeReviewGate administrativePowerControversy false = false := by
  cases administrativePowerControversy <;> decide

/-- p1i1: Challenge of Rotal sentence. -/
def signaturaRotalChallengeJurisdiction (rotalSentence : Bool) (nullityRestitutionOrOtherRecourse : Bool) : Bool :=
  (rotalSentence && nullityRestitutionOrOtherRecourse)

/-- Sufficient local test: fixing nullityRestitutionOrOtherRecourse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem signaturaRotalChallengeJurisdiction_blocked (rotalSentence : Bool) :
    signaturaRotalChallengeJurisdiction rotalSentence false = false := by
  cases rotalSentence <;> decide

/-- p1i2: Review of refusal. -/
def signaturaStatusReopeningRecourse (statusCase : Bool) (rotaRefusedNewExamination : Bool) : Bool :=
  (statusCase && rotaRefusedNewExamination)

/-- Sufficient local test: fixing rotaRefusedNewExamination = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem signaturaStatusReopeningRecourse_blocked (statusCase : Bool) :
    signaturaStatusReopeningRecourse statusCase false = false := by
  cases statusCase <;> decide

/-- p1i3: Official-act jurisdiction. -/
def signaturaRotalAuditorCase (rotaAuditor : Bool) (officialAct : Bool) (suspicionOrOtherCase : Bool) : Bool :=
  (rotaAuditor && officialAct && suspicionOrOtherCase)

/-- Sufficient local test: fixing suspicionOrOtherCase = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem signaturaRotalAuditorCase_blocked (rotaAuditor : Bool) (officialAct : Bool) :
    signaturaRotalAuditorCase rotaAuditor officialAct false = false := by
  cases rotaAuditor <;> cases officialAct <;> decide

/-- p1i4: Competence conflict route. -/
def signaturaForumConflictJurisdiction (conflictUnder1416 : Bool) : Bool :=
  conflictUnder1416

/-- p3i1: Correct administration of justice and discipline of advocates/procurators. -/
def signaturaJusticeOversight (apostolicSignatura : Bool) : Bool :=
  apostolicSignatura

/-- p3i2: Tribunal competence extension power. -/
def signaturaExtendCompetence (apostolicSignatura : Bool) : Bool :=
  apostolicSignatura

/-- p3i3: Promotion and approval of specified tribunals. -/
def signaturaTribunalErectionApproval (apostolicSignatura : Bool) (tribunal1423or1439 : Bool) : Bool :=
  (apostolicSignatura && tribunal1423or1439)

/-- Sufficient local test: fixing tribunal1423or1439 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem signaturaTribunalErectionApproval_blocked (apostolicSignatura : Bool) :
    signaturaTribunalErectionApproval apostolicSignatura false = false := by
  cases apostolicSignatura <;> decide

/-- Other administrative referrals and interdicastery competence conflicts. -/
def signaturaOtherAdministrativeCompetence (administrativeControversy : Bool) (papalReferral : Bool) (dicasteryReferral : Bool) (curialCompetenceConflict : Bool) : Bool :=
  ((administrativeControversy && (papalReferral || dicasteryReferral)) || curialCompetenceConflict)

/-- Sufficient local test: fixing administrativeControversy = false, curialCompetenceConflict = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem signaturaOtherAdministrativeCompetence_blocked (papalReferral : Bool) (dicasteryReferral : Bool) :
    signaturaOtherAdministrativeCompetence false papalReferral dicasteryReferral false = false := by
  cases papalReferral <;> cases dicasteryReferral <;> decide

/-- Sufficient local test: fixing curialCompetenceConflict = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem signaturaOtherAdministrativeCompetence_sufficient (administrativeControversy : Bool) (papalReferral : Bool) (dicasteryReferral : Bool) :
    signaturaOtherAdministrativeCompetence administrativeControversy papalReferral dicasteryReferral true = true := by
  cases administrativeControversy <;> cases papalReferral <;> cases dicasteryReferral <;> decide

end CanonLaw.BookVII.Canon1445
