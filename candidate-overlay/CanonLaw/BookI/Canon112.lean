import Std

namespace CanonLaw.BookI.Canon112

/- Canon 112: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 2016 §1 n.1: Apostolic permission route, subject to effectiveness requirements. -/
def apostolicTransferRoute (baptized : Bool) (permission : Bool) : Bool :=
  (baptized && permission)

/-- Sufficient local test: fixing permission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem apostolicTransferRoute_blocked (baptized : Bool) :
    apostolicTransferRoute baptized false = false := by
  cases baptized <;> decide

/-- 2016 §3: ordinary effectiveness form; Apostolic rescript may supply different form; not sufficient by itself for lawful transfer. -/
def ordinaryDeclarationGate (beforeAuthorizedMinister : Bool) (witnesses : Nat) : Bool :=
  (beforeAuthorizedMinister && (decide (witnesses ≥ 2)))

/-- 2016 §1 n.2: marital transfer route, c.112 §3 effectiveness form separately. -/
def spouseTransferRoute (baptized : Bool) (validMarriage : Bool) (enteringOrDuring : Bool) (declaresTransferToSpouseChurch : Bool) : Bool :=
  (baptized && validMarriage && enteringOrDuring && declaresTransferToSpouseChurch)

/-- Sufficient local test: fixing declaresTransferToSpouseChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem spouseTransferRoute_blocked (baptized : Bool) (validMarriage : Bool) (enteringOrDuring : Bool) :
    spouseTransferRoute baptized validMarriage enteringOrDuring false = false := by
  cases baptized <;> cases validMarriage <;> cases enteringOrDuring <;> decide

/-- 2016 §1 n.2: return to Latin Church after marriage ends; declaration form remains applicable. -/
def spouseReturnRoute (transferredByMarriage : Bool) (marriageDissolved : Bool) (previouslyLatin : Bool) : Bool :=
  (transferredByMarriage && marriageDissolved && previouslyLatin)

/-- Sufficient local test: fixing previouslyLatin = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem spouseReturnRoute_blocked (transferredByMarriage : Bool) (marriageDissolved : Bool) :
    spouseReturnRoute transferredByMarriage marriageDissolved false = false := by
  cases transferredByMarriage <;> cases marriageDissolved <;> decide

/-- 2016 §1 n.3: child route before age fourteen; parental situation classified. -/
def childTransferRoute (childOfTransferUnderOneOrTwo : Bool) (mixedMarriageCatholicParentLawfulTransfer : Bool) (completedYears : Nat) : Bool :=
  ((childOfTransferUnderOneOrTwo || mixedMarriageCatholicParentLawfulTransfer) && (decide (completedYears < 14)))

/-- 2016 §1 n.3: return to Latin Church at fourteen; form separately. -/
def childReturnRoute (transferredAsChild : Bool) (previouslyLatin : Bool) (completedYears : Nat) : Bool :=
  (transferredAsChild && previouslyLatin && (decide (completedYears ≥ 14)))

/-- 2016 §2: practice alone does not entail enrollment however long. -/
def ritualPracticeNotEnrollment (receivesSacramentsOtherRite : Bool) : Bool :=
  receivesSacramentsOtherRite

/-- 2016 §3: transfer recorded in baptismal register, separate from declaration effectiveness. -/
def baptismRegisterAnnotationDuty (effectiveTransfer : Bool) : Bool :=
  effectiveTransfer

/-- 2016 §3: ordinary declaration before authorized minister and two witnesses unless applicable Apostolic rescript provides another form; alternative requirements adjudicated. -/
def transferFormGate (ordinaryAuthorizedMinister : Bool) (witnesses : Nat) (alternativeRescript : Bool) (alternativeRequirementsMet : Bool) : Bool :=
  (((!alternativeRescript) && ordinaryAuthorizedMinister && (decide (witnesses ≥ 2))) || (alternativeRescript && alternativeRequirementsMet))

end CanonLaw.BookI.Canon112
