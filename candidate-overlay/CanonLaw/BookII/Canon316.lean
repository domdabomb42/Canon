import Std

namespace CanonLaw.BookII.Canon316

/- Canon 316: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: invalid reception in public association on specified grounds. -/
def receptionInvalidity (publicAssociation : Bool) (publicFaithRejection : Bool) (communionDefection : Bool) (imposedOrDeclaredExcommunication : Bool) : Bool :=
  (publicAssociation && (publicFaithRejection || communionDefection || imposedOrDeclaredExcommunication))

/-- Sufficient local test: fixing publicAssociation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem receptionInvalidity_blocked (publicFaithRejection : Bool) (communionDefection : Bool) (imposedOrDeclaredExcommunication : Bool) :
    receptionInvalidity false publicFaithRejection communionDefection imposedOrDeclaredExcommunication = false := by
  cases publicFaithRejection <;> cases communionDefection <;> cases imposedOrDeclaredExcommunication <;> decide

/-- Sufficient local test: fixing publicAssociation = true, imposedOrDeclaredExcommunication = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem receptionInvalidity_sufficient (publicFaithRejection : Bool) (communionDefection : Bool) :
    receptionInvalidity true publicFaithRejection communionDefection true = true := by
  cases publicFaithRejection <;> cases communionDefection <;> decide

/-- §2: dismissal subject to recourse and statutory requirements. -/
def dismissalDuty (lawfullyEnrolled : Bool) (disqualifyingGround : Bool) (warned : Bool) (statutesObserved : Bool) : Bool :=
  (lawfullyEnrolled && disqualifyingGround && warned && statutesObserved)

/-- Sufficient local test: fixing statutesObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissalDuty_blocked (lawfullyEnrolled : Bool) (disqualifyingGround : Bool) (warned : Bool) :
    dismissalDuty lawfullyEnrolled disqualifyingGround warned false = false := by
  cases lawfullyEnrolled <;> cases disqualifyingGround <;> cases warned <;> decide

/-- [p2] Separate remedy before competent authority. -/
def dismissalRecourseRight (publicAssociationMember : Bool) (dismissedUnder316 : Bool) : Bool :=
  (publicAssociationMember && dismissedUnder316)

/-- Sufficient local test: fixing dismissedUnder316 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissalRecourseRight_blocked (publicAssociationMember : Bool) :
    dismissalRecourseRight publicAssociationMember false = false := by
  cases publicAssociationMember <;> decide

end CanonLaw.BookII.Canon316
