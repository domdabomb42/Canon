import Std

namespace CanonLaw.BookI.Canon137

/- Canon 137: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: default delegation for act or all cases. -/
def ordinaryDelegationGate (ordinaryExecutive : Bool) (expresslyOtherwise : Bool) : Bool :=
  (ordinaryExecutive && (!expresslyOtherwise))

/-- Sufficient local test: fixing expresslyOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryDelegationGate_blocked (ordinaryExecutive : Bool) :
    ordinaryDelegationGate ordinaryExecutive true = false := by
  cases ordinaryExecutive <;> decide

/-- §2: Apostolic delegated executive power ordinarily subdelegable. -/
def apostolicSubdelegationGate (apostolicDelegation : Bool) (personalQualifications : Bool) (expresslyForbidden : Bool) : Bool :=
  (apostolicDelegation && (!personalQualifications) && (!expresslyForbidden))

/-- Sufficient local test: fixing expresslyForbidden = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem apostolicSubdelegationGate_blocked (apostolicDelegation : Bool) (personalQualifications : Bool) :
    apostolicSubdelegationGate apostolicDelegation personalQualifications true = false := by
  cases apostolicDelegation <;> cases personalQualifications <;> decide

/-- §3: subdelegation of all-case grant only for individual cases. -/
def otherOrdinaryAllCasesSubdelegate (delegatedByOtherOrdinary : Bool) (allCasesDelegation : Bool) (individualCase : Bool) : Bool :=
  (delegatedByOtherOrdinary && allCasesDelegation && individualCase)

/-- Sufficient local test: fixing individualCase = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherOrdinaryAllCasesSubdelegate_blocked (delegatedByOtherOrdinary : Bool) (allCasesDelegation : Bool) :
    otherOrdinaryAllCasesSubdelegate delegatedByOtherOrdinary allCasesDelegation false = false := by
  cases delegatedByOtherOrdinary <;> cases allCasesDelegation <;> decide

/-- §3: specified act(s) subdelegation only by express grant of delegator. -/
def specifiedActSubdelegate (delegatedByOtherOrdinary : Bool) (specifiedActs : Bool) (expressGrant : Bool) : Bool :=
  (delegatedByOtherOrdinary && specifiedActs && expressGrant)

/-- Sufficient local test: fixing expressGrant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specifiedActSubdelegate_blocked (delegatedByOtherOrdinary : Bool) (specifiedActs : Bool) :
    specifiedActSubdelegate delegatedByOtherOrdinary specifiedActs false = false := by
  cases delegatedByOtherOrdinary <;> cases specifiedActs <;> decide

/-- §4: further subdelegation only by express grant. -/
def furtherSubdelegationGate (alreadySubdelegated : Bool) (expressDelegatorGrant : Bool) : Bool :=
  (alreadySubdelegated && expressDelegatorGrant)

/-- Sufficient local test: fixing expressDelegatorGrant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem furtherSubdelegationGate_blocked (alreadySubdelegated : Bool) :
    furtherSubdelegationGate alreadySubdelegated false = false := by
  cases alreadySubdelegated <;> decide

end CanonLaw.BookI.Canon137
