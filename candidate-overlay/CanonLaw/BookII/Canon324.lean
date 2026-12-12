import Std

namespace CanonLaw.BookII.Canon324

/- Canon 324: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: optional spiritual advisor chosen from legitimate local priestly ministry, confirmation required. -/
def advisorConfirmationGate (privateAssociation : Bool) (choosesAdvisor : Bool) (legitimatePriestMinistry : Bool) (localOrdinaryConfirmation : Bool) : Bool :=
  (privateAssociation && choosesAdvisor && legitimatePriestMinistry && localOrdinaryConfirmation)

/-- Sufficient local test: fixing localOrdinaryConfirmation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem advisorConfirmationGate_blocked (privateAssociation : Bool) (choosesAdvisor : Bool) (legitimatePriestMinistry : Bool) :
    advisorConfirmationGate privateAssociation choosesAdvisor legitimatePriestMinistry false = false := by
  cases privateAssociation <;> cases choosesAdvisor <;> cases legitimatePriestMinistry <;> decide

/-- [p1] Free designation of moderator and officers. -/
def privateModeratorChoiceGate (privateAssociation : Bool) (statutesObserved : Bool) : Bool :=
  (privateAssociation && statutesObserved)

/-- Sufficient local test: fixing statutesObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateModeratorChoiceGate_blocked (privateAssociation : Bool) :
    privateModeratorChoiceGate privateAssociation false = false := by
  cases privateAssociation <;> decide

end CanonLaw.BookII.Canon324
