import Std

namespace CanonLaw.BookII.Canon307

/- Canon 307: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: religious member association joining route. -/
def religiousMembershipGate (religiousMember : Bool) (properLawObserved : Bool) (superiorConsent : Bool) : Bool :=
  (religiousMember && properLawObserved && superiorConsent)

/-- Sufficient local test: fixing superiorConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousMembershipGate_blocked (religiousMember : Bool) (properLawObserved : Bool) :
    religiousMembershipGate religiousMember properLawObserved false = false := by
  cases religiousMember <;> cases properLawObserved <;> decide

/-- [p1] Reception procedure. -/
def associationAdmissionGate (lawObserved : Bool) (statutesObserved : Bool) : Bool :=
  (lawObserved && statutesObserved)

/-- Sufficient local test: fixing statutesObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem associationAdmissionGate_blocked (lawObserved : Bool) :
    associationAdmissionGate lawObserved false = false := by
  cases lawObserved <;> decide

/-- [p2] No general exclusivity imposed here. -/
def multipleAssociationMembershipAllowed (person : Bool) : Bool :=
  person

end CanonLaw.BookII.Canon307
