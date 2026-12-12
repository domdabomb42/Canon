import Std

namespace CanonLaw.BookI.Canon126

/- Canon 126: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann124-128_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Substantial or indispensable-condition error invalidates act. -/
def invalidityGround (ignoranceOrError : Bool) (substanceOrIndispensableCondition : Bool) : Bool :=
  (ignoranceOrError && substanceOrIndispensableCondition)

/-- Sufficient local test: fixing substanceOrIndispensableCondition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem invalidityGround_blocked (ignoranceOrError : Bool) :
    invalidityGround ignoranceOrError false = false := by
  cases ignoranceOrError <;> decide

/-- Nonsubstantial error alone does not invalidate unless other legal rule; other defects independent. -/
def nonsubstantialErrorNoInvalidity (ignoranceOrError : Bool) (substantial : Bool) (essentialCondition : Bool) (lawOtherwise : Bool) : Bool :=
  (ignoranceOrError && (!(substantial || essentialCondition || lawOtherwise)))

/-- Sufficient local test: fixing lawOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonsubstantialErrorNoInvalidity_blocked (ignoranceOrError : Bool) (substantial : Bool) (essentialCondition : Bool) :
    nonsubstantialErrorNoInvalidity ignoranceOrError substantial essentialCondition true = false := by
  cases ignoranceOrError <;> cases substantial <;> cases essentialCondition <;> decide

/-- Potential rescissory action according to law; not entitlement to judgment. -/
def rescissoryActionPossible (ignoranceOrError : Bool) (lawfulRescissoryRoute : Bool) : Bool :=
  (ignoranceOrError && lawfulRescissoryRoute)

/-- Sufficient local test: fixing lawfulRescissoryRoute = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rescissoryActionPossible_blocked (ignoranceOrError : Bool) :
    rescissoryActionPossible ignoranceOrError false = false := by
  cases ignoranceOrError <;> decide

end CanonLaw.BookI.Canon126
