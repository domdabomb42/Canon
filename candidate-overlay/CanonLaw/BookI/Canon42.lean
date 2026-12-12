import Std

namespace CanonLaw.BookI.Canon42

/- Canon 42: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Literal conjunctive reading of the nullity clause; mandate compliance separate. -/
def invalidConjunctive (essentialConditionsMet : Bool) (substantialFormObserved : Bool) : Bool :=
  ((!essentialConditionsMet) && (!substantialFormObserved))

/-- Sufficient local test: fixing substantialFormObserved = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem invalidConjunctive_blocked (essentialConditionsMet : Bool) :
    invalidConjunctive essentialConditionsMet true = false := by
  cases essentialConditionsMet <;> decide

/-- Alternative distributive interpretation; not asserted as settled. Both failures invalidate under either. -/
def invalidDisjunctive (essentialConditionsMet : Bool) (substantialFormObserved : Bool) : Bool :=
  ((!essentialConditionsMet) || (!substantialFormObserved))

/-- Sufficient local test: fixing substantialFormObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem invalidDisjunctive_sufficient (essentialConditionsMet : Bool) :
    invalidDisjunctive essentialConditionsMet false = true := by
  cases essentialConditionsMet <;> decide

/-- Separate obligation; neither reading of invalidity clause removes this duty. -/
def mandateComplianceRequired (executorOfAdministrativeAct : Bool) : Bool :=
  executorOfAdministrativeAct

end CanonLaw.BookI.Canon42
