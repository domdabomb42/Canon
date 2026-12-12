import Std

namespace CanonLaw.BookI.Canon17

/- Canon 17: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty to consult contextual aids after ordinary textual/contextual interpretation; does not rank or decide them. -/
def secondaryInterpretiveSourcesRequired (doubtRemains : Bool) : Bool :=
  doubtRemains

/-- Baseline duty of reading ordinary meaning in context; no automated construction. -/
def ordinaryReadingRequired (ecclesiasticalLaw : Bool) : Bool :=
  ecclesiasticalLaw

/-- Secondary interpretive resource when available. -/
def parallelPlacesRequired (doubtRemains : Bool) (parallelPlacesExist : Bool) : Bool :=
  (doubtRemains && parallelPlacesExist)

/-- Sufficient local test: fixing parallelPlacesExist = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parallelPlacesRequired_blocked (doubtRemains : Bool) :
    parallelPlacesRequired doubtRemains false = false := by
  cases doubtRemains <;> decide

/-- Secondary interpretive resources; separate from availability of parallels. -/
def purposeCircumstancesIntentRequired (doubtRemains : Bool) : Bool :=
  doubtRemains

end CanonLaw.BookI.Canon17
