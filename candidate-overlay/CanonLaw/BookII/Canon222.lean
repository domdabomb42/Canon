import Std

namespace CanonLaw.BookII.Canon222

/- Canon 222: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1–2: duties to support Church, promote justice and aid poor; amount and means adjudicated. -/
def supportDuty (faithful : Bool) : Bool :=
  faithful

/-- §2: duty of assistance from own resources; quantum not supplied. -/
def poorAssistanceDuty (faithful : Bool) (ownResourcesRelevant : Bool) : Bool :=
  (faithful && ownResourcesRelevant)

/-- Sufficient local test: fixing ownResourcesRelevant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem poorAssistanceDuty_blocked (faithful : Bool) :
    poorAssistanceDuty faithful false = false := by
  cases faithful <;> decide

/-- §2: separate obligation to advance social justice. -/
def socialJusticeDuty (faithful : Bool) : Bool :=
  faithful

end CanonLaw.BookII.Canon222
