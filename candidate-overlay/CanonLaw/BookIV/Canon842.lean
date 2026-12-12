import Std

namespace CanonLaw.BookIV.Canon842

/- Canon 842: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: baptism is necessary for valid reception of other sacraments. -/
def otherSacramentValidityGate (baptized : Bool) : Bool :=
  baptized

/-- §2: all three required for full initiation; not all sacraments. -/
def fullInitiationGate (baptism : Bool) (confirmation : Bool) (eucharist : Bool) : Bool :=
  (baptism && confirmation && eucharist)

/-- Sufficient local test: fixing eucharist = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fullInitiationGate_blocked (baptism : Bool) (confirmation : Bool) :
    fullInitiationGate baptism confirmation false = false := by
  cases baptism <;> cases confirmation <;> decide

end CanonLaw.BookIV.Canon842
