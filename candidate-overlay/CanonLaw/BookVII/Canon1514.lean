import Std

namespace CanonLaw.BookVII.Canon1514

/- Canon 1514: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Conditions for valid change. -/
def joinderChangeValidityGate (newDecree : Bool) (graveCause : Bool) (partyRequest : Bool) (othersHeardArgumentsConsidered : Bool) : Bool :=
  (newDecree && graveCause && partyRequest && othersHeardArgumentsConsidered)

/-- Sufficient local test: fixing othersHeardArgumentsConsidered = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem joinderChangeValidityGate_blocked (newDecree : Bool) (graveCause : Bool) (partyRequest : Bool) :
    joinderChangeValidityGate newDecree graveCause partyRequest false = false := by
  cases newDecree <;> cases graveCause <;> cases partyRequest <;> decide

end CanonLaw.BookVII.Canon1514
