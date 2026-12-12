import Std

namespace CanonLaw.BookVII.Canon1536

/- Canon 1536: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: other parties relieved of proof. -/
def privateConfessionProofRelief (judicialConfession : Bool) (privateMatter : Bool) (publicGoodNotAtStake : Bool) : Bool :=
  (judicialConfession && privateMatter && publicGoodNotAtStake)

/-- Sufficient local test: fixing publicGoodNotAtStake = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateConfessionProofRelief_blocked (judicialConfession : Bool) (privateMatter : Bool) :
    privateConfessionProofRelief judicialConfession privateMatter false = false := by
  cases judicialConfession <;> cases privateMatter <;> decide

/-- p2: General restriction; special marriage procedure under 1678 separately. -/
def publicGoodPartyDeclarationFullProofGate (publicGoodCase : Bool) (corroboratingElements : Bool) : Bool :=
  (publicGoodCase && corroboratingElements)

/-- Sufficient local test: fixing corroboratingElements = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicGoodPartyDeclarationFullProofGate_blocked (publicGoodCase : Bool) :
    publicGoodPartyDeclarationFullProofGate publicGoodCase false = false := by
  cases publicGoodCase <;> decide

end CanonLaw.BookVII.Canon1536
