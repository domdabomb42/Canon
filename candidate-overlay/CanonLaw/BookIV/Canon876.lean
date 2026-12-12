import Std

namespace CanonLaw.BookIV.Canon876

/- Canon 876: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Proof of baptism through witness or adult's oath. -/
def ordinaryProofGate (noPrejudice : Bool) (oneCredibleWitness : Bool) (adultOwnOath : Bool) : Bool :=
  (noPrejudice && (oneCredibleWitness || adultOwnOath))

/-- Sufficient local test: fixing noPrejudice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryProofGate_blocked (oneCredibleWitness : Bool) (adultOwnOath : Bool) :
    ordinaryProofGate false oneCredibleWitness adultOwnOath = false := by
  cases oneCredibleWitness <;> cases adultOwnOath <;> decide

/-- Sufficient local test: fixing noPrejudice = true, adultOwnOath = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryProofGate_sufficient (oneCredibleWitness : Bool) :
    ordinaryProofGate true oneCredibleWitness true = true := by
  cases oneCredibleWitness <;> decide

end CanonLaw.BookIV.Canon876
