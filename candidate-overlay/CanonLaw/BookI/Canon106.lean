import Std

namespace CanonLaw.BookI.Canon106

/- Canon 106: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Loss requires departure plus intent; preserves c.105 derivative rule. -/
def lossGround (departed : Bool) (noIntentReturn : Bool) (exception105 : Bool) : Bool :=
  (departed && noIntentReturn && (!exception105))

/-- Sufficient local test: fixing exception105 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lossGround_blocked (departed : Bool) (noIntentReturn : Bool) :
    lossGround departed noIntentReturn true = false := by
  cases departed <;> cases noIntentReturn <;> decide

end CanonLaw.BookI.Canon106
