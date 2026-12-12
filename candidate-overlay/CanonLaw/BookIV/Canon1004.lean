import Std

namespace CanonLaw.BookIV.Canon1004

/- Canon 1004: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: repeat reception grounds. -/
def repeatAnointingGate (recoveredThenGravelyIll : Bool) (sameIllnessWorsened : Bool) : Bool :=
  (recoveredThenGravelyIll || sameIllnessWorsened)

/-- Sufficient local test: fixing sameIllnessWorsened = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem repeatAnointingGate_sufficient (recoveredThenGravelyIll : Bool) :
    repeatAnointingGate recoveredThenGravelyIll true = true := by
  cases recoveredThenGravelyIll <;> decide

/-- p1: Recipient route; doubt rule separate. -/
def ordinaryAnointingRecipientGate (faithful : Bool) (useOfReason : Bool) (dangerousIllnessOrOldAge : Bool) : Bool :=
  (faithful && useOfReason && dangerousIllnessOrOldAge)

/-- Sufficient local test: fixing dangerousIllnessOrOldAge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryAnointingRecipientGate_blocked (faithful : Bool) (useOfReason : Bool) :
    ordinaryAnointingRecipientGate faithful useOfReason false = false := by
  cases faithful <;> cases useOfReason <;> decide

end CanonLaw.BookIV.Canon1004
