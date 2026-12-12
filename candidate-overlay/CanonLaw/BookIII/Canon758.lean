import Std

namespace CanonLaw.BookIII.Canon758

/- Canon 758: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Special witness function. -/
def consecratedWitness (consecratedInstituteMember : Bool) : Bool :=
  consecratedInstituteMember

/-- [main] Called assistance in ministry of word distinct from witness of consecration. -/
def consecratedWordAssistance (consecratedMember : Bool) (bishopCalls : Bool) : Bool :=
  (consecratedMember && bishopCalls)

/-- Sufficient local test: fixing bishopCalls = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consecratedWordAssistance_blocked (consecratedMember : Bool) :
    consecratedWordAssistance consecratedMember false = false := by
  cases consecratedMember <;> decide

end CanonLaw.BookIII.Canon758
