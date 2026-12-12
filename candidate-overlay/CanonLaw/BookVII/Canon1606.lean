import Std

namespace CanonLaw.BookVII.Canon1606

/- Canon 1606: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Judge may decide immediately in stated case. -/
def decisionWithoutBriefsGate (noTimelyBriefsOrPartiesEntrustToJudge : Bool) (actsAndProofsFullyKnown : Bool) (promoterDefenderHeardIfRequired : Bool) : Bool :=
  (noTimelyBriefsOrPartiesEntrustToJudge && actsAndProofsFullyKnown && promoterDefenderHeardIfRequired)

/-- Sufficient local test: fixing promoterDefenderHeardIfRequired = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem decisionWithoutBriefsGate_blocked (noTimelyBriefsOrPartiesEntrustToJudge : Bool) (actsAndProofsFullyKnown : Bool) :
    decisionWithoutBriefsGate noTimelyBriefsOrPartiesEntrustToJudge actsAndProofsFullyKnown false = false := by
  cases noTimelyBriefsOrPartiesEntrustToJudge <;> cases actsAndProofsFullyKnown <;> decide

end CanonLaw.BookVII.Canon1606
