import Std

namespace CanonLaw.BookIII.Canon759

/- Canon 759: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Participation in ministry of word, not homily permission. -/
def layWordCooperationGate (layFaithful : Bool) (calledToCooperate : Bool) : Bool :=
  (layFaithful && calledToCooperate)

/-- Sufficient local test: fixing calledToCooperate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layWordCooperationGate_blocked (layFaithful : Bool) :
    layWordCooperationGate layFaithful false = false := by
  cases layFaithful <;> decide

/-- [main] Witness by life and speech grounded in initiation, distinct from being called to cooperate in ministry. -/
def layGospelWitness (layFaithful : Bool) (baptismConfirmation : Bool) : Bool :=
  (layFaithful && baptismConfirmation)

/-- Sufficient local test: fixing baptismConfirmation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layGospelWitness_blocked (layFaithful : Bool) :
    layGospelWitness layFaithful false = false := by
  cases layFaithful <;> decide

end CanonLaw.BookIII.Canon759
