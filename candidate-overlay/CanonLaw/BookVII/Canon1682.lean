import Std

namespace CanonLaw.BookVII.Canon1682

/- Canon 1682: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: this particular procedural restriction removed; independent marriage requirements remain. -/
def priorBondProceduralBarLifted (effectiveNullitySentence : Bool) (sentenceOrOrdinaryProhibition : Bool) : Bool :=
  (effectiveNullitySentence && (!sentenceOrOrdinaryProhibition))

/-- Sufficient local test: fixing sentenceOrOrdinaryProhibition = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priorBondProceduralBarLifted_blocked (effectiveNullitySentence : Bool) :
    priorBondProceduralBarLifted effectiveNullitySentence true = false := by
  cases effectiveNullitySentence <;> decide

/-- §2: judicial vicar notifies ordinary of celebration place; marriage and baptism register update duty follows. -/
def nullityNotificationDuty (sentenceExecutive : Bool) : Bool :=
  sentenceExecutive

/-- §2: record nullity and any prohibitions in relevant registers. -/
def registerEntryDuty (ordinaryReceivedExecutiveNullityNotification : Bool) : Bool :=
  ordinaryReceivedExecutiveNullityNotification

end CanonLaw.BookVII.Canon1682
