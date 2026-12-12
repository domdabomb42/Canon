import Std

namespace CanonLaw.BookIV.Canon988

/- Canon 988: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: confession duty includes prior individual acknowledgement condition. -/
def graveConfessionDuty (graveSin : Bool) (afterBaptism : Bool) (notDirectlyRemitted : Bool) (notPreviouslyAcknowledgedIndividually : Bool) (knownAfterExamination : Bool) : Bool :=
  (graveSin && afterBaptism && notDirectlyRemitted && notPreviouslyAcknowledgedIndividually && knownAfterExamination)

/-- Sufficient local test: fixing knownAfterExamination = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem graveConfessionDuty_blocked (graveSin : Bool) (afterBaptism : Bool) (notDirectlyRemitted : Bool) (notPreviouslyAcknowledgedIndividually : Bool) :
    graveConfessionDuty graveSin afterBaptism notDirectlyRemitted notPreviouslyAcknowledgedIndividually false = false := by
  cases graveSin <;> cases afterBaptism <;> cases notDirectlyRemitted <;> cases notPreviouslyAcknowledgedIndividually <;> decide

/-- p2: Recommendation not obligation. -/
def venialConfessionRecommendation (venialSins : Bool) : Bool :=
  venialSins

/-- Confess all such sins in both kind and number. -/
def kindAndNumberConfessionDuty (graveAfterBaptism : Bool) (knownAfterExamination : Bool) (notDirectlyRemitted : Bool) (notIndividuallyAcknowledged : Bool) : Bool :=
  (graveAfterBaptism && knownAfterExamination && notDirectlyRemitted && notIndividuallyAcknowledged)

/-- Sufficient local test: fixing notIndividuallyAcknowledged = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem kindAndNumberConfessionDuty_blocked (graveAfterBaptism : Bool) (knownAfterExamination : Bool) (notDirectlyRemitted : Bool) :
    kindAndNumberConfessionDuty graveAfterBaptism knownAfterExamination notDirectlyRemitted false = false := by
  cases graveAfterBaptism <;> cases knownAfterExamination <;> cases notDirectlyRemitted <;> decide

end CanonLaw.BookIV.Canon988
