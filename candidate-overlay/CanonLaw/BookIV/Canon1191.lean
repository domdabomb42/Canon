import Std

namespace CanonLaw.BookIV.Canon1191

/- Canon 1191: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1191-1204_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: vow null by law. -/
def vowNullity (graveUnjustFear : Bool) (malice : Bool) : Bool :=
  (graveUnjustFear || malice)

/-- Sufficient local test: fixing malice = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vowNullity_sufficient (graveUnjustFear : Bool) :
    vowNullity graveUnjustFear true = true := by
  cases graveUnjustFear <;> decide

/-- p1: Vow obligation, presupposing subsisting vow. -/
def vowFulfillmentDuty (deliberateFreePromiseToGod : Bool) (possibleBetterGood : Bool) : Bool :=
  (deliberateFreePromiseToGod && possibleBetterGood)

/-- Sufficient local test: fixing possibleBetterGood = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vowFulfillmentDuty_blocked (deliberateFreePromiseToGod : Bool) :
    vowFulfillmentDuty deliberateFreePromiseToGod false = false := by
  cases deliberateFreePromiseToGod <;> decide

/-- p2: Capacity classification. -/
def vowCapacityGate (suitableUseOfReason : Bool) (legalProhibition : Bool) : Bool :=
  (suitableUseOfReason && (!legalProhibition))

/-- Sufficient local test: fixing legalProhibition = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vowCapacityGate_blocked (suitableUseOfReason : Bool) :
    vowCapacityGate suitableUseOfReason true = false := by
  cases suitableUseOfReason <;> decide

end CanonLaw.BookIV.Canon1191
