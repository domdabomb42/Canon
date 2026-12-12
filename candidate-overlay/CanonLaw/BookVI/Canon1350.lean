import Std

namespace CanonLaw.BookVI.Canon1350

/- Canon 1350: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: necessary decent support protected. -/
def clericSupportDuty (penalizedCleric : Bool) (notDismissed : Bool) : Bool :=
  (penalizedCleric && notDismissed)

/-- Sufficient local test: fixing notDismissed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericSupportDuty_blocked (penalizedCleric : Bool) :
    clericSupportDuty penalizedCleric false = false := by
  cases penalizedCleric <;> decide

/-- Ordinary provides support without conferring ecclesiastical office, ministry or function. -/
def dismissedClericSupportDuty (dismissedCleric : Bool) (trulyInNeed : Bool) : Bool :=
  (dismissedCleric && trulyInNeed)

/-- Sufficient local test: fixing trulyInNeed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissedClericSupportDuty_blocked (dismissedCleric : Bool) :
    dismissedClericSupportDuty dismissedCleric false = false := by
  cases dismissedCleric <;> decide

end CanonLaw.BookVI.Canon1350
