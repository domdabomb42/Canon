import Std

namespace CanonLaw.BookII.Canon379

/- Canon 379: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Three-month and pre-possession deadline applies to duty. -/
def consecrationDuty (promoted : Bool) (episcopalCharacter : Bool) (legitimateImpediment : Bool) : Bool :=
  (promoted && (!episcopalCharacter) && (!legitimateImpediment))

/-- Sufficient local test: fixing legitimateImpediment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consecrationDuty_blocked (promoted : Bool) (episcopalCharacter : Bool) :
    consecrationDuty promoted episcopalCharacter true = false := by
  cases promoted <;> cases episcopalCharacter <;> decide

/-- Three months from apostolic letter and before possession; actual dates supplied separately. -/
def consecrationTimingDuty (promoted : Bool) (notYetConsecrated : Bool) (noLegitimateImpediment : Bool) : Bool :=
  (promoted && notYetConsecrated && noLegitimateImpediment)

/-- Sufficient local test: fixing noLegitimateImpediment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consecrationTimingDuty_blocked (promoted : Bool) (notYetConsecrated : Bool) :
    consecrationTimingDuty promoted notYetConsecrated false = false := by
  cases promoted <;> cases notYetConsecrated <;> decide

end CanonLaw.BookII.Canon379
