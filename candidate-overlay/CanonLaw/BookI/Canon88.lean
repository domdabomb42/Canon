import Std

namespace CanonLaw.BookI.Canon88

/- Canon 88: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Two law categories and good-of-faithful gate for council/conference law. -/
def localOrdinaryMayDispense (localOrdinary : Bool) (diocesanLaw : Bool) (councilOrConferenceLaw : Bool) (faithfulGood : Bool) : Bool :=
  (localOrdinary && (diocesanLaw || (councilOrConferenceLaw && faithfulGood)))

/-- Sufficient local test: fixing localOrdinary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem localOrdinaryMayDispense_blocked (diocesanLaw : Bool) (councilOrConferenceLaw : Bool) (faithfulGood : Bool) :
    localOrdinaryMayDispense false diocesanLaw councilOrConferenceLaw faithfulGood = false := by
  cases diocesanLaw <;> cases councilOrConferenceLaw <;> cases faithfulGood <;> decide

/-- Sufficient local test: fixing localOrdinary = true, diocesanLaw = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem localOrdinaryMayDispense_sufficient (councilOrConferenceLaw : Bool) (faithfulGood : Bool) :
    localOrdinaryMayDispense true true councilOrConferenceLaw faithfulGood = true := by
  cases councilOrConferenceLaw <;> cases faithfulGood <;> decide

end CanonLaw.BookI.Canon88
