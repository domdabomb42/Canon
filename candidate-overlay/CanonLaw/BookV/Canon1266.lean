import Std

namespace CanonLaw.BookV.Canon1266

/- Canon 1266: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- May order specific collection. -/
def specialCollectionCompetence (localOrdinary : Bool) (churchOrOratoryHabituallyOpen : Bool) : Bool :=
  (localOrdinary && churchOrOratoryHabituallyOpen)

/-- Sufficient local test: fixing churchOrOratoryHabituallyOpen = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specialCollectionCompetence_blocked (localOrdinary : Bool) :
    specialCollectionCompetence localOrdinary false = false := by
  cases localOrdinary <;> decide

/-- Distinct duty to transmit collection to diocesan curia. -/
def collectionRemittanceDuty (specialCollectionUnderCanon : Bool) : Bool :=
  specialCollectionUnderCanon

end CanonLaw.BookV.Canon1266
