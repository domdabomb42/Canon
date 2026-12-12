import Std

namespace CanonLaw.BookII.Canon280

/- Canon 280: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Existing common life to be preserved as far as possible; recommendation otherwise. -/
def commonLifePreservationDuty (existingClericsCommonLife : Bool) (feasiblePreservation : Bool) : Bool :=
  (existingClericsCommonLife && feasiblePreservation)

/-- Sufficient local test: fixing feasiblePreservation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem commonLifePreservationDuty_blocked (existingClericsCommonLife : Bool) :
    commonLifePreservationDuty existingClericsCommonLife false = false := by
  cases existingClericsCommonLife <;> decide

/-- [main] Recommendation separate from preserving existing common life. -/
def commonLifeRecommended (cleric : Bool) : Bool :=
  cleric

end CanonLaw.BookII.Canon280
