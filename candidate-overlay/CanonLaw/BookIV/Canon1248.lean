import Std

namespace CanonLaw.BookIV.Canon1248

/- Canon 1248: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1244-1253_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: fulfillment route. -/
def attendanceSatisfies (massInCatholicRite : Bool) (feastDay : Bool) (precedingEvening : Bool) : Bool :=
  (massInCatholicRite && (feastDay || precedingEvening))

/-- Sufficient local test: fixing massInCatholicRite = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem attendanceSatisfies_blocked (feastDay : Bool) (precedingEvening : Bool) :
    attendanceSatisfies false feastDay precedingEvening = false := by
  cases feastDay <;> cases precedingEvening <;> decide

/-- Sufficient local test: fixing massInCatholicRite = true, precedingEvening = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem attendanceSatisfies_sufficient (feastDay : Bool) :
    attendanceSatisfies true feastDay true = true := by
  cases feastDay <;> decide

/-- p2: Recommendation, not automatic equivalence to Mass attendance. -/
def wordOrPrayerRecommendation (massImpossible : Bool) (absenceMinisterOrGraveCause : Bool) : Bool :=
  (massImpossible && absenceMinisterOrGraveCause)

/-- Sufficient local test: fixing absenceMinisterOrGraveCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem wordOrPrayerRecommendation_blocked (massImpossible : Bool) :
    wordOrPrayerRecommendation massImpossible false = false := by
  cases massImpossible <;> decide

end CanonLaw.BookIV.Canon1248
