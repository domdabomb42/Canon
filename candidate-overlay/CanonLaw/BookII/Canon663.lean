import Std

namespace CanonLaw.BookII.Canon663

/- Canon 663: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §5: annual retreat. -/
def annualRetreatDuty (religious : Bool) : Bool :=
  religious

/-- [p1] Contemplation and union with God first duty. -/
def religiousPrayerPriorityDuty (religiousMember : Bool) : Bool :=
  religiousMember

/-- [p2] Every effort to participate, receive and adore; not categorical impossibility-blind attendance. -/
def dailyEucharistEffortDuty (religiousMember : Bool) : Bool :=
  religiousMember

/-- [p3] Does not supersede clerical hours obligation. -/
def religiousHoursProperLawDuty (religiousMember : Bool) (hoursRequiredByProperLaw : Bool) : Bool :=
  (religiousMember && hoursRequiredByProperLaw)

/-- Sufficient local test: fixing hoursRequiredByProperLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousHoursProperLawDuty_blocked (religiousMember : Bool) :
    religiousHoursProperLawDuty religiousMember false = false := by
  cases religiousMember <;> decide

/-- [p4] Distinct devotional obligation. -/
def religiousMarianDevotionDuty (religiousMember : Bool) : Bool :=
  religiousMember

end CanonLaw.BookII.Canon663
