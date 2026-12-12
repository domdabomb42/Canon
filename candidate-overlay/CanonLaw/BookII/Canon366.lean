import Std

namespace CanonLaw.BookII.Canon366

/- Canon 366: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 1: exception for marriage. -/
def legationExemption (seatOfLegation : Bool) (marriageCelebrationMatter : Bool) : Bool :=
  (seatOfLegation && (!marriageCelebrationMatter))

/-- Sufficient local test: fixing marriageCelebrationMatter = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legationExemption_blocked (seatOfLegation : Bool) :
    legationExemption seatOfLegation true = false := by
  cases seatOfLegation <;> decide

/-- [main] Advance notice insofar as possible; no blanket sacramental exception. -/
def legateLiturgicalPermission (papalLegate : Bool) (churchInLegation : Bool) (notificationPossible : Bool) (ordinariesNotified : Bool) : Bool :=
  (papalLegate && churchInLegation && ((!notificationPossible) || ordinariesNotified))

/-- Sufficient local test: fixing churchInLegation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateLiturgicalPermission_blocked (papalLegate : Bool) (notificationPossible : Bool) (ordinariesNotified : Bool) :
    legateLiturgicalPermission papalLegate false notificationPossible ordinariesNotified = false := by
  cases papalLegate <;> cases notificationPossible <;> cases ordinariesNotified <;> decide

/-- Sufficient local test: fixing papalLegate = true, churchInLegation = true, ordinariesNotified = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateLiturgicalPermission_sufficient (notificationPossible : Bool) :
    legateLiturgicalPermission true true notificationPossible true = true := by
  cases notificationPossible <;> decide

end CanonLaw.BookII.Canon366
