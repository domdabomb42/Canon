import Std

namespace CanonLaw.BookII.Canon702

/- Canon 702: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: equity and charity despite no remuneration claim under §1. -/
def equityDuty (institute : Bool) (separatedMember : Bool) : Bool :=
  (institute && separatedMember)

/-- Sufficient local test: fixing separatedMember = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem equityDuty_blocked (institute : Bool) :
    equityDuty institute false = false := by
  cases institute <;> decide

/-- [p1] No claim under this canon for prior work; equity/charity duty and other applicable law separate. -/
def departurePastWorkClaimBar (legitimatelyDepartedOrDismissed : Bool) (claimForWorkAsMember : Bool) : Bool :=
  (legitimatelyDepartedOrDismissed && claimForWorkAsMember)

/-- Sufficient local test: fixing claimForWorkAsMember = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem departurePastWorkClaimBar_blocked (legitimatelyDepartedOrDismissed : Bool) :
    departurePastWorkClaimBar legitimatelyDepartedOrDismissed false = false := by
  cases legitimatelyDepartedOrDismissed <;> decide

end CanonLaw.BookII.Canon702
