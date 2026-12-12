import Std

namespace CanonLaw.BookI.Canon101

/- Canon 101: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: place at birth; priority of common domicile over quasi, actual place returned by separate typed model. -/
def commonParentalOrigin (sharedDomicile : Bool) (sharedQuasi : Bool) (noDomicileApplicable : Bool) : Bool :=
  (sharedDomicile || (sharedQuasi && noDomicileApplicable))

/-- Sufficient local test: fixing sharedDomicile = false, noDomicileApplicable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem commonParentalOrigin_blocked (sharedQuasi : Bool) :
    commonParentalOrigin false sharedQuasi false = false := by
  cases sharedQuasi <;> decide

/-- Sufficient local test: fixing sharedDomicile = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem commonParentalOrigin_sufficient (sharedQuasi : Bool) (noDomicileApplicable : Bool) :
    commonParentalOrigin true sharedQuasi noDomicileApplicable = true := by
  cases sharedQuasi <;> cases noDomicileApplicable <;> decide

/-- §1: mother's applicable home when parents differ; unusual mixed cases open. -/
def maternalOrigin (parentsDifferent : Bool) (applicableMaternalHome : Bool) : Bool :=
  (parentsDifferent && applicableMaternalHome)

/-- Sufficient local test: fixing applicableMaternalHome = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem maternalOrigin_blocked (parentsDifferent : Bool) :
    maternalOrigin parentsDifferent false = false := by
  cases parentsDifferent <;> decide

/-- §2: actual birthplace. -/
def birthplaceOrigin (childOfTransients : Bool) : Bool :=
  childOfTransients

/-- §2: place of discovery; priority in overlapping cases requires facts. -/
def foundPlaceOrigin (abandonedChild : Bool) : Bool :=
  abandonedChild

end CanonLaw.BookI.Canon101
