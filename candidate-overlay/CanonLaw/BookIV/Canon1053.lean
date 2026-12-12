import Std

namespace CanonLaw.BookIV.Canon1053

/- Canon 1053: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: register and preserve documents. -/
def ordinationRegistrationDuty (ordinationConferred : Bool) : Bool :=
  ordinationConferred

/-- p2: Authentic testimonial to ordained; presentation to own ordinary for external ordination. -/
def ordinationTestimonialDuty (ordainingBishop : Bool) (ordinationOccurred : Bool) : Bool :=
  (ordainingBishop && ordinationOccurred)

/-- Sufficient local test: fixing ordinationOccurred = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinationTestimonialDuty_blocked (ordainingBishop : Bool) :
    ordinationTestimonialDuty ordainingBishop false = false := by
  cases ordainingBishop <;> decide

/-- Required entries and document preservation at curia of place. -/
def ordinationRegisterFields (ordinandNames : Bool) (ministerName : Bool) (place : Bool) (date : Bool) (documentsPreserved : Bool) : Bool :=
  (ordinandNames && ministerName && place && date && documentsPreserved)

/-- Sufficient local test: fixing documentsPreserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinationRegisterFields_blocked (ordinandNames : Bool) (ministerName : Bool) (place : Bool) (date : Bool) :
    ordinationRegisterFields ordinandNames ministerName place date false = false := by
  cases ordinandNames <;> cases ministerName <;> cases place <;> cases date <;> decide

end CanonLaw.BookIV.Canon1053
