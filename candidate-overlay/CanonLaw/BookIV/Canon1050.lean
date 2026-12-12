import Std

namespace CanonLaw.BookIV.Canon1050

/- Canon 1050: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 3: additional documentation for married candidates. -/
def marriedPermanentDeaconDocuments (marriedCandidate : Bool) (marriageTestimony : Bool) (wifeConsentTestimony : Bool) : Bool :=
  (marriedCandidate && marriageTestimony && wifeConsentTestimony)

/-- Sufficient local test: fixing wifeConsentTestimony = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriedPermanentDeaconDocuments_blocked (marriedCandidate : Bool) (marriageTestimony : Bool) :
    marriedPermanentDeaconDocuments marriedCandidate marriageTestimony false = false := by
  cases marriedCandidate <;> cases marriageTestimony <;> decide

/-- maini1: Testimonial of studies. -/
def studiesTestimonialRequired (ordersCandidate : Bool) : Bool :=
  ordersCandidate

/-- maini2: Testimonial of prior diaconate. -/
def diaconateTestimonialRequired (presbyterateCandidate : Bool) : Bool :=
  presbyterateCandidate

/-- maini3: Baptism confirmation ministries and declaration records; married candidate additional records. -/
def diaconalInitiationDocumentsRequired (diaconateCandidate : Bool) : Bool :=
  diaconateCandidate

end CanonLaw.BookIV.Canon1050
