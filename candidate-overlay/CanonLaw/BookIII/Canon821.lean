import Std

namespace CanonLaw.BookIII.Canon821

/- Canon 821: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Provision as feasible. -/
def religiousSciencesInstituteDuty (conferenceOrDiocesanBishop : Bool) (possible : Bool) : Bool :=
  (conferenceOrDiocesanBishop && possible)

/-- Sufficient local test: fixing possible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousSciencesInstituteDuty_blocked (conferenceOrDiocesanBishop : Bool) :
    religiousSciencesInstituteDuty conferenceOrDiocesanBishop false = false := by
  cases conferenceOrDiocesanBishop <;> decide

end CanonLaw.BookIII.Canon821
