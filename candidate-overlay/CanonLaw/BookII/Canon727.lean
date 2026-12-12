import Std

namespace CanonLaw.BookII.Canon727

/- Canon 727: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: through moderator to Holy See. -/
def pontificalDeparturePetition (perpetuallyIncorporated : Bool) (pontificalRight : Bool) (seeksDeparture : Bool) : Bool :=
  (perpetuallyIncorporated && pontificalRight && seeksDeparture)

/-- Sufficient local test: fixing seeksDeparture = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pontificalDeparturePetition_blocked (perpetuallyIncorporated : Bool) (pontificalRight : Bool) :
    pontificalDeparturePetition perpetuallyIncorporated pontificalRight false = false := by
  cases perpetuallyIncorporated <;> cases pontificalRight <;> decide

/-- [p2] c.693 restriction preserved. -/
def secularClericDeparture693Gate (clericIncardinatedInInstitute : Bool) (canon693Observed : Bool) : Bool :=
  (clericIncardinatedInInstitute && canon693Observed)

/-- Sufficient local test: fixing canon693Observed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secularClericDeparture693Gate_blocked (clericIncardinatedInInstitute : Bool) :
    secularClericDeparture693Gate clericIncardinatedInInstitute false = false := by
  cases clericIncardinatedInInstitute <;> decide

end CanonLaw.BookII.Canon727
