import Std

namespace CanonLaw.BookVI.Canon1363

/- Canon 1363: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: execution action extinguished, period under 1362. -/
def executionPrescriptionGate (executionDecreeNotNotified : Bool) (applicablePeriodExpiredSinceResJudicata : Bool) : Bool :=
  (executionDecreeNotNotified && applicablePeriodExpiredSinceResJudicata)

/-- Sufficient local test: fixing applicablePeriodExpiredSinceResJudicata = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executionPrescriptionGate_blocked (executionDecreeNotNotified : Bool) :
    executionPrescriptionGate executionDecreeNotNotified false = false := by
  cases executionDecreeNotNotified <;> decide

/-- Apply execution prescription with appropriate modifications. -/
def extraJudicialExecutionPrescriptionExtension (extraJudicialPenaltyDecree : Bool) : Bool :=
  extraJudicialPenaltyDecree

end CanonLaw.BookVI.Canon1363
