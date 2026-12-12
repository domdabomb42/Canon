import Std

namespace CanonLaw.BookVI.Canon1352

/- Canon 1352: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: reception prohibition suspended. -/
def deathReceptionException (penaltyProhibitsReception : Bool) (dangerOfDeath : Bool) : Bool :=
  (penaltyProhibitsReception && dangerOfDeath)

/-- Sufficient local test: fixing dangerOfDeath = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deathReceptionException_blocked (penaltyProhibitsReception : Bool) :
    deathReceptionException penaltyProhibitsReception false = false := by
  cases penaltyProhibitsReception <;> decide

/-- Suspend observance only to extent necessary to avoid risk; not remission. -/
def nonNotoriousPenaltyObservationException (undeclaredAutomaticPenalty : Bool) (notLocallyNotorious : Bool) (graveScandalOrReputationRisk : Bool) : Bool :=
  (undeclaredAutomaticPenalty && notLocallyNotorious && graveScandalOrReputationRisk)

/-- Sufficient local test: fixing graveScandalOrReputationRisk = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonNotoriousPenaltyObservationException_blocked (undeclaredAutomaticPenalty : Bool) (notLocallyNotorious : Bool) :
    nonNotoriousPenaltyObservationException undeclaredAutomaticPenalty notLocallyNotorious false = false := by
  cases undeclaredAutomaticPenalty <;> cases notLocallyNotorious <;> decide

end CanonLaw.BookVI.Canon1352
