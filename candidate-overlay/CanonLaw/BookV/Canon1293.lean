import Std

namespace CanonLaw.BookV.Canon1293

/- Canon 1293: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: above minimum value additional conditions. -/
def alienationAdditionalGate (justCause : Bool) (writtenExpertAppraisal : Bool) : Bool :=
  (justCause && writtenExpertAppraisal)

/-- Sufficient local test: fixing writtenExpertAppraisal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem alienationAdditionalGate_blocked (justCause : Bool) :
    alienationAdditionalGate justCause false = false := by
  cases justCause <;> decide

/-- §1 n.1: just cause necessary above minimum. -/
def justCauseRequired (aboveMinimum : Bool) : Bool :=
  aboveMinimum

/-- §1 n.2: written expert appraisal needed. -/
def expertWrittenAppraisalRequired (aboveMinimum : Bool) : Bool :=
  aboveMinimum

/-- §2: additional safeguards against harm. -/
def additionalPrecautionDuty (alienation : Bool) (precautionPrescribedByLegitimateAuthority : Bool) : Bool :=
  (alienation && precautionPrescribedByLegitimateAuthority)

/-- Sufficient local test: fixing precautionPrescribedByLegitimateAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalPrecautionDuty_blocked (alienation : Bool) :
    additionalPrecautionDuty alienation false = false := by
  cases alienation <;> decide

end CanonLaw.BookV.Canon1293
