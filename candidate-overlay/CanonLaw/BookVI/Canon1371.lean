import Std

namespace CanonLaw.BookVI.Canon1371

/- Canon 1371: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §6: offence ground for required reporting omission. -/
def reportingOffenceGround (canonicalDutyToReport : Bool) (neglectsReport : Bool) : Bool :=
  (canonicalDutyToReport && neglectsReport)

/-- Sufficient local test: fixing neglectsReport = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reportingOffenceGround_blocked (canonicalDutyToReport : Bool) :
    reportingOffenceGround canonicalDutyToReport false = false := by
  cases canonicalDutyToReport <;> decide

/-- Censure, deprivation or other listed sanctions according to gravity. -/
def persistentDisobedienceGround (lawfulCommandOrProhibition : Bool) (competentAuthority : Bool) (warned : Bool) (persistsDisobedience : Bool) : Bool :=
  (lawfulCommandOrProhibition && competentAuthority && warned && persistsDisobedience)

/-- Sufficient local test: fixing persistsDisobedience = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem persistentDisobedienceGround_blocked (lawfulCommandOrProhibition : Bool) (competentAuthority : Bool) (warned : Bool) :
    persistentDisobedienceGround lawfulCommandOrProhibition competentAuthority warned false = false := by
  cases lawfulCommandOrProhibition <;> cases competentAuthority <;> cases warned <;> decide

/-- Listed expiatory sanction ground. -/
def penaltyObligationViolationGround (violatesObligationImposedByPenalty : Bool) : Bool :=
  violatesObligationImposedByPenalty

/-- Just penalty ground. -/
def ecclesiasticalPerjuryGround (perjury : Bool) (assertionOrPromiseBeforeEcclesiasticalAuthority : Bool) : Bool :=
  (perjury && assertionOrPromiseBeforeEcclesiasticalAuthority)

/-- Sufficient local test: fixing assertionOrPromiseBeforeEcclesiasticalAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ecclesiasticalPerjuryGround_blocked (perjury : Bool) :
    ecclesiasticalPerjuryGround perjury false = false := by
  cases perjury <;> decide

/-- Listed expiatory sanction ground. -/
def pontificalSecretViolationGround (violatesPontificalSecretDuty : Bool) : Bool :=
  violatesPontificalSecretDuty

/-- Just penalty, censure possible. -/
def executiveSentenceNeglectGround (dutyToExecuteSentence : Bool) (failsToObserveDuty : Bool) : Bool :=
  (dutyToExecuteSentence && failsToObserveDuty)

/-- Sufficient local test: fixing failsToObserveDuty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executiveSentenceNeglectGround_blocked (dutyToExecuteSentence : Bool) :
    executiveSentenceNeglectGround dutyToExecuteSentence false = false := by
  cases dutyToExecuteSentence <;> decide

end CanonLaw.BookVI.Canon1371
