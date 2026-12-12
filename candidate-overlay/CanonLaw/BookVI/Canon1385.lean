import Std

namespace CanonLaw.BookVI.Canon1385

/- Canon 1385: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Statutory ground for sanctions; no determination of real case. -/
def solicitationOffenceGround (priest : Bool) (prohibitedSolicitationInOrUnderPretextConfession : Bool) : Bool :=
  (priest && prohibitedSolicitationInOrUnderPretextConfession)

/-- Sufficient local test: fixing prohibitedSolicitationInOrUnderPretextConfession = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem solicitationOffenceGround_blocked (priest : Bool) :
    solicitationOffenceGround priest false = false := by
  cases priest <;> decide

/-- Dismissal mandatory in more serious cases, subject to general adjudication and procedure. -/
def solicitationSeriousDismissalDuty (offence1385 : Bool) (moreSeriousCase : Bool) : Bool :=
  (offence1385 && moreSeriousCase)

/-- Sufficient local test: fixing moreSeriousCase = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem solicitationSeriousDismissalDuty_blocked (offence1385 : Bool) :
    solicitationSeriousDismissalDuty offence1385 false = false := by
  cases offence1385 <;> decide

end CanonLaw.BookVI.Canon1385
