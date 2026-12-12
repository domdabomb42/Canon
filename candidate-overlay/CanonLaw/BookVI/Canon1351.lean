import Std

namespace CanonLaw.BookVI.Canon1351

/- Canon 1351: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Penalty persists despite authority cessation. -/
def penaltySurvivesAuthority (penaltyBinding : Bool) (authorityCeased : Bool) (noExpressException : Bool) : Bool :=
  (penaltyBinding && authorityCeased && noExpressException)

/-- Sufficient local test: fixing noExpressException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penaltySurvivesAuthority_blocked (penaltyBinding : Bool) (authorityCeased : Bool) :
    penaltySurvivesAuthority penaltyBinding authorityCeased false = false := by
  cases penaltyBinding <;> cases authorityCeased <;> decide

end CanonLaw.BookVI.Canon1351
