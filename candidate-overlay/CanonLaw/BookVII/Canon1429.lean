import Std

namespace CanonLaw.BookVII.Canon1429

/- Canon 1429: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- President may substitute relator. -/
def relatorSubstitutionGate (president : Bool) (justCause : Bool) : Bool :=
  (president && justCause)

/-- Sufficient local test: fixing justCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem relatorSubstitutionGate_blocked (president : Bool) :
    relatorSubstitutionGate president false = false := by
  cases president <;> decide

/-- Designate a judge of college to report and write sentence. -/
def relatorDesignationDuty (collegePresident : Bool) : Bool :=
  collegePresident

end CanonLaw.BookVII.Canon1429
