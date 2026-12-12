import Std

namespace CanonLaw.BookII.Canon710

/- Canon 710: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Institutional characteristic, not sufficient canonical erection. -/
def secularInstituteClassification (consecratedLifeInstitute : Bool) (livingInWorld : Bool) : Bool :=
  (consecratedLifeInstitute && livingInWorld)

/-- Sufficient local test: fixing livingInWorld = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secularInstituteClassification_blocked (consecratedLifeInstitute : Bool) :
    secularInstituteClassification consecratedLifeInstitute false = false := by
  cases consecratedLifeInstitute <;> decide

end CanonLaw.BookII.Canon710
