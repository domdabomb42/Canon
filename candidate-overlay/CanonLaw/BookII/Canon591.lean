import Std

namespace CanonLaw.BookII.Canon591

/- Canon 591: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Authority to exempt, not automatic exemption. -/
def exemptionCompetence (romanPontiff : Bool) (commonAdvantage : Bool) : Bool :=
  (romanPontiff && commonAdvantage)

/-- Sufficient local test: fixing commonAdvantage = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exemptionCompetence_blocked (romanPontiff : Bool) :
    exemptionCompetence romanPontiff false = false := by
  cases romanPontiff <;> decide

end CanonLaw.BookII.Canon591
