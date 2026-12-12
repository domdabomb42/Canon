import Std

namespace CanonLaw.BookII.Canon358

/- Canon 358: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Mandate bounds competence. -/
def envoyCompetenceGate (papalSpecialEnvoy : Bool) (matterEntrusted : Bool) : Bool :=
  (papalSpecialEnvoy && matterEntrusted)

/-- Sufficient local test: fixing matterEntrusted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem envoyCompetenceGate_blocked (papalSpecialEnvoy : Bool) :
    envoyCompetenceGate papalSpecialEnvoy false = false := by
  cases papalSpecialEnvoy <;> decide

end CanonLaw.BookII.Canon358
