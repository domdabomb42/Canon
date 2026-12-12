import Std

namespace CanonLaw.BookII.Canon291

/- Canon 291: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- State loss does not imply celibacy dispensation except c.290 n.1 case; papal dispensation distinct. -/
def celibacyDispensationNotImplied (lostState : Bool) (invalidOrdinationDeclaration : Bool) : Bool :=
  (lostState && (!invalidOrdinationDeclaration))

/-- Sufficient local test: fixing invalidOrdinationDeclaration = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem celibacyDispensationNotImplied_blocked (lostState : Bool) :
    celibacyDispensationNotImplied lostState true = false := by
  cases lostState <;> decide

/-- [main] Exclusive competence; not proof of actual dispensation. -/
def celibacyDispensationCompetence (romanPontiff : Bool) : Bool :=
  romanPontiff

end CanonLaw.BookII.Canon291
