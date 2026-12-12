import Std

namespace CanonLaw.BookII.Canon729

/- Canon 729: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Additional grounds; procedure and amended cross-references separately reviewed. -/
def additionalDismissalGround (constitutionSpecified : Bool) (grave : Bool) (external : Bool) (attributable : Bool) (legallyProven : Bool) : Bool :=
  (constitutionSpecified && grave && external && attributable && legallyProven)

/-- Sufficient local test: fixing legallyProven = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalDismissalGround_blocked (constitutionSpecified : Bool) (grave : Bool) (external : Bool) (attributable : Bool) :
    additionalDismissalGround constitutionSpecified grave external attributable false = false := by
  cases constitutionSpecified <;> cases grave <;> cases external <;> cases attributable <;> decide

/-- [main] 2019 c.694 §1 nn.1–2 only; twelve-month absence not automatically imported. -/
def secularAutomaticDismissalGround2019 (notoriousFaithDefection : Bool) (marriageAttempt : Bool) : Bool :=
  (notoriousFaithDefection || marriageAttempt)

/-- Sufficient local test: fixing marriageAttempt = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secularAutomaticDismissalGround2019_sufficient (notoriousFaithDefection : Bool) :
    secularAutomaticDismissalGround2019 notoriousFaithDefection true = true := by
  cases notoriousFaithDefection <;> decide

end CanonLaw.BookII.Canon729
