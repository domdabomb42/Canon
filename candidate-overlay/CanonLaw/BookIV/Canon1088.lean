import Std

namespace CanonLaw.BookIV.Canon1088

/- Canon 1088: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Perpetual public chastity vow impediment. -/
def vowInvalidity (publicPerpetualChastityVow : Bool) (religiousInstitute : Bool) (notDispensed : Bool) : Bool :=
  (publicPerpetualChastityVow && religiousInstitute && notDispensed)

/-- Sufficient local test: fixing notDispensed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vowInvalidity_blocked (publicPerpetualChastityVow : Bool) (religiousInstitute : Bool) :
    vowInvalidity publicPerpetualChastityVow religiousInstitute false = false := by
  cases publicPerpetualChastityVow <;> cases religiousInstitute <;> decide

end CanonLaw.BookIV.Canon1088
