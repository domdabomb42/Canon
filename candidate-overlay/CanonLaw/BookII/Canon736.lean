import Std

namespace CanonLaw.BookII.Canon736

/- Canon 736: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann731-746_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: default incardination. -/
def defaultSocietyIncardination (clericalSociety : Bool) (cleric : Bool) (constitutionsOtherwise : Bool) : Bool :=
  (clericalSociety && cleric && (!constitutionsOtherwise))

/-- Sufficient local test: fixing constitutionsOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem defaultSocietyIncardination_blocked (clericalSociety : Bool) (cleric : Bool) :
    defaultSocietyIncardination clericalSociety cleric true = false := by
  cases clericalSociety <;> cases cleric <;> decide

/-- [p2] Observe norms for secular clergy while respecting society's nature. -/
def societyHolyOrdersFormationLawDuty (societyClericInFormation : Bool) : Bool :=
  societyClericInFormation

end CanonLaw.BookII.Canon736
