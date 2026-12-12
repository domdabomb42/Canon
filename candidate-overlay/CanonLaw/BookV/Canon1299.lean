import Std

namespace CanonLaw.BookV.Canon1299

/- Canon 1299: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: capacity to give for pious causes. -/
def piousDispositionCapacity (freeDispositionNaturalAndCanonLaw : Bool) : Bool :=
  freeDispositionNaturalAndCanonLaw

/-- §2: civil formalities where possible. -/
def civilTestamentFormalitiesDuty (mortisCausa : Bool) (churchBeneficiary : Bool) (civilFormalitiesPossible : Bool) : Bool :=
  (mortisCausa && churchBeneficiary && civilFormalitiesPossible)

/-- Sufficient local test: fixing civilFormalitiesPossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilTestamentFormalitiesDuty_blocked (mortisCausa : Bool) (churchBeneficiary : Bool) :
    civilTestamentFormalitiesDuty mortisCausa churchBeneficiary false = false := by
  cases mortisCausa <;> cases churchBeneficiary <;> decide

/-- §2: remind heirs of duty to fulfill will; not civil enforceability finding. -/
def heirAdmonitionDuty (mortisCausa : Bool) (churchBeneficiary : Bool) (civilFormalitiesOmitted : Bool) : Bool :=
  (mortisCausa && churchBeneficiary && civilFormalitiesOmitted)

/-- Sufficient local test: fixing civilFormalitiesOmitted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem heirAdmonitionDuty_blocked (mortisCausa : Bool) (churchBeneficiary : Bool) :
    heirAdmonitionDuty mortisCausa churchBeneficiary false = false := by
  cases mortisCausa <;> cases churchBeneficiary <;> decide

end CanonLaw.BookV.Canon1299
