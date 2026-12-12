import Std

namespace CanonLaw.BookI.Canon28

/- Canon 28: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann23-28_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Law-based revocation only; subject to transitional c.5. -/
def revocationByLaw (contrary : Bool) (priorContraryOrBeyond : Bool) (expressMention : Bool) (centenary : Bool) (immemorial : Bool) (universalLaw : Bool) (particularCustom : Bool) : Bool :=
  (contrary && priorContraryOrBeyond && (expressMention || ((!centenary) && (!immemorial) && (!(universalLaw && particularCustom)))))

/-- Sufficient local test: fixing priorContraryOrBeyond = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem revocationByLaw_blocked (contrary : Bool) (expressMention : Bool) (centenary : Bool) (immemorial : Bool) (universalLaw : Bool) (particularCustom : Bool) :
    revocationByLaw contrary false expressMention centenary immemorial universalLaw particularCustom = false := by
  cases contrary <;> cases expressMention <;> cases centenary <;> cases immemorial <;> cases universalLaw <;> cases particularCustom <;> decide

/-- Sufficient local test: fixing contrary = true, priorContraryOrBeyond = true, expressMention = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem revocationByLaw_sufficient (centenary : Bool) (immemorial : Bool) (universalLaw : Bool) (particularCustom : Bool) :
    revocationByLaw true true true centenary immemorial universalLaw particularCustom = true := by
  cases centenary <;> cases immemorial <;> cases universalLaw <;> cases particularCustom <;> decide

/-- Custom-based revocation; subject to c.5 and valid new custom. -/
def revocationByCustom (contraryCustom : Bool) (priorContraryOrBeyond : Bool) : Bool :=
  (contraryCustom && priorContraryOrBeyond)

/-- Sufficient local test: fixing priorContraryOrBeyond = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem revocationByCustom_blocked (contraryCustom : Bool) :
    revocationByCustom contraryCustom false = false := by
  cases contraryCustom <;> decide

end CanonLaw.BookI.Canon28
