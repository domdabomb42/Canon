import Std

namespace CanonLaw.BookVI.Canon1349

/- Canon 1349: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No perpetual penalty in stated case. -/
def indeterminatePenaltyPerpetualBar (indeterminatePenalty : Bool) (noContraryLaw : Bool) (perpetualPenalty : Bool) : Bool :=
  (indeterminatePenalty && noContraryLaw && perpetualPenalty)

/-- Sufficient local test: fixing perpetualPenalty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem indeterminatePenaltyPerpetualBar_blocked (indeterminatePenalty : Bool) (noContraryLaw : Bool) :
    indeterminatePenaltyPerpetualBar indeterminatePenalty noContraryLaw false = false := by
  cases indeterminatePenalty <;> cases noContraryLaw <;> decide

/-- Graver penalties restricted to case necessity. -/
def indeterminateGraverPenaltyGate (indeterminatePenalty : Bool) (noContraryLaw : Bool) (caseReallyDemandsGraverPenalty : Bool) : Bool :=
  (indeterminatePenalty && noContraryLaw && caseReallyDemandsGraverPenalty)

/-- Sufficient local test: fixing caseReallyDemandsGraverPenalty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem indeterminateGraverPenaltyGate_blocked (indeterminatePenalty : Bool) (noContraryLaw : Bool) :
    indeterminateGraverPenaltyGate indeterminatePenalty noContraryLaw false = false := by
  cases indeterminatePenalty <;> cases noContraryLaw <;> decide

end CanonLaw.BookVI.Canon1349
