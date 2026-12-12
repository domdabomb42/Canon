import Std

namespace CanonLaw.BookIV.Canon1085

/- Canon 1085: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: even if not consummated. -/
def priorBondInvalidity (boundByPriorMarriage : Bool) : Bool :=
  boundByPriorMarriage

/-- p2: Proof prerequisite before new marriage. -/
def priorBondProofLiceityBar (priorMarriage : Bool) (allegedInvalidOrDissolved : Bool) (establishedLegitimatelyAndCertainly : Bool) : Bool :=
  (priorMarriage && allegedInvalidOrDissolved && (!establishedLegitimatelyAndCertainly))

/-- Sufficient local test: fixing establishedLegitimatelyAndCertainly = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priorBondProofLiceityBar_blocked (priorMarriage : Bool) (allegedInvalidOrDissolved : Bool) :
    priorBondProofLiceityBar priorMarriage allegedInvalidOrDissolved true = false := by
  cases priorMarriage <;> cases allegedInvalidOrDissolved <;> decide

end CanonLaw.BookIV.Canon1085
