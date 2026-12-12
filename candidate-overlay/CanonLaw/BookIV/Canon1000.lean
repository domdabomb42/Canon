import Std

namespace CanonLaw.BookIV.Canon1000

/- Canon 1000: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §1: necessity exception to ordinary anointings. -/
def singleAnointingException (necessity : Bool) (singleAnointing : Bool) (entireFormula : Bool) : Bool :=
  (necessity && singleAnointing && entireFormula)

/-- Sufficient local test: fixing entireFormula = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem singleAnointingException_blocked (necessity : Bool) (singleAnointing : Bool) :
    singleAnointingException necessity singleAnointing false = false := by
  cases necessity <;> cases singleAnointing <;> decide

/-- p2: Exception to personal hand anointing. -/
def instrumentAnointingException (graveReason : Bool) : Bool :=
  graveReason

/-- Normal rite or necessity exception; not full validity judgment. -/
def anointingRiteCompliance (prescribedWordsOrderManner : Bool) (necessity : Bool) (singleForeheadOrOtherPart : Bool) (entireFormula : Bool) : Bool :=
  (prescribedWordsOrderManner || (necessity && singleForeheadOrOtherPart && entireFormula))

/-- Sufficient local test: fixing prescribedWordsOrderManner = false, entireFormula = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem anointingRiteCompliance_blocked (necessity : Bool) (singleForeheadOrOtherPart : Bool) :
    anointingRiteCompliance false necessity singleForeheadOrOtherPart false = false := by
  cases necessity <;> cases singleForeheadOrOtherPart <;> decide

/-- Sufficient local test: fixing prescribedWordsOrderManner = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem anointingRiteCompliance_sufficient (necessity : Bool) (singleForeheadOrOtherPart : Bool) (entireFormula : Bool) :
    anointingRiteCompliance true necessity singleForeheadOrOtherPart entireFormula = true := by
  cases necessity <;> cases singleForeheadOrOtherPart <;> cases entireFormula <;> decide

end CanonLaw.BookIV.Canon1000
