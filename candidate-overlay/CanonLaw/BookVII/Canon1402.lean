import Std

namespace CanonLaw.BookVII.Canon1402

/- Canon 1402: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- General procedural scope. -/
def generalTribunalNormScope (churchTribunal : Bool) (noSpecialApostolicTribunalNormConflict : Bool) : Bool :=
  (churchTribunal && noSpecialApostolicTribunalNormConflict)

/-- Sufficient local test: fixing noSpecialApostolicTribunalNormConflict = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem generalTribunalNormScope_blocked (churchTribunal : Bool) :
    generalTribunalNormScope churchTribunal false = false := by
  cases churchTribunal <;> decide

/-- main: General procedure without prejudice to special tribunal norms. -/
def apostolicTribunalSpecialNormsPreserved (apostolicTribunal : Bool) (specialNormApplicable : Bool) : Bool :=
  (apostolicTribunal && specialNormApplicable)

/-- Sufficient local test: fixing specialNormApplicable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem apostolicTribunalSpecialNormsPreserved_blocked (apostolicTribunal : Bool) :
    apostolicTribunalSpecialNormsPreserved apostolicTribunal false = false := by
  cases apostolicTribunal <;> decide

end CanonLaw.BookVII.Canon1402
