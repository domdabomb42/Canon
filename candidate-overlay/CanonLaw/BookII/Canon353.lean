import Std

namespace CanonLaw.BookII.Canon353

/- Canon 353: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: public character limited to specified ordinary consistory. -/
def publicConsistoryGate (ordinaryConsistory : Bool) (solemnities : Bool) : Bool :=
  (ordinaryConsistory && solemnities)

/-- Sufficient local test: fixing solemnities = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicConsistoryGate_blocked (ordinaryConsistory : Bool) :
    publicConsistoryGate ordinaryConsistory false = false := by
  cases ordinaryConsistory <;> decide

/-- [p1] Both categories of consistory. -/
def consistoryConvocationGate (papalConvocation : Bool) (popePresides : Bool) : Bool :=
  (papalConvocation && popePresides)

/-- Sufficient local test: fixing popePresides = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consistoryConvocationGate_blocked (papalConvocation : Bool) :
    consistoryConvocationGate papalConvocation false = false := by
  cases papalConvocation <;> decide

/-- [p2] Minimum convocation category, not exclusion of other cardinals. -/
def ordinaryConsistoryConsultationGate (ordinaryConsistory : Bool) (cardinalPresentInRome : Bool) : Bool :=
  (ordinaryConsistory && cardinalPresentInRome)

/-- Sufficient local test: fixing cardinalPresentInRome = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryConsistoryConsultationGate_blocked (ordinaryConsistory : Bool) :
    ordinaryConsistoryConsultationGate ordinaryConsistory false = false := by
  cases ordinaryConsistory <;> decide

/-- [p3] All cardinals called. -/
def extraordinaryConsistoryConvocationDuty (extraordinaryConsistory : Bool) (cardinal : Bool) : Bool :=
  (extraordinaryConsistory && cardinal)

/-- Sufficient local test: fixing cardinal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extraordinaryConsistoryConvocationDuty_blocked (extraordinaryConsistory : Bool) :
    extraordinaryConsistoryConvocationDuty extraordinaryConsistory false = false := by
  cases extraordinaryConsistory <;> decide

end CanonLaw.BookII.Canon353
