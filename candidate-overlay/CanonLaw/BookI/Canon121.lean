import Std

namespace CanonLaw.BookI.Canon121

/- Canon 121: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Transfer of patrimonial rights and obligations; distribution remains constrained by donor intent and acquired rights. -/
def succession (publicPredecessors : Bool) (merged : Bool) (newJuridicPerson : Bool) : Bool :=
  (publicPredecessors && merged && newJuridicPerson)

/-- Sufficient local test: fixing newJuridicPerson = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem succession_blocked (publicPredecessors : Bool) (merged : Bool) :
    succession publicPredecessors merged false = false := by
  cases publicPredecessors <;> cases merged <;> decide

/-- Merged juridic person must respect founders/donors and acquired rights, independent from succession. -/
def protectedAllocationDuty (publicMerger : Bool) : Bool :=
  publicMerger

end CanonLaw.BookI.Canon121
