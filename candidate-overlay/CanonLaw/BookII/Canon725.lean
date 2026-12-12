import Std

namespace CanonLaw.BookII.Canon725

/- Canon 725: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Associated participation not full incorporation. -/
def associationGate (otherFaithful : Bool) (constitutionalBond : Bool) : Bool :=
  (otherFaithful && constitutionalBond)

/-- Sufficient local test: fixing constitutionalBond = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem associationGate_blocked (otherFaithful : Bool) :
    associationGate otherFaithful false = false := by
  cases otherFaithful <;> decide

end CanonLaw.BookII.Canon725
