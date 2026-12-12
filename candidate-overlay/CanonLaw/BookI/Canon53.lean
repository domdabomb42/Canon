import Std

namespace CanonLaw.BookI.Canon53

/- Canon 53: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Special over general decree in explicitly particular matters. -/
def particularPrevails (contrary : Bool) (specificMatter : Bool) (particularAgainstGeneral : Bool) : Bool :=
  (contrary && specificMatter && particularAgainstGeneral)

/-- Sufficient local test: fixing particularAgainstGeneral = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularPrevails_blocked (contrary : Bool) (specificMatter : Bool) :
    particularPrevails contrary specificMatter false = false := by
  cases contrary <;> cases specificMatter <;> decide

/-- Equally general or particular decrees: later modifies only inconsistent extent. -/
def laterModifies (contrary : Bool) (sameSpecificity : Bool) (strictlyLater : Bool) : Bool :=
  (contrary && sameSpecificity && strictlyLater)

/-- Sufficient local test: fixing strictlyLater = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem laterModifies_blocked (contrary : Bool) (sameSpecificity : Bool) :
    laterModifies contrary sameSpecificity false = false := by
  cases contrary <;> cases sameSpecificity <;> decide

end CanonLaw.BookI.Canon53
