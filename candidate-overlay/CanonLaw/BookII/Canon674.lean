import Std

namespace CanonLaw.BookII.Canon674

/- Canon 674: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Need alone does not remove restriction. -/
def pastoralSummonsProhibited (entirelyContemplativeInstitute : Bool) (memberCalledForPastoralMinistry : Bool) : Bool :=
  (entirelyContemplativeInstitute && memberCalledForPastoralMinistry)

/-- Sufficient local test: fixing memberCalledForPastoralMinistry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastoralSummonsProhibited_blocked (entirelyContemplativeInstitute : Bool) :
    pastoralSummonsProhibited entirelyContemplativeInstitute false = false := by
  cases entirelyContemplativeInstitute <;> decide

end CanonLaw.BookII.Canon674
