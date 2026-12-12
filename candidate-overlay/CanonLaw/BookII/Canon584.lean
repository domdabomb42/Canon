import Std

namespace CanonLaw.BookII.Canon584

/- Canon 584: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Reserved suppression and goods decision. -/
def instituteSuppressionCompetence (apostolicSee : Bool) : Bool :=
  apostolicSee

/-- Separate exclusive authority over disposition of goods. -/
def suppressedInstituteGoodsDecisionReserved (apostolicSee : Bool) (instituteSuppressed : Bool) : Bool :=
  (apostolicSee && instituteSuppressed)

/-- Sufficient local test: fixing instituteSuppressed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem suppressedInstituteGoodsDecisionReserved_blocked (apostolicSee : Bool) :
    suppressedInstituteGoodsDecisionReserved apostolicSee false = false := by
  cases apostolicSee <;> decide

end CanonLaw.BookII.Canon584
