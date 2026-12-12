import Std

namespace CanonLaw.BookII.Canon314

/- Canon 314: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Competent erecting authority approval required for statutes and revisions. -/
def statutesApprovalDuty (publicAssociation : Bool) (initialOrRevisedStatutes : Bool) : Bool :=
  (publicAssociation && initialOrRevisedStatutes)

/-- Sufficient local test: fixing initialOrRevisedStatutes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem statutesApprovalDuty_blocked (publicAssociation : Bool) :
    statutesApprovalDuty publicAssociation false = false := by
  cases publicAssociation <;> decide

end CanonLaw.BookII.Canon314
