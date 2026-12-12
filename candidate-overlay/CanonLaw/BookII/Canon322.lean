import Std

namespace CanonLaw.BookII.Canon322

/- Canon 322: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Local gates for acquiring personality without changing private nature. -/
def personalityAcquisitionGate (privateAssociation : Bool) (formalCompetentDecree : Bool) (approvedStatutes : Bool) : Bool :=
  (privateAssociation && formalCompetentDecree && approvedStatutes)

/-- Sufficient local test: fixing approvedStatutes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem personalityAcquisitionGate_blocked (privateAssociation : Bool) (formalCompetentDecree : Bool) :
    personalityAcquisitionGate privateAssociation formalCompetentDecree false = false := by
  cases privateAssociation <;> cases formalCompetentDecree <;> decide

/-- [p2] Statutory approval leaves private character unchanged. -/
def approvalDoesNotPublicize (privateAssociation : Bool) (statutesApproved : Bool) : Bool :=
  (privateAssociation && statutesApproved)

/-- Sufficient local test: fixing statutesApproved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem approvalDoesNotPublicize_blocked (privateAssociation : Bool) :
    approvalDoesNotPublicize privateAssociation false = false := by
  cases privateAssociation <;> decide

end CanonLaw.BookII.Canon322
