import Std

namespace CanonLaw.BookVII.Canon1742

/- Canon 1742: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: explicit validity requirement for explanation; consultation and other duties distinct. -/
def resignationInvitationValidityGate (causeExplained : Bool) (reasonsExplained : Bool) : Bool :=
  (causeExplained && reasonsExplained)

/-- Sufficient local test: fixing reasonsExplained = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem resignationInvitationValidityGate_blocked (causeExplained : Bool) :
    resignationInvitationValidityGate causeExplained false = false := by
  cases causeExplained <;> decide

/-- §2: apply c.682 §2, not general procedural substitution by assumption. -/
def religiousPastorSpecialProcedure (pastor : Bool) (religiousInstituteOrSocietyMember : Bool) : Bool :=
  (pastor && religiousInstituteOrSocietyMember)

/-- Sufficient local test: fixing religiousInstituteOrSocietyMember = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousPastorSpecialProcedure_blocked (pastor : Bool) :
    religiousPastorSpecialProcedure pastor false = false := by
  cases pastor <;> decide

end CanonLaw.BookVII.Canon1742
