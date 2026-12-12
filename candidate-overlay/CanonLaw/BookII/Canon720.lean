import Std

namespace CanonLaw.BookII.Canon720

/- Canon 720: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Admission by moderators with council; type of vote supplied separately. -/
def admissionCompetence (majorModerator : Bool) (councilInvolved : Bool) (constitutionNormsObserved : Bool) : Bool :=
  (majorModerator && councilInvolved && constitutionNormsObserved)

/-- Sufficient local test: fixing constitutionNormsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem admissionCompetence_blocked (majorModerator : Bool) (councilInvolved : Bool) :
    admissionCompetence majorModerator councilInvolved false = false := by
  cases majorModerator <;> cases councilInvolved <;> decide

end CanonLaw.BookII.Canon720
