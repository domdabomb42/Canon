import Std

namespace CanonLaw.BookII.Canon214

/- Canon 214: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Right to a form of spiritual life consonant with doctrine. -/
def spiritualLifeRightGate (faithful : Bool) (consistentWithDoctrine : Bool) : Bool :=
  (faithful && consistentWithDoctrine)

/-- Sufficient local test: fixing consistentWithDoctrine = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem spiritualLifeRightGate_blocked (faithful : Bool) :
    spiritualLifeRightGate faithful false = false := by
  cases faithful <;> decide

/-- Right to worship in approved own rite, distinct from spiritual life. -/
def ownRiteWorshipRight (faithful : Bool) (ownRite : Bool) (legitimateApproval : Bool) (accordingToRite : Bool) : Bool :=
  (faithful && ownRite && legitimateApproval && accordingToRite)

/-- Sufficient local test: fixing accordingToRite = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ownRiteWorshipRight_blocked (faithful : Bool) (ownRite : Bool) (legitimateApproval : Bool) :
    ownRiteWorshipRight faithful ownRite legitimateApproval false = false := by
  cases faithful <;> cases ownRite <;> cases legitimateApproval <;> decide

end CanonLaw.BookII.Canon214
