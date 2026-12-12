import Std

namespace CanonLaw.BookII.Canon526

/- Canon 526: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: one pastor may serve several neighboring parishes. -/
def multipleParishPermission (neighboringParishes : Bool) (priestShortageOrOtherCircumstance : Bool) : Bool :=
  (neighboringParishes && priestShortageOrOtherCircumstance)

/-- Sufficient local test: fixing priestShortageOrOtherCircumstance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem multipleParishPermission_blocked (neighboringParishes : Bool) :
    multipleParishPermission neighboringParishes false = false := by
  cases neighboringParishes <;> decide

/-- §2: express revocation. -/
def contraryPrivilegeRevoked (privilege : Bool) (contraryToSinglePastorOrModerator : Bool) : Bool :=
  (privilege && contraryToSinglePastorOrModerator)

/-- Sufficient local test: fixing contraryToSinglePastorOrModerator = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contraryPrivilegeRevoked_blocked (privilege : Bool) :
    contraryPrivilegeRevoked privilege false = false := by
  cases privilege <;> decide

end CanonLaw.BookII.Canon526
