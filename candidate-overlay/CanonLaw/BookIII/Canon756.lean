import Std

namespace CanonLaw.BookIII.Canon756

/- Canon 756: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: principal local moderator. -/
def localWordModeration (bishop : Bool) (entrustedChurch : Bool) : Bool :=
  (bishop && entrustedChurch)

/-- Sufficient local test: fixing entrustedChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem localWordModeration_blocked (bishop : Bool) :
    localWordModeration bishop false = false := by
  cases bishop <;> decide

/-- [p1] Universal responsibility for proclamation. -/
def universalWordAuthority (pope : Bool) (collegeOfBishops : Bool) : Bool :=
  (pope || collegeOfBishops)

/-- Sufficient local test: fixing collegeOfBishops = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universalWordAuthority_sufficient (pope : Bool) :
    universalWordAuthority pope true = true := by
  cases pope <;> decide

end CanonLaw.BookIII.Canon756
