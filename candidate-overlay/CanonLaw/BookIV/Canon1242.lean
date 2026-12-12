import Std

namespace CanonLaw.BookIV.Canon1242

/- Canon 1242: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Exception to church burial prohibition. -/
def churchBurialException (ownChurch : Bool) (pope : Bool) (cardinal : Bool) (diocesanBishopIncludingRetired : Bool) : Bool :=
  (ownChurch && (pope || cardinal || diocesanBishopIncludingRetired))

/-- Sufficient local test: fixing ownChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem churchBurialException_blocked (pope : Bool) (cardinal : Bool) (diocesanBishopIncludingRetired : Bool) :
    churchBurialException false pope cardinal diocesanBishopIncludingRetired = false := by
  cases pope <;> cases cardinal <;> cases diocesanBishopIncludingRetired <;> decide

/-- Sufficient local test: fixing ownChurch = true, diocesanBishopIncludingRetired = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem churchBurialException_sufficient (pope : Bool) (cardinal : Bool) :
    churchBurialException true pope cardinal true = true := by
  cases pope <;> cases cardinal <;> decide

end CanonLaw.BookIV.Canon1242
