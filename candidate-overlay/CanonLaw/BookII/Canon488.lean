import Std

namespace CanonLaw.BookII.Canon488

/- Canon 488: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Ordinary archive temporary removal; not secret archive. -/
def archiveRemovalGate (briefRemoval : Bool) (bishopConsent : Bool) (moderatorConsent : Bool) (chancellorConsent : Bool) : Bool :=
  (briefRemoval && (bishopConsent || (moderatorConsent && chancellorConsent)))

/-- Sufficient local test: fixing briefRemoval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem archiveRemovalGate_blocked (bishopConsent : Bool) (moderatorConsent : Bool) (chancellorConsent : Bool) :
    archiveRemovalGate false bishopConsent moderatorConsent chancellorConsent = false := by
  cases bishopConsent <;> cases moderatorConsent <;> cases chancellorConsent <;> decide

/-- Sufficient local test: fixing briefRemoval = true, bishopConsent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem archiveRemovalGate_sufficient (moderatorConsent : Bool) (chancellorConsent : Bool) :
    archiveRemovalGate true true moderatorConsent chancellorConsent = true := by
  cases moderatorConsent <;> cases chancellorConsent <;> decide

end CanonLaw.BookII.Canon488
