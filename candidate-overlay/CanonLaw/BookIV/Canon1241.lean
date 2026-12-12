import Std

namespace CanonLaw.BookIV.Canon1241

/- Canon 1241: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: may have own cemetery. -/
def cemeteryEntitlement (parish : Bool) (religiousInstitute : Bool) : Bool :=
  (parish || religiousInstitute)

/-- Sufficient local test: fixing religiousInstitute = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cemeteryEntitlement_sufficient (parish : Bool) :
    cemeteryEntitlement parish true = true := by
  cases parish <;> decide

/-- p2: Special cemetery or tomb route. -/
def otherEntityCemeteryPermission (otherJuridicPersonOrFamily : Bool) (ordinaryJudgment : Bool) : Bool :=
  (otherJuridicPersonOrFamily && ordinaryJudgment)

/-- Sufficient local test: fixing ordinaryJudgment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherEntityCemeteryPermission_blocked (otherJuridicPersonOrFamily : Bool) :
    otherEntityCemeteryPermission otherJuridicPersonOrFamily false = false := by
  cases otherJuridicPersonOrFamily <;> decide

end CanonLaw.BookIV.Canon1241
