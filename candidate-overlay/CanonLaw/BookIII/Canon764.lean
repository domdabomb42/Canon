import Std

namespace CanonLaw.BookIII.Canon764

/- Canon 764: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Subject to c.765. -/
def ordinaryPreachingGate (priestOrDeacon : Bool) (rectorAtLeastPresumedConsent : Bool) (ordinaryRestrictedOrRemoved : Bool) (particularLawRequiresExpress : Bool) (expressPermission : Bool) : Bool :=
  (priestOrDeacon && rectorAtLeastPresumedConsent && (!ordinaryRestrictedOrRemoved) && ((!particularLawRequiresExpress) || expressPermission))

/-- Sufficient local test: fixing ordinaryRestrictedOrRemoved = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryPreachingGate_blocked (priestOrDeacon : Bool) (rectorAtLeastPresumedConsent : Bool) (particularLawRequiresExpress : Bool) (expressPermission : Bool) :
    ordinaryPreachingGate priestOrDeacon rectorAtLeastPresumedConsent true particularLawRequiresExpress expressPermission = false := by
  cases priestOrDeacon <;> cases rectorAtLeastPresumedConsent <;> cases particularLawRequiresExpress <;> cases expressPermission <;> decide

end CanonLaw.BookIII.Canon764
