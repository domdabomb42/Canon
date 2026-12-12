import Std

namespace CanonLaw.BookIV.Canon1194

/- Canon 1194: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1191-1204_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Enumerated cessation grounds. -/
def vowCessation (timeElapsed : Bool) (substantialMatterChange : Bool) (conditionAbsent : Bool) (purposeAbsent : Bool) (dispensed : Bool) (commuted : Bool) : Bool :=
  (timeElapsed || substantialMatterChange || conditionAbsent || purposeAbsent || dispensed || commuted)

/-- Sufficient local test: fixing commuted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vowCessation_sufficient (timeElapsed : Bool) (substantialMatterChange : Bool) (conditionAbsent : Bool) (purposeAbsent : Bool) (dispensed : Bool) :
    vowCessation timeElapsed substantialMatterChange conditionAbsent purposeAbsent dispensed true = true := by
  cases timeElapsed <;> cases substantialMatterChange <;> cases conditionAbsent <;> cases purposeAbsent <;> cases dispensed <;> decide

end CanonLaw.BookIV.Canon1194
