import Std

namespace CanonLaw.BookII.Canon281

/- Canon 281: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: remuneration appropriate to condition and needs; married deacon special provision in §3. -/
def remunerationRight (cleric : Bool) (dedicatedToEcclesialMinistry : Bool) : Bool :=
  (cleric && dedicatedToEcclesialMinistry)

/-- Sufficient local test: fixing dedicatedToEcclesialMinistry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem remunerationRight_blocked (cleric : Bool) :
    remunerationRight cleric false = false := by
  cases cleric <;> decide

/-- [p2] Social assistance distinct from remuneration. -/
def clericSocialSupportRight (cleric : Bool) (illnessIncapacityOrOldAge : Bool) : Bool :=
  (cleric && illnessIncapacityOrOldAge)

/-- Sufficient local test: fixing illnessIncapacityOrOldAge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericSocialSupportRight_blocked (cleric : Bool) :
    clericSocialSupportRight cleric false = false := by
  cases cleric <;> decide

/-- [p3] Special family support route; civil-profession income exception. -/
def marriedDeaconSupportRight (marriedDeacon : Bool) (fullTimeMinistry : Bool) (civilProfessionIncome : Bool) : Bool :=
  (marriedDeacon && fullTimeMinistry && (!civilProfessionIncome))

/-- Sufficient local test: fixing civilProfessionIncome = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriedDeaconSupportRight_blocked (marriedDeacon : Bool) (fullTimeMinistry : Bool) :
    marriedDeaconSupportRight marriedDeacon fullTimeMinistry true = false := by
  cases marriedDeacon <;> cases fullTimeMinistry <;> decide

/-- [p3] Support from income from current or former civil profession. -/
def civilIncomeFamilySupportDuty (marriedDeacon : Bool) (civilProfessionIncome : Bool) : Bool :=
  (marriedDeacon && civilProfessionIncome)

/-- Sufficient local test: fixing civilProfessionIncome = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilIncomeFamilySupportDuty_blocked (marriedDeacon : Bool) :
    civilIncomeFamilySupportDuty marriedDeacon false = false := by
  cases marriedDeacon <;> decide

end CanonLaw.BookII.Canon281
