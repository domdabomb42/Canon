import Std

namespace CanonLaw.BookIV.Canon1121

/- Canon 1121: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: pastor of place records promptly. -/
def marriageRegistrationDuty (marriageCelebrated : Bool) : Bool :=
  marriageCelebrated

/-- p2: Cleric if present or witnesses jointly with parties to notify. -/
def extraordinaryFormNoticeDuty (extraordinaryMarriage : Bool) : Bool :=
  extraordinaryMarriage

/-- p3: Record dispensation and celebration in curia and appropriate parish. -/
def dispensedFormRegistrationDuty (formDispensation : Bool) (marriageCelebrated : Bool) : Bool :=
  (formDispensation && marriageCelebrated)

/-- Sufficient local test: fixing marriageCelebrated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dispensedFormRegistrationDuty_blocked (formDispensation : Bool) :
    dispensedFormRegistrationDuty formDispensation false = false := by
  cases formDispensation <;> decide

/-- p3: Notify ordinary and pastor, including place and public form. -/
def catholicSpouseFormNoticeDuty (catholicSpouse : Bool) (formDispensation : Bool) (marriageCelebrated : Bool) : Bool :=
  (catholicSpouse && formDispensation && marriageCelebrated)

/-- Sufficient local test: fixing marriageCelebrated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicSpouseFormNoticeDuty_blocked (catholicSpouse : Bool) (formDispensation : Bool) :
    catholicSpouseFormNoticeDuty catholicSpouse formDispensation false = false := by
  cases catholicSpouse <;> cases formDispensation <;> decide

/-- Prompt registration regardless of pastor assistance; conference/bishop method. -/
def marriageEntryFieldGate (spouseNames : Bool) (assistantName : Bool) (witnessNames : Bool) (place : Bool) (date : Bool) (prescribedMethod : Bool) : Bool :=
  (spouseNames && assistantName && witnessNames && place && date && prescribedMethod)

/-- Sufficient local test: fixing prescribedMethod = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageEntryFieldGate_blocked (spouseNames : Bool) (assistantName : Bool) (witnessNames : Bool) (place : Bool) (date : Bool) :
    marriageEntryFieldGate spouseNames assistantName witnessNames place date false = false := by
  cases spouseNames <;> cases assistantName <;> cases witnessNames <;> cases place <;> cases date <;> decide

end CanonLaw.BookIV.Canon1121
