import Std

namespace CanonLaw.BookI.Canon91

/- Canon 91: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Power may be exercised outside territory; subjects absent allowed; traveler exception. -/
def exercisePermitted (hasPower : Bool) (subject : Bool) (travelerPresent : Bool) (expressContrary : Bool) (isSelf : Bool) : Bool :=
  (hasPower && (subject || isSelf || (travelerPresent && (!expressContrary))))

/-- Sufficient local test: fixing hasPower = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exercisePermitted_blocked (subject : Bool) (travelerPresent : Bool) (expressContrary : Bool) (isSelf : Bool) :
    exercisePermitted false subject travelerPresent expressContrary isSelf = false := by
  cases subject <;> cases travelerPresent <;> cases expressContrary <;> cases isSelf <;> decide

/-- Sufficient local test: fixing hasPower = true, isSelf = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exercisePermitted_sufficient (subject : Bool) (travelerPresent : Bool) (expressContrary : Bool) :
    exercisePermitted true subject travelerPresent expressContrary true = true := by
  cases subject <;> cases travelerPresent <;> cases expressContrary <;> decide

/-- Power can be exercised in own case; substantive scope and cause still apply. -/
def selfDispensationRoute (hasPower : Bool) (selfCase : Bool) : Bool :=
  (hasPower && selfCase)

/-- Sufficient local test: fixing selfCase = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem selfDispensationRoute_blocked (hasPower : Bool) :
    selfDispensationRoute hasPower false = false := by
  cases hasPower <;> decide

end CanonLaw.BookI.Canon91
