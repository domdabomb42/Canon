import Std

namespace CanonLaw.BookIV.Canon1097

/- Canon 1097: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: error about identity renders invalid. -/
def personErrorInvalidity (errorAboutPerson : Bool) : Bool :=
  errorAboutPerson

/-- §2: narrowly named quality-error ground; whether sufficient in disputed cases requires juridical adjudication. -/
def qualityErrorInvalidityGate (errorAboutQuality : Bool) (directlyIntended : Bool) (principallyIntended : Bool) : Bool :=
  (errorAboutQuality && directlyIntended && principallyIntended)

/-- Sufficient local test: fixing principallyIntended = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem qualityErrorInvalidityGate_blocked (errorAboutQuality : Bool) (directlyIntended : Bool) :
    qualityErrorInvalidityGate errorAboutQuality directlyIntended false = false := by
  cases errorAboutQuality <;> cases directlyIntended <;> decide

/-- §2: no invalidity from this ground alone. -/
def mereQualityErrorNoInvalidityGround (errorAboutQuality : Bool) (directlyIntended : Bool) (principallyIntended : Bool) : Bool :=
  (errorAboutQuality && (!(directlyIntended && principallyIntended)))

/-- Sufficient local test: fixing errorAboutQuality = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mereQualityErrorNoInvalidityGround_blocked (directlyIntended : Bool) (principallyIntended : Bool) :
    mereQualityErrorNoInvalidityGround false directlyIntended principallyIntended = false := by
  cases directlyIntended <;> cases principallyIntended <;> decide

/-- Sufficient local test: fixing errorAboutQuality = true, principallyIntended = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mereQualityErrorNoInvalidityGround_sufficient (directlyIntended : Bool) :
    mereQualityErrorNoInvalidityGround true directlyIntended false = true := by
  cases directlyIntended <;> decide

end CanonLaw.BookIV.Canon1097
