import Std

namespace CanonLaw.BookIV.Canon1003

/- Canon 1003: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: priest alone valid minister. -/
def ministerValidityGate (priest : Bool) : Bool :=
  priest

/-- p2: Other priest route. -/
def otherPriestAnointingLiceity (priest : Bool) (reasonableCause : Bool) (consentAtLeastPresumed : Bool) : Bool :=
  (priest && reasonableCause && consentAtLeastPresumed)

/-- Sufficient local test: fixing consentAtLeastPresumed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherPriestAnointingLiceity_blocked (priest : Bool) (reasonableCause : Bool) :
    otherPriestAnointingLiceity priest reasonableCause false = false := by
  cases priest <;> cases reasonableCause <;> decide

/-- p2: Pastoral right and duty. -/
def pastoralAnointingDutyRight (priest : Bool) (entrustedFaithful : Bool) : Bool :=
  (priest && entrustedFaithful)

/-- Sufficient local test: fixing entrustedFaithful = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastoralAnointingDutyRight_blocked (priest : Bool) :
    pastoralAnointingDutyRight priest false = false := by
  cases priest <;> decide

/-- p3: Permission to carry blessed oil for necessity. -/
def oilCarriagePermission (priest : Bool) : Bool :=
  priest

end CanonLaw.BookIV.Canon1003
