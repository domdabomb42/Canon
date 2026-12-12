import Std

namespace CanonLaw.BookIV.Canon1177

/- Canon 1177: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: alternate funeral church. -/
def otherFuneralChurchGate (chosenOtherChurch : Bool) (rectorConsent : Bool) (properPastorNotified : Bool) : Bool :=
  (chosenOtherChurch && rectorConsent && properPastorNotified)

/-- Sufficient local test: fixing properPastorNotified = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherFuneralChurchGate_blocked (chosenOtherChurch : Bool) (rectorConsent : Bool) :
    otherFuneralChurchGate chosenOtherChurch rectorConsent false = false := by
  cases chosenOtherChurch <;> cases rectorConsent <;> decide

/-- p1: Ordinary parish church route. -/
def properParishFuneralDefault (deceasedFaithful : Bool) (legitimateAlternative : Bool) : Bool :=
  (deceasedFaithful && (!legitimateAlternative))

/-- Sufficient local test: fixing legitimateAlternative = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem properParishFuneralDefault_blocked (deceasedFaithful : Bool) :
    properParishFuneralDefault deceasedFaithful true = false := by
  cases deceasedFaithful <;> decide

/-- p3: Fallback parish of death. -/
def deathParishFuneralDefault (deathOutsideOwnParish : Bool) (bodyNotTransferred : Bool) (otherChurchNotChosen : Bool) (particularLawOther : Bool) : Bool :=
  (deathOutsideOwnParish && bodyNotTransferred && otherChurchNotChosen && (!particularLawOther))

/-- Sufficient local test: fixing particularLawOther = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deathParishFuneralDefault_blocked (deathOutsideOwnParish : Bool) (bodyNotTransferred : Bool) (otherChurchNotChosen : Bool) :
    deathParishFuneralDefault deathOutsideOwnParish bodyNotTransferred otherChurchNotChosen true = false := by
  cases deathOutsideOwnParish <;> cases bodyNotTransferred <;> cases otherChurchNotChosen <;> decide

end CanonLaw.BookIV.Canon1177
