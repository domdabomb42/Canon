import Std

namespace CanonLaw.BookIV.Canon861

/- Canon 861: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: anyone with requisite intention may baptize in necessity. -/
def necessityMinisterGate (necessity : Bool) (correctIntention : Bool) : Bool :=
  (necessity && correctIntention)

/-- Sufficient local test: fixing correctIntention = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem necessityMinisterGate_blocked (necessity : Bool) :
    necessityMinisterGate necessity false = false := by
  cases necessity <;> decide

/-- p1: Ordinary minister classification. -/
def ordinaryBaptismMinister (bishop : Bool) (priest : Bool) (deacon : Bool) : Bool :=
  (bishop || priest || deacon)

/-- Sufficient local test: fixing deacon = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryBaptismMinister_sufficient (bishop : Bool) (priest : Bool) :
    ordinaryBaptismMinister bishop priest true = true := by
  cases bishop <;> cases priest <;> decide

/-- Distinct substitute route outside necessity. -/
def designatedSubstituteBaptismPermission (ordinaryMinisterAbsentOrImpeded : Bool) (catechistOrOtherPerson : Bool) (designatedByOrdinary : Bool) : Bool :=
  (ordinaryMinisterAbsentOrImpeded && catechistOrOtherPerson && designatedByOrdinary)

/-- Sufficient local test: fixing designatedByOrdinary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem designatedSubstituteBaptismPermission_blocked (ordinaryMinisterAbsentOrImpeded : Bool) (catechistOrOtherPerson : Bool) :
    designatedSubstituteBaptismPermission ordinaryMinisterAbsentOrImpeded catechistOrOtherPerson false = false := by
  cases ordinaryMinisterAbsentOrImpeded <;> cases catechistOrOtherPerson <;> decide

/-- Ensure faithful are taught correct baptism. -/
def baptismMethodTeachingDuty (pastorOfSouls : Bool) : Bool :=
  pastorOfSouls

end CanonLaw.BookIV.Canon861
