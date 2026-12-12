import Std

namespace CanonLaw.BookIV.Canon1083

/- Canon 1083: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: universal age barrier before any lawful dispensation; not liceity or sufficient validity. -/
def ordinaryAgeValidityGate (maleYears : Nat) (femaleYears : Nat) : Bool :=
  ((decide (maleYears ≥ 16)) && (decide (femaleYears ≥ 14)))

/-- p2: Higher age governs liceity, not universal age validity. -/
def conferenceHigherMarriageAgeCompetence (conference : Bool) (higherAgeForLiceity : Bool) : Bool :=
  (conference && higherAgeForLiceity)

/-- Sufficient local test: fixing higherAgeForLiceity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conferenceHigherMarriageAgeCompetence_blocked (conference : Bool) :
    conferenceHigherMarriageAgeCompetence conference false = false := by
  cases conference <;> decide

end CanonLaw.BookIV.Canon1083
