import Std

namespace CanonLaw.BookII.Canon731

/- Canon 731: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann731-746_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: distinctive features, not erection proof. -/
def apostolicSocietyCharacteristic (commonLife : Bool) (properApostolicPurpose : Bool) (noReligiousVows : Bool) : Bool :=
  (commonLife && properApostolicPurpose && noReligiousVows)

/-- Sufficient local test: fixing noReligiousVows = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem apostolicSocietyCharacteristic_blocked (commonLife : Bool) (properApostolicPurpose : Bool) :
    apostolicSocietyCharacteristic commonLife properApostolicPurpose false = false := by
  cases commonLife <;> cases properApostolicPurpose <;> decide

/-- [p2] Some societies assume counsels; not religious vows by definition. -/
def societyCounselsBondRoute (societyOfApostolicLife : Bool) (constitutionalCounselsBond : Bool) : Bool :=
  (societyOfApostolicLife && constitutionalCounselsBond)

/-- Sufficient local test: fixing constitutionalCounselsBond = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem societyCounselsBondRoute_blocked (societyOfApostolicLife : Bool) :
    societyCounselsBondRoute societyOfApostolicLife false = false := by
  cases societyOfApostolicLife <;> decide

end CanonLaw.BookII.Canon731
