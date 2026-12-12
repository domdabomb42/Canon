import Std

namespace CanonLaw.BookVII.Canon1738

/- Canon 1738: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Mandatory appointment on specified conditions. -/
def exOfficioRepresentationDuty (noRepresentative : Bool) (superiorDeemsNecessary : Bool) : Bool :=
  (noRepresentative && superiorDeemsNecessary)

/-- Sufficient local test: fixing superiorDeemsNecessary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exOfficioRepresentationDuty_blocked (noRepresentative : Bool) :
    exOfficioRepresentationDuty noRepresentative false = false := by
  cases noRepresentative <;> decide

/-- Right to representative; avoid useless delay. -/
def recourseCounselRight (personMakingRecourse : Bool) : Bool :=
  personMakingRecourse

/-- Ex officio appointment under conditions. -/
def appointedCounselDuty (personMakingRecourse : Bool) (lacksRepresentative : Bool) (superiorDeemsNecessary : Bool) : Bool :=
  (personMakingRecourse && lacksRepresentative && superiorDeemsNecessary)

/-- Sufficient local test: fixing superiorDeemsNecessary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem appointedCounselDuty_blocked (personMakingRecourse : Bool) (lacksRepresentative : Bool) :
    appointedCounselDuty personMakingRecourse lacksRepresentative false = false := by
  cases personMakingRecourse <;> cases lacksRepresentative <;> decide

/-- Superior can order personal presence for questioning; no necessity condition stated in c.1738. -/
def personalAppearancePower (competentSuperior : Bool) (personMakingRecourse : Bool) : Bool :=
  (competentSuperior && personMakingRecourse)

/-- Sufficient local test: fixing personMakingRecourse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem personalAppearancePower_blocked (competentSuperior : Bool) :
    personalAppearancePower competentSuperior false = false := by
  cases competentSuperior <;> decide

end CanonLaw.BookVII.Canon1738
