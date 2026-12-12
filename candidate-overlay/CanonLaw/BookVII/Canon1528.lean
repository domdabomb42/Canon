import Std

namespace CanonLaw.BookVII.Canon1528

/- Canon 1528: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Alternative designated hearing or legitimate declaration. -/
def alternativeTestimonyGate (partyOrWitnessRefusesAppearance : Bool) : Bool :=
  partyOrWitnessRefusesAppearance

/-- Different authorized declaration routes. -/
def alternativeTestimonyModeGate (refusesAppearance : Bool) (judgeDesignatedLayperson : Bool) (publicNotary : Bool) (otherLegitimateMode : Bool) : Bool :=
  (refusesAppearance && (judgeDesignatedLayperson || publicNotary || otherLegitimateMode))

/-- Sufficient local test: fixing refusesAppearance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem alternativeTestimonyModeGate_blocked (judgeDesignatedLayperson : Bool) (publicNotary : Bool) (otherLegitimateMode : Bool) :
    alternativeTestimonyModeGate false judgeDesignatedLayperson publicNotary otherLegitimateMode = false := by
  cases judgeDesignatedLayperson <;> cases publicNotary <;> cases otherLegitimateMode <;> decide

/-- Sufficient local test: fixing refusesAppearance = true, otherLegitimateMode = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem alternativeTestimonyModeGate_sufficient (judgeDesignatedLayperson : Bool) (publicNotary : Bool) :
    alternativeTestimonyModeGate true judgeDesignatedLayperson publicNotary true = true := by
  cases judgeDesignatedLayperson <;> cases publicNotary <;> decide

end CanonLaw.BookVII.Canon1528
