import Std

namespace CanonLaw.BookIII.Canon748

/- Canon 748: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann747-755_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: religious coercion prohibited. -/
def coercionForbidden (coercesCatholicFaith : Bool) (againstConscience : Bool) : Bool :=
  (coercesCatholicFaith && againstConscience)

/-- Sufficient local test: fixing againstConscience = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem coercionForbidden_blocked (coercesCatholicFaith : Bool) :
    coercionForbidden coercesCatholicFaith false = false := by
  cases coercesCatholicFaith <;> decide

/-- §1: universal obligation not restricted to baptized persons. -/
def truthSeekingDuty (person : Bool) (matterConcerningGodAndChurch : Bool) : Bool :=
  (person && matterConcerningGodAndChurch)

/-- Sufficient local test: fixing matterConcerningGodAndChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem truthSeekingDuty_blocked (person : Bool) :
    truthSeekingDuty person false = false := by
  cases person <;> decide

/-- §1: distinct obligation and right regarding known truth. -/
def knownTruthAcceptanceRightDuty (person : Bool) (truthKnown : Bool) (matterConcerningGodAndChurch : Bool) : Bool :=
  (person && truthKnown && matterConcerningGodAndChurch)

/-- Sufficient local test: fixing matterConcerningGodAndChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem knownTruthAcceptanceRightDuty_blocked (person : Bool) (truthKnown : Bool) :
    knownTruthAcceptanceRightDuty person truthKnown false = false := by
  cases person <;> cases truthKnown <;> decide

end CanonLaw.BookIII.Canon748
