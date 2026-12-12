import Std

namespace CanonLaw.BookIV.Canon1101

/- Canon 1101: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: positive act excluding marriage/essential features. -/
def simulationInvalidity (positiveWillExclusion : Bool) (marriageOrEssentialElementOrProperty : Bool) : Bool :=
  (positiveWillExclusion && marriageOrEssentialElementOrProperty)

/-- Sufficient local test: fixing marriageOrEssentialElementOrProperty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem simulationInvalidity_blocked (positiveWillExclusion : Bool) :
    simulationInvalidity positiveWillExclusion false = false := by
  cases positiveWillExclusion <;> decide

/-- §1: rebuttable presumption distinct from actual consent. -/
def consentConformityPresumption (wordsOrSignsUsed : Bool) (contraryEstablished : Bool) : Bool :=
  (wordsOrSignsUsed && (!contraryEstablished))

/-- Sufficient local test: fixing contraryEstablished = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consentConformityPresumption_blocked (wordsOrSignsUsed : Bool) :
    consentConformityPresumption wordsOrSignsUsed true = false := by
  cases wordsOrSignsUsed <;> decide

end CanonLaw.BookIV.Canon1101
