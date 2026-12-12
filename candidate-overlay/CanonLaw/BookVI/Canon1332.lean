import Std

namespace CanonLaw.BookVI.Canon1332

/- Canon 1332: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: prohibition scope; not excommunication wholesale. -/
def interdictRestrictedActsGate (underInterdict : Bool) (actWithinInterdictScope : Bool) : Bool :=
  (underInterdict && actWithinInterdictScope)

/-- Sufficient local test: fixing actWithinInterdictScope = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interdictRestrictedActsGate_blocked (underInterdict : Bool) :
    interdictRestrictedActsGate underInterdict false = false := by
  cases underInterdict <;> decide

/-- Default scope only where no special scope specified. -/
def ordinaryInterdictLiturgicalBar (interdicted : Bool) (listed1331FirstFourActs : Bool) (narrowedByLawOrPrecept : Bool) : Bool :=
  (interdicted && listed1331FirstFourActs && (!narrowedByLawOrPrecept))

/-- Sufficient local test: fixing narrowedByLawOrPrecept = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryInterdictLiturgicalBar_blocked (interdicted : Bool) (listed1331FirstFourActs : Bool) :
    ordinaryInterdictLiturgicalBar interdicted listed1331FirstFourActs true = false := by
  cases interdicted <;> cases listed1331FirstFourActs <;> decide

/-- Specific law or precept can tailor interdict. -/
def specificInterdictRestriction (interdicted : Bool) (specificScopeEstablished : Bool) (actOrRightWithinSpecifiedScope : Bool) : Bool :=
  (interdicted && specificScopeEstablished && actOrRightWithinSpecifiedScope)

/-- Sufficient local test: fixing actOrRightWithinSpecifiedScope = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specificInterdictRestriction_blocked (interdicted : Bool) (specificScopeEstablished : Bool) :
    specificInterdictRestriction interdicted specificScopeEstablished false = false := by
  cases interdicted <;> cases specificScopeEstablished <;> decide

/-- Imports c.1331 §2 n.1 only. -/
def interdictLiturgicalRemovalDuty (interdictImposedOrDeclared : Bool) (prohibitedLiturgicalAction : Bool) (noGraveReasonOtherwise : Bool) : Bool :=
  (interdictImposedOrDeclared && prohibitedLiturgicalAction && noGraveReasonOtherwise)

/-- Sufficient local test: fixing noGraveReasonOtherwise = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interdictLiturgicalRemovalDuty_blocked (interdictImposedOrDeclared : Bool) (prohibitedLiturgicalAction : Bool) :
    interdictLiturgicalRemovalDuty interdictImposedOrDeclared prohibitedLiturgicalAction false = false := by
  cases interdictImposedOrDeclared <;> cases prohibitedLiturgicalAction <;> decide

end CanonLaw.BookVI.Canon1332
