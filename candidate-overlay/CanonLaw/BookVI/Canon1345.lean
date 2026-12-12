import Std

namespace CanonLaw.BookVI.Canon1345

/- Canon 1345: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Possible abstention, no automatic entitlement. -/
def alternativeReformGate (specifiedMitigatingCondition : Bool) (reformBetterOtherwise : Bool) (justiceScandalCanBeAddressedOtherwise : Bool) : Bool :=
  (specifiedMitigatingCondition && reformBetterOtherwise && justiceScandalCanBeAddressedOtherwise)

/-- Sufficient local test: fixing justiceScandalCanBeAddressedOtherwise = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem alternativeReformGate_blocked (specifiedMitigatingCondition : Bool) (reformBetterOtherwise : Bool) :
    alternativeReformGate specifiedMitigatingCondition reformBetterOtherwise false = false := by
  cases specifiedMitigatingCondition <;> cases reformBetterOtherwise <;> decide

/-- Mandatory punishment where other means cannot restore justice and repair scandal; liability separate. -/
def punishmentNecessaryDespiteAlternative (specifiedMitigatingCondition : Bool) (justiceScandalCannotOtherwiseBeRestored : Bool) : Bool :=
  (specifiedMitigatingCondition && justiceScandalCannotOtherwiseBeRestored)

/-- Sufficient local test: fixing justiceScandalCannotOtherwiseBeRestored = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem punishmentNecessaryDespiteAlternative_blocked (specifiedMitigatingCondition : Bool) :
    punishmentNecessaryDespiteAlternative specifiedMitigatingCondition false = false := by
  cases specifiedMitigatingCondition <;> decide

end CanonLaw.BookVI.Canon1345
