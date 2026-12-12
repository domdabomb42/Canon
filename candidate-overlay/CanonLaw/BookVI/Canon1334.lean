import Std

namespace CanonLaw.BookVI.Canon1334

/- Canon 1334: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: full §1 scope only by law, not precept. -/
def unlimitedAutomaticSuspensionGate (establishedByLaw : Bool) (automaticSuspension : Bool) (noAdditionalLimitation : Bool) : Bool :=
  (establishedByLaw && automaticSuspension && noAdditionalLimitation)

/-- Sufficient local test: fixing noAdditionalLimitation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unlimitedAutomaticSuspensionGate_blocked (establishedByLaw : Bool) (automaticSuspension : Bool) :
    unlimitedAutomaticSuspensionGate establishedByLaw automaticSuspension false = false := by
  cases establishedByLaw <;> cases automaticSuspension <;> decide

/-- Limits determined by legal instrument or decision. -/
def definedSuspensionScope (scopeDefinedByLawPreceptJudgmentDecree : Bool) (within1333Limits : Bool) : Bool :=
  (scopeDefinedByLawPreceptJudgmentDecree && within1333Limits)

/-- Sufficient local test: fixing within1333Limits = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem definedSuspensionScope_blocked (scopeDefinedByLawPreceptJudgmentDecree : Bool) :
    definedSuspensionScope scopeDefinedByLawPreceptJudgmentDecree false = false := by
  cases scopeDefinedByLawPreceptJudgmentDecree <;> decide

end CanonLaw.BookVI.Canon1334
