import Std

namespace CanonLaw.BookVII.Canon1471

/- Canon 1471: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Use sworn designated interpreter. -/
def interpreterDuty (languageUnknownToJudgeOrParties : Bool) : Bool :=
  languageUnknownToJudgeOrParties

/-- Record original statements and add translation. -/
def originalLanguageTranslationDuty (languageUnknown : Bool) : Bool :=
  languageUnknown

/-- Interpreter required unless judge chooses written answers. -/
def accessibilityInterpreterDuty (speechOrHearingImpediment : Bool) (judgePrefersWrittenAnswer : Bool) : Bool :=
  (speechOrHearingImpediment && (!judgePrefersWrittenAnswer))

/-- Sufficient local test: fixing judgePrefersWrittenAnswer = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem accessibilityInterpreterDuty_blocked (speechOrHearingImpediment : Bool) :
    accessibilityInterpreterDuty speechOrHearingImpediment true = false := by
  cases speechOrHearingImpediment <;> decide

end CanonLaw.BookVII.Canon1471
