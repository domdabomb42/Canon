import Std

namespace CanonLaw.BookVII.Canon1622

/- Canon 1622: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 2: remediable nullity ground. -/
def missingReasonsRemediableNullity (sentenceLacksDecisionReasons : Bool) : Bool :=
  sentenceLacksDecisionReasons

/-- maini1: Remediable ground, distinct from absolute incompetence. -/
def illegitimateJudgeNumberNullity (illegitimateNumberContrary1425 : Bool) : Bool :=
  illegitimateNumberContrary1425

/-- maini3: Remediable ground. -/
def missingSignatureNullity (requiredSignaturesAbsent : Bool) : Bool :=
  requiredSignaturesAbsent

/-- maini4: Remediable ground. -/
def missingDatePlaceNullity (requiredDateOrPlaceMissing : Bool) : Bool :=
  requiredDateOrPlaceMissing

/-- maini5: Remediable ground. -/
def unsanatedActNullity (basedOnNullAct : Bool) (notSanated1619 : Bool) : Bool :=
  (basedOnNullAct && notSanated1619)

/-- Sufficient local test: fixing notSanated1619 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unsanatedActNullity_blocked (basedOnNullAct : Bool) :
    unsanatedActNullity basedOnNullAct false = false := by
  cases basedOnNullAct <;> decide

/-- maini6: Remediable ground. -/
def legitimateAbsenceNullity (sentenceAgainstLegitimatelyAbsent1593p2 : Bool) : Bool :=
  sentenceAgainstLegitimatelyAbsent1593p2

end CanonLaw.BookVII.Canon1622
