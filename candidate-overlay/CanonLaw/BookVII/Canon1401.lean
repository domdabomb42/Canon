import Std

namespace CanonLaw.BookVII.Canon1401

/- Canon 1401: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 1: Church exclusive adjudicative competence. -/
def exclusiveSpiritualForum (spiritualOrConnectedMatter : Bool) : Bool :=
  spiritualOrConnectedMatter

/-- n.2: adjudicative scope distinct from civil criminal law. -/
def exclusiveCulpabilityPenaltyForum (ecclesialLawViolationOrSin : Bool) (determinationOfCulpabilityOrEcclesialPenalty : Bool) : Bool :=
  (ecclesialLawViolationOrSin && determinationOfCulpabilityOrEcclesialPenalty)

/-- Sufficient local test: fixing determinationOfCulpabilityOrEcclesialPenalty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exclusiveCulpabilityPenaltyForum_blocked (ecclesialLawViolationOrSin : Bool) :
    exclusiveCulpabilityPenaltyForum ecclesialLawViolationOrSin false = false := by
  cases ecclesialLawViolationOrSin <;> decide

end CanonLaw.BookVII.Canon1401
