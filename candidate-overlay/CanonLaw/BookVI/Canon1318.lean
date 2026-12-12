import Std

namespace CanonLaw.BookVI.Canon1318

/- Canon 1318: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Restricted conditions for automatic penalty legislation, not mandate to legislate. -/
def automaticPenaltyLegislationGate (outstandingMaliciousOffence : Bool) (graveScandalOrIneffectiveImposedPenalty : Bool) : Bool :=
  (outstandingMaliciousOffence && graveScandalOrIneffectiveImposedPenalty)

/-- Sufficient local test: fixing graveScandalOrIneffectiveImposedPenalty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem automaticPenaltyLegislationGate_blocked (outstandingMaliciousOffence : Bool) :
    automaticPenaltyLegislationGate outstandingMaliciousOffence false = false := by
  cases outstandingMaliciousOffence <;> decide

/-- Necessary special gravity and moderation for establishing censure. -/
def censureLegislationRestriction (censure : Bool) (proposed : Bool) (offenceSpecialGravity : Bool) (greatestModeration : Bool) : Bool :=
  (censure && proposed && offenceSpecialGravity && greatestModeration)

/-- Sufficient local test: fixing greatestModeration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem censureLegislationRestriction_blocked (censure : Bool) (proposed : Bool) (offenceSpecialGravity : Bool) :
    censureLegislationRestriction censure proposed offenceSpecialGravity false = false := by
  cases censure <;> cases proposed <;> cases offenceSpecialGravity <;> decide

end CanonLaw.BookVI.Canon1318
