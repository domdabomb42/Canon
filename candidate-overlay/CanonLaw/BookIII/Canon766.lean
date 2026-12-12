import Std

namespace CanonLaw.BookIII.Canon766

/- Canon 766: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Separate from reserved homily. -/
def layPreachingGate (layPerson : Bool) (churchOrOratory : Bool) (necessityOrAdvantage : Bool) (conferenceNorms : Bool) (permission : Bool) (isHomily : Bool) : Bool :=
  (layPerson && churchOrOratory && necessityOrAdvantage && conferenceNorms && permission && (!isHomily))

/-- Sufficient local test: fixing isHomily = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layPreachingGate_blocked (layPerson : Bool) (churchOrOratory : Bool) (necessityOrAdvantage : Bool) (conferenceNorms : Bool) (permission : Bool) :
    layPreachingGate layPerson churchOrOratory necessityOrAdvantage conferenceNorms permission true = false := by
  cases layPerson <;> cases churchOrOratory <;> cases necessityOrAdvantage <;> cases conferenceNorms <;> cases permission <;> decide

end CanonLaw.BookIII.Canon766
