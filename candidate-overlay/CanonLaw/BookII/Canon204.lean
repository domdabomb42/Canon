import Std

namespace CanonLaw.BookII.Canon204

/- Canon 204: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann204-207_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: baptismal incorporation classification; theological content not reduced to boolean. -/
def faithfulClassification (baptized : Bool) : Bool :=
  baptized

/-- §1: baptismal mission participation according to personal condition; specific acts not specified. -/
def missionParticipationDuty (baptized : Bool) (ownConditionRelevant : Bool) : Bool :=
  (baptized && ownConditionRelevant)

/-- Sufficient local test: fixing ownConditionRelevant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionParticipationDuty_blocked (baptized : Bool) :
    missionParticipationDuty baptized false = false := by
  cases baptized <;> decide

/-- [p2] Two linked components of visible governance of the Catholic Church; not a test of ecclesial identity. -/
def visibleGovernanceDescription (popeGovernance : Bool) (bishopsInCommunion : Bool) : Bool :=
  (popeGovernance && bishopsInCommunion)

/-- Sufficient local test: fixing bishopsInCommunion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem visibleGovernanceDescription_blocked (popeGovernance : Bool) :
    visibleGovernanceDescription popeGovernance false = false := by
  cases popeGovernance <;> decide

end CanonLaw.BookII.Canon204
