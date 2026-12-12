import Std

namespace CanonLaw.BookIII.Canon785

/- Canon 785: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann781-792_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: formation route, school preferred. -/
def catechistFormationRoute (catechist : Bool) (schoolAvailable : Bool) (missionaryDirection : Bool) : Bool :=
  (catechist && (schoolAvailable || missionaryDirection))

/-- Sufficient local test: fixing catechist = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catechistFormationRoute_blocked (schoolAvailable : Bool) (missionaryDirection : Bool) :
    catechistFormationRoute false schoolAvailable missionaryDirection = false := by
  cases schoolAvailable <;> cases missionaryDirection <;> decide

/-- Sufficient local test: fixing catechist = true, missionaryDirection = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catechistFormationRoute_sufficient (schoolAvailable : Bool) :
    catechistFormationRoute true schoolAvailable true = true := by
  cases schoolAvailable <;> decide

/-- [p1] Catechists assist with teaching, liturgical exercises and charity. -/
def missionCatechistQualification (layFaithful : Bool) (dulyInstructed : Bool) (exemplaryChristianLife : Bool) (underMissionary : Bool) : Bool :=
  (layFaithful && dulyInstructed && exemplaryChristianLife && underMissionary)

/-- Sufficient local test: fixing underMissionary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionCatechistQualification_blocked (layFaithful : Bool) (dulyInstructed : Bool) (exemplaryChristianLife : Bool) :
    missionCatechistQualification layFaithful dulyInstructed exemplaryChristianLife false = false := by
  cases layFaithful <;> cases dulyInstructed <;> cases exemplaryChristianLife <;> decide

/-- [p2] Missionary direction is fallback when designated schools unavailable. -/
def missionaryDirectedFallback (catechist : Bool) (noSchool : Bool) (missionaryDirection : Bool) : Bool :=
  (catechist && noSchool && missionaryDirection)

/-- Sufficient local test: fixing missionaryDirection = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionaryDirectedFallback_blocked (catechist : Bool) (noSchool : Bool) :
    missionaryDirectedFallback catechist noSchool false = false := by
  cases catechist <;> cases noSchool <;> decide

end CanonLaw.BookIII.Canon785
