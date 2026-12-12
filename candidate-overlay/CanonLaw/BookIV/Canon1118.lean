import Std

namespace CanonLaw.BookIV.Canon1118

/- Canon 1118: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: permission for alternative church. -/
def otherChurchLocationGate (marriageOfCatholicAndBaptized : Bool) (otherChurchOrOratory : Bool) (ordinaryOrPastorPermission : Bool) : Bool :=
  (marriageOfCatholicAndBaptized && otherChurchOrOratory && ordinaryOrPastorPermission)

/-- Sufficient local test: fixing ordinaryOrPastorPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherChurchLocationGate_blocked (marriageOfCatholicAndBaptized : Bool) (otherChurchOrOratory : Bool) :
    otherChurchLocationGate marriageOfCatholicAndBaptized otherChurchOrOratory false = false := by
  cases marriageOfCatholicAndBaptized <;> cases otherChurchOrOratory <;> decide

/-- p2: Authority to permit other place. -/
def otherSuitableMarriagePlacePermission (localOrdinary : Bool) (suitablePlace : Bool) : Bool :=
  (localOrdinary && suitablePlace)

/-- Sufficient local test: fixing suitablePlace = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherSuitableMarriagePlacePermission_blocked (localOrdinary : Bool) :
    otherSuitableMarriagePlacePermission localOrdinary false = false := by
  cases localOrdinary <;> decide

/-- p3: Place rule, not dispensation from disparity. -/
def unbaptizedPartyMarriagePlace (catholicAndUnbaptized : Bool) (church : Bool) (suitableOtherPlace : Bool) : Bool :=
  (catholicAndUnbaptized && (church || suitableOtherPlace))

/-- Sufficient local test: fixing catholicAndUnbaptized = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unbaptizedPartyMarriagePlace_blocked (church : Bool) (suitableOtherPlace : Bool) :
    unbaptizedPartyMarriagePlace false church suitableOtherPlace = false := by
  cases church <;> cases suitableOtherPlace <;> decide

/-- Sufficient local test: fixing catholicAndUnbaptized = true, suitableOtherPlace = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unbaptizedPartyMarriagePlace_sufficient (church : Bool) :
    unbaptizedPartyMarriagePlace true church true = true := by
  cases church <;> decide

/-- Includes two Catholics; ordinary place and alternative. -/
def parishMarriageVenuePrescription (catholicAndBaptizedParties : Bool) (parishChurch : Bool) (otherChurchOrOratory : Bool) (ordinaryOrPastorPermission : Bool) : Bool :=
  (catholicAndBaptizedParties && (parishChurch || (otherChurchOrOratory && ordinaryOrPastorPermission)))

/-- Sufficient local test: fixing catholicAndBaptizedParties = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parishMarriageVenuePrescription_blocked (parishChurch : Bool) (otherChurchOrOratory : Bool) (ordinaryOrPastorPermission : Bool) :
    parishMarriageVenuePrescription false parishChurch otherChurchOrOratory ordinaryOrPastorPermission = false := by
  cases parishChurch <;> cases otherChurchOrOratory <;> cases ordinaryOrPastorPermission <;> decide

/-- Sufficient local test: fixing catholicAndBaptizedParties = true, parishChurch = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parishMarriageVenuePrescription_sufficient (otherChurchOrOratory : Bool) (ordinaryOrPastorPermission : Bool) :
    parishMarriageVenuePrescription true true otherChurchOrOratory ordinaryOrPastorPermission = true := by
  cases otherChurchOrOratory <;> cases ordinaryOrPastorPermission <;> decide

end CanonLaw.BookIV.Canon1118
