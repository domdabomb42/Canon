import Std

namespace CanonLaw.BookIV.Canon996

/- Canon 996: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: capacity conditions; intention and performance required separately. -/
def recipientCapacityGate (baptized : Bool) (notExcommunicated : Bool) (stateGraceAtCompletion : Bool) : Bool :=
  (baptized && notExcommunicated && stateGraceAtCompletion)

/-- Sufficient local test: fixing stateGraceAtCompletion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem recipientCapacityGate_blocked (baptized : Bool) (notExcommunicated : Bool) :
    recipientCapacityGate baptized notExcommunicated false = false := by
  cases baptized <;> cases notExcommunicated <;> decide

/-- p2: Acquisition gate in addition to capacity under §1; other special laws under 997. -/
def indulgenceAcquisitionGate (capable : Bool) (generalIntention : Bool) (enjoinedWorks : Bool) (timely : Bool) (properManner : Bool) (tenorOfGrant : Bool) : Bool :=
  (capable && generalIntention && enjoinedWorks && timely && properManner && tenorOfGrant)

/-- Sufficient local test: fixing tenorOfGrant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem indulgenceAcquisitionGate_blocked (capable : Bool) (generalIntention : Bool) (enjoinedWorks : Bool) (timely : Bool) (properManner : Bool) :
    indulgenceAcquisitionGate capable generalIntention enjoinedWorks timely properManner false = false := by
  cases capable <;> cases generalIntention <;> cases enjoinedWorks <;> cases timely <;> cases properManner <;> decide

end CanonLaw.BookIV.Canon996
