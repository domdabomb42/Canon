import Std

namespace CanonLaw.BookIV.Canon1047

/- Canon 1047: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: competence for nonreserved impediments. -/
def ordinaryDispensationGate (ordinary : Bool) (notReservedToHolySee : Bool) : Bool :=
  (ordinary && notReservedToHolySee)

/-- Sufficient local test: fixing notReservedToHolySee = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryDispensationGate_blocked (ordinary : Bool) :
    ordinaryDispensationGate ordinary false = false := by
  cases ordinary <;> decide

/-- p2i1: Reservation for receiving orders. -/
def publicDelictOrdersDispensationReserved (receiveOrders : Bool) (publicDelict1041n2or3 : Bool) : Bool :=
  (receiveOrders && publicDelict1041n2or3)

/-- Sufficient local test: fixing publicDelict1041n2or3 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicDelictOrdersDispensationReserved_blocked (receiveOrders : Bool) :
    publicDelictOrdersDispensationReserved receiveOrders false = false := by
  cases receiveOrders <;> decide

/-- p2i2: Reservation irrespective of publicity. -/
def homicideAbortionOrdersDispensationReserved (receiveOrders : Bool) (delict1041n4 : Bool) : Bool :=
  (receiveOrders && delict1041n4)

/-- Sufficient local test: fixing delict1041n4 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem homicideAbortionOrdersDispensationReserved_blocked (receiveOrders : Bool) :
    homicideAbortionOrdersDispensationReserved receiveOrders false = false := by
  cases receiveOrders <;> decide

/-- p2i3: Reservation of ordinary marriage impediment to orders. -/
def marriedManOrdersDispensationReserved (receiveOrders : Bool) (impediment1042n1 : Bool) : Bool :=
  (receiveOrders && impediment1042n1)

/-- Sufficient local test: fixing impediment1042n1 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriedManOrdersDispensationReserved_blocked (receiveOrders : Bool) :
    marriedManOrdersDispensationReserved receiveOrders false = false := by
  cases receiveOrders <;> decide

/-- p3: Distinct reservation for exercise of orders. -/
def exerciseOrdersDispensationReserved (exerciseOrder : Bool) (publicDelict1041n3 : Bool) (delict1041n4 : Bool) : Bool :=
  (exerciseOrder && (publicDelict1041n3 || delict1041n4))

/-- Sufficient local test: fixing exerciseOrder = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exerciseOrdersDispensationReserved_blocked (publicDelict1041n3 : Bool) (delict1041n4 : Bool) :
    exerciseOrdersDispensationReserved false publicDelict1041n3 delict1041n4 = false := by
  cases publicDelict1041n3 <;> cases delict1041n4 <;> decide

/-- Sufficient local test: fixing exerciseOrder = true, delict1041n4 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exerciseOrdersDispensationReserved_sufficient (publicDelict1041n3 : Bool) :
    exerciseOrdersDispensationReserved true publicDelict1041n3 true = true := by
  cases publicDelict1041n3 <;> decide

/-- p1: All such dispensations reserved. -/
def judicialForumDispensationReserved (irregularity : Bool) (factBroughtToJudicialForum : Bool) : Bool :=
  (irregularity && factBroughtToJudicialForum)

/-- Sufficient local test: fixing factBroughtToJudicialForum = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judicialForumDispensationReserved_blocked (irregularity : Bool) :
    judicialForumDispensationReserved irregularity false = false := by
  cases irregularity <;> decide

end CanonLaw.BookIV.Canon1047
