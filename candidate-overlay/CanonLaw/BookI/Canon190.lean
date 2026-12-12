import Std

namespace CanonLaw.BookI.Canon190

/- Canon 190: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: competence for both offices. -/
def transferCompetence (canProvideOld : Bool) (canProvideNew : Bool) : Bool :=
  (canProvideOld && canProvideNew)

/-- Sufficient local test: fixing canProvideNew = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transferCompetence_blocked (canProvideOld : Bool) :
    transferCompetence canProvideOld false = false := by
  cases canProvideOld <;> decide

/-- §2: grave cause and prescribed procedure, right of objection preserved. -/
def unwillingTransferGate (unwilling : Bool) (graveCause : Bool) (procedureObserved : Bool) : Bool :=
  ((!unwilling) || (graveCause && procedureObserved))

/-- Sufficient local test: fixing unwilling = true, procedureObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unwillingTransferGate_blocked (graveCause : Bool) :
    unwillingTransferGate true graveCause false = false := by
  cases graveCause <;> decide

/-- Sufficient local test: fixing unwilling = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unwillingTransferGate_sufficient (graveCause : Bool) (procedureObserved : Bool) :
    unwillingTransferGate false graveCause procedureObserved = true := by
  cases graveCause <;> cases procedureObserved <;> decide

/-- §2: opportunity to propose contrary arguments preserved. -/
def objectionRight (unwillingTransfer : Bool) : Bool :=
  unwillingTransfer

/-- §3: written communication required for effect. -/
def writtenTransferEffectGate (transferWrittenNotice : Bool) : Bool :=
  transferWrittenNotice

end CanonLaw.BookI.Canon190
