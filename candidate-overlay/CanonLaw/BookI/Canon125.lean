import Std

namespace CanonLaw.BookI.Canon125

/- Canon 125: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann124-128_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: legal nonoccurrence under irresistible external force. -/
def treatedAsNeverPlaced (externalForce : Bool) (irresistible : Bool) : Bool :=
  (externalForce && irresistible)

/-- Sufficient local test: fixing irresistible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem treatedAsNeverPlaced_blocked (externalForce : Bool) :
    treatedAsNeverPlaced externalForce false = false := by
  cases externalForce <;> decide

/-- §2: ground for judicial rescission; no automatic nullity. -/
def rescissionGround (graveUnjustFear : Bool) (malice : Bool) : Bool :=
  (graveUnjustFear || malice)

/-- Sufficient local test: fixing malice = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rescissionGround_sufficient (graveUnjustFear : Bool) :
    rescissionGround graveUnjustFear true = true := by
  cases graveUnjustFear <;> decide

/-- §2: this defect alone does not invalidate under general rule; rescission separate. -/
def fearMaliceNotInvalidOnGround (graveUnjustFearOrMalice : Bool) (lawOtherwise : Bool) : Bool :=
  (graveUnjustFearOrMalice && (!lawOtherwise))

/-- Sufficient local test: fixing lawOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fearMaliceNotInvalidOnGround_blocked (graveUnjustFearOrMalice : Bool) :
    fearMaliceNotInvalidOnGround graveUnjustFearOrMalice true = false := by
  cases graveUnjustFearOrMalice <;> decide

/-- §2: possible rescission via judgment and specified initiation; not automatic rescission. -/
def judicialRescissionInitiation (fearOrMalice : Bool) (injuredPartyRequest : Bool) (successorRequest : Bool) (judgeExOfficio : Bool) : Bool :=
  (fearOrMalice && (injuredPartyRequest || successorRequest || judgeExOfficio))

/-- Sufficient local test: fixing fearOrMalice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judicialRescissionInitiation_blocked (injuredPartyRequest : Bool) (successorRequest : Bool) (judgeExOfficio : Bool) :
    judicialRescissionInitiation false injuredPartyRequest successorRequest judgeExOfficio = false := by
  cases injuredPartyRequest <;> cases successorRequest <;> cases judgeExOfficio <;> decide

/-- Sufficient local test: fixing fearOrMalice = true, judgeExOfficio = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judicialRescissionInitiation_sufficient (injuredPartyRequest : Bool) (successorRequest : Bool) :
    judicialRescissionInitiation true injuredPartyRequest successorRequest true = true := by
  cases injuredPartyRequest <;> cases successorRequest <;> decide

end CanonLaw.BookI.Canon125
