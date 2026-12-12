import Std

namespace CanonLaw.BookI.Canon129

/- Canon 129: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: qualification for governance; not actual possession of authority. -/
def governanceQualification (sacredOrders : Bool) (accordingToLaw : Bool) : Bool :=
  (sacredOrders && accordingToLaw)

/-- Sufficient local test: fixing accordingToLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem governanceQualification_blocked (sacredOrders : Bool) :
    governanceQualification sacredOrders false = false := by
  cases sacredOrders <;> decide

/-- §2: cooperation according to law, not blanket competence. -/
def layCooperation (layFaithful : Bool) (permittedByLaw : Bool) : Bool :=
  (layFaithful && permittedByLaw)

/-- Sufficient local test: fixing permittedByLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layCooperation_blocked (layFaithful : Bool) :
    layCooperation layFaithful false = false := by
  cases layFaithful <;> decide

/-- §1: jurisdiction's divine institution as source classification, not personal power. -/
def governanceDivineInstitution (powerOfGovernance : Bool) : Bool :=
  powerOfGovernance

end CanonLaw.BookI.Canon129
