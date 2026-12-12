import Std

namespace CanonLaw.BookII.Canon630

/- Canon 630: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: removes this prohibition only, general faculty separate. -/
def superiorConfessionGate (superior : Bool) (subjectRequestsFreelyOnOwnInitiative : Bool) : Bool :=
  (superior && subjectRequestsFreelyOnOwnInitiative)

/-- Sufficient local test: fixing subjectRequestsFreelyOnOwnInitiative = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem superiorConfessionGate_blocked (superior : Bool) :
    superiorConfessionGate superior false = false := by
  cases superior <;> decide

/-- [p1] Due freedom subject to institute discipline. -/
def conscienceAndPenanceFreedom (religiousMember : Bool) : Bool :=
  religiousMember

/-- [p2] Suitable confessors under proper law. -/
def confessorAvailabilityDuty (religiousSuperior : Bool) : Bool :=
  religiousSuperior

/-- [p3] Required ordinary confessor, no obligation to use. -/
def ordinaryConfessorProvisionGate (coveredCommunity : Bool) (localOrdinaryApproval : Bool) (communityConsulted : Bool) : Bool :=
  (coveredCommunity && localOrdinaryApproval && communityConsulted)

/-- Sufficient local test: fixing communityConsulted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryConfessorProvisionGate_blocked (coveredCommunity : Bool) (localOrdinaryApproval : Bool) :
    ordinaryConfessorProvisionGate coveredCommunity localOrdinaryApproval false = false := by
  cases coveredCommunity <;> cases localOrdinaryApproval <;> decide

/-- [p3] Availability does not compel member to confess to that priest. -/
def ordinaryConfessorNotMandatory (religiousMember : Bool) (ordinaryConfessorAvailable : Bool) : Bool :=
  (religiousMember && ordinaryConfessorAvailable)

/-- Sufficient local test: fixing ordinaryConfessorAvailable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryConfessorNotMandatory_blocked (religiousMember : Bool) :
    ordinaryConfessorNotMandatory religiousMember false = false := by
  cases religiousMember <;> decide

/-- [p5] Prohibition distinct from voluntary disclosure. -/
def coercedConscienceDisclosureBar (religiousSuperior : Bool) (inducesManifestationOfConscience : Bool) : Bool :=
  (religiousSuperior && inducesManifestationOfConscience)

/-- Sufficient local test: fixing inducesManifestationOfConscience = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem coercedConscienceDisclosureBar_blocked (religiousSuperior : Bool) :
    coercedConscienceDisclosureBar religiousSuperior false = false := by
  cases religiousSuperior <;> decide

end CanonLaw.BookII.Canon630
