import Std

namespace CanonLaw.BookIV.Canon865

/- Canon 865: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary adult preparation distinct from death exception. -/
def adultOrdinaryPreparationGate (intention : Bool) (instructed : Bool) (testedChristianLife : Bool) (urgedContrition : Bool) : Bool :=
  (intention && instructed && testedChristianLife && urgedContrition)

/-- Sufficient local test: fixing urgedContrition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem adultOrdinaryPreparationGate_blocked (intention : Bool) (instructed : Bool) (testedChristianLife : Bool) :
    adultOrdinaryPreparationGate intention instructed testedChristianLife false = false := by
  cases intention <;> cases instructed <;> cases testedChristianLife <;> decide

/-- p2: Distinct emergency adult preparation route. -/
def adultDeathBaptismGate (deathDanger : Bool) (someFaithKnowledge : Bool) (manifestedIntention : Bool) (promisesObservance : Bool) : Bool :=
  (deathDanger && someFaithKnowledge && manifestedIntention && promisesObservance)

/-- Sufficient local test: fixing promisesObservance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem adultDeathBaptismGate_blocked (deathDanger : Bool) (someFaithKnowledge : Bool) (manifestedIntention : Bool) :
    adultDeathBaptismGate deathDanger someFaithKnowledge manifestedIntention false = false := by
  cases deathDanger <;> cases someFaithKnowledge <;> cases manifestedIntention <;> decide

/-- Ordinary admission prerequisites; urge contrition separately. -/
def adultAdmissionRequirements (intention : Bool) (sufficientlyInstructed : Bool) (testedInCatechumenate : Bool) : Bool :=
  (intention && sufficientlyInstructed && testedInCatechumenate)

/-- Sufficient local test: fixing testedInCatechumenate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem adultAdmissionRequirements_blocked (intention : Bool) (sufficientlyInstructed : Bool) :
    adultAdmissionRequirements intention sufficientlyInstructed false = false := by
  cases intention <;> cases sufficientlyInstructed <;> decide

/-- Urge adult sorrow for personal sins. -/
def contritionExhortationDuty (adultCandidate : Bool) : Bool :=
  adultCandidate

end CanonLaw.BookIV.Canon865
