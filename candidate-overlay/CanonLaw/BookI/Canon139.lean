import Std

namespace CanonLaw.BookI.Canon139

/- Canon 139: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: involvement restriction and duty to notify if intervening. -/
def lowerInterventionGate (submittedHigher : Bool) (graveAndUrgent : Bool) : Bool :=
  ((!submittedHigher) || graveAndUrgent)

/-- Sufficient local test: fixing graveAndUrgent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lowerInterventionGate_sufficient (submittedHigher : Bool) :
    lowerInterventionGate submittedHigher true = true := by
  cases submittedHigher <;> decide

/-- §1: approach even to superior does not alone suspend another competent authority. -/
def otherPowerNotSuspended (approachCompetentAuthority : Bool) (otherCompetentAuthority : Bool) (contraryLaw : Bool) : Bool :=
  (approachCompetentAuthority && otherCompetentAuthority && (!contraryLaw))

/-- Sufficient local test: fixing contraryLaw = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherPowerNotSuspended_blocked (approachCompetentAuthority : Bool) (otherCompetentAuthority : Bool) :
    otherPowerNotSuspended approachCompetentAuthority otherCompetentAuthority true = false := by
  cases approachCompetentAuthority <;> cases otherCompetentAuthority <;> decide

/-- §2: immediate notification duty when lower intervenes under exception. -/
def notifyHigherDuty (caseSubmittedHigher : Bool) (lowerIntervenes : Bool) (graveUrgentCause : Bool) : Bool :=
  (caseSubmittedHigher && lowerIntervenes && graveUrgentCause)

/-- Sufficient local test: fixing graveUrgentCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem notifyHigherDuty_blocked (caseSubmittedHigher : Bool) (lowerIntervenes : Bool) :
    notifyHigherDuty caseSubmittedHigher lowerIntervenes false = false := by
  cases caseSubmittedHigher <;> cases lowerIntervenes <;> decide

end CanonLaw.BookI.Canon139
