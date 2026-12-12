import Std

namespace CanonLaw.BookVII.Canon1729

/- Canon 1729: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1717-1731_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: damages intervention route. -/
def damagesInterventionGate (personallyInjured : Bool) (firstGrade : Bool) (applicableInterventionNormsObserved : Bool) : Bool :=
  (personallyInjured && firstGrade && applicableInterventionNormsObserved)

/-- Sufficient local test: fixing applicableInterventionNormsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem damagesInterventionGate_blocked (personallyInjured : Bool) (firstGrade : Bool) :
    damagesInterventionGate personallyInjured firstGrade false = false := by
  cases personallyInjured <;> cases firstGrade <;> decide

/-- p2: No admission of injured party after first grade if absent then. -/
def lateDamagesInterventionBar (laterGrade : Bool) (notIntervenedFirstGrade : Bool) : Bool :=
  (laterGrade && notIntervenedFirstGrade)

/-- Sufficient local test: fixing notIntervenedFirstGrade = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lateDamagesInterventionBar_blocked (laterGrade : Bool) :
    lateDamagesInterventionBar laterGrade false = false := by
  cases laterGrade <;> decide

/-- p3: Damages appeal may lie even if penal appeal unavailable. -/
def damagesAppealIndependence (damagesAppealOrdinarilyAvailable : Bool) : Bool :=
  damagesAppealOrdinarilyAvailable

/-- p3: Single appellate trial even if different appellants, subject to 1730. -/
def unifiedAppealTrialDuty (penalAppeal : Bool) (damagesAppeal : Bool) : Bool :=
  (penalAppeal && damagesAppeal)

/-- Sufficient local test: fixing damagesAppeal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unifiedAppealTrialDuty_blocked (penalAppeal : Bool) :
    unifiedAppealTrialDuty penalAppeal false = false := by
  cases penalAppeal <;> decide

end CanonLaw.BookVII.Canon1729
