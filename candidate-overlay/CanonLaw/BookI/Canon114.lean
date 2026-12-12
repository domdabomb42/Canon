import Std

namespace CanonLaw.BookI.Canon114

/- Canon 114: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: routes to constitution; purposes and other requirements separately adjudicated. -/
def constitutionRoute (byLaw : Bool) (competentSpecialDecree : Bool) : Bool :=
  (byLaw || competentSpecialDecree)

/-- Sufficient local test: fixing competentSpecialDecree = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem constitutionRoute_sufficient (byLaw : Bool) :
    constitutionRoute byLaw true = true := by
  cases byLaw <;> decide

/-- §3: limits conferral by authority; not a validity judgment. -/
def conferralPurposeGate (usefulPurpose : Bool) (adequateMeans : Bool) : Bool :=
  (usefulPurpose && adequateMeans)

/-- Sufficient local test: fixing adequateMeans = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conferralPurposeGate_blocked (usefulPurpose : Bool) :
    conferralPurposeGate usefulPurpose false = false := by
  cases usefulPurpose <;> decide

/-- §§1–2: qualifying purpose may be spiritual or temporal charity; no numerical adequacy rule. -/
def ecclesialPurposeGate (aggregate : Bool) (ecclesialMission : Bool) (transcendsIndividuals : Bool) (piety : Bool) (apostolate : Bool) (charity : Bool) : Bool :=
  (aggregate && ecclesialMission && transcendsIndividuals && (piety || apostolate || charity))

/-- Sufficient local test: fixing transcendsIndividuals = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ecclesialPurposeGate_blocked (aggregate : Bool) (ecclesialMission : Bool) (piety : Bool) (apostolate : Bool) (charity : Bool) :
    ecclesialPurposeGate aggregate ecclesialMission false piety apostolate charity = false := by
  cases aggregate <;> cases ecclesialMission <;> cases piety <;> cases apostolate <;> cases charity <;> decide

end CanonLaw.BookI.Canon114
