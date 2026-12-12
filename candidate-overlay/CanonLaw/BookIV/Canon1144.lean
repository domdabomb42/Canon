import Std

namespace CanonLaw.BookIV.Canon1144

/- Canon 1144: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: dispensation from interrogation. -/
def interrogationDispensationGate (localOrdinary : Bool) (graveCause : Bool) (summaryProofImpossibleOrUseless : Bool) : Bool :=
  (localOrdinary && graveCause && summaryProofImpossibleOrUseless)

/-- Sufficient local test: fixing summaryProofImpossibleOrUseless = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interrogationDispensationGate_blocked (localOrdinary : Bool) (graveCause : Bool) :
    interrogationDispensationGate localOrdinary graveCause false = false := by
  cases localOrdinary <;> cases graveCause <;> decide

/-- p1: Interrogation generally necessary for valid new marriage, subject to §2. -/
def paulineInterrogationRequirement (newMarriageUnderPaulinePrivilege : Bool) (validDispensation : Bool) : Bool :=
  (newMarriageUnderPaulinePrivilege && (!validDispensation))

/-- Sufficient local test: fixing validDispensation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem paulineInterrogationRequirement_blocked (newMarriageUnderPaulinePrivilege : Bool) :
    paulineInterrogationRequirement newMarriageUnderPaulinePrivilege true = false := by
  cases newMarriageUnderPaulinePrivilege <;> decide

/-- p1i1: Ask unbaptized spouse whether willing to receive baptism. -/
def interrogationBaptismQuestionDuty (interrogationRequired : Bool) : Bool :=
  interrogationRequired

/-- p1i2: Ask whether willing to cohabit peacefully without offense to Creator. -/
def interrogationPeaceQuestionDuty (interrogationRequired : Bool) : Bool :=
  interrogationRequired

/-- Prior-baptism interrogation by permission for grave cause, distinct from dispensation. -/
def preBaptismInterrogationPermission (localOrdinary : Bool) (graveCause : Bool) : Bool :=
  (localOrdinary && graveCause)

/-- Sufficient local test: fixing graveCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preBaptismInterrogationPermission_blocked (localOrdinary : Bool) :
    preBaptismInterrogationPermission localOrdinary false = false := by
  cases localOrdinary <;> decide

end CanonLaw.BookIV.Canon1144
