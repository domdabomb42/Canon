import Std

namespace CanonLaw.BookII.Canon365

/- Canon 365: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: special diplomatic functions. -/
def stateRelationsFunction (pontificalLegate : Bool) (diplomaticAccreditation : Bool) : Bool :=
  (pontificalLegate && diplomaticAccreditation)

/-- Sufficient local test: fixing diplomaticAccreditation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem stateRelationsFunction_blocked (pontificalLegate : Bool) :
    stateRelationsFunction pontificalLegate false = false := by
  cases pontificalLegate <;> decide

/-- [p1i1] Diplomatic relations under international law. -/
def legateStateRelationsDuty (papalLegate : Bool) (alsoAccreditedToState : Bool) : Bool :=
  (papalLegate && alsoAccreditedToState)

/-- Sufficient local test: fixing alsoAccreditedToState = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateStateRelationsDuty_blocked (papalLegate : Bool) :
    legateStateRelationsDuty papalLegate false = false := by
  cases papalLegate <;> decide

/-- [p1i2] Negotiate and implement agreements in Church-state remit. -/
def legateConcordatFunction (papalLegate : Bool) (alsoAccreditedToState : Bool) : Bool :=
  (papalLegate && alsoAccreditedToState)

/-- Sufficient local test: fixing alsoAccreditedToState = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateConcordatFunction_blocked (papalLegate : Bool) :
    legateConcordatFunction papalLegate false = false := by
  cases papalLegate <;> decide

/-- [p2] Seek counsel and inform bishops. -/
def legateBishopConsultationDuty (papalLegate : Bool) (stateRelationsBusiness : Bool) (circumstancesSuggest : Bool) : Bool :=
  (papalLegate && stateRelationsBusiness && circumstancesSuggest)

/-- Sufficient local test: fixing circumstancesSuggest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateBishopConsultationDuty_blocked (papalLegate : Bool) (stateRelationsBusiness : Bool) :
    legateBishopConsultationDuty papalLegate stateRelationsBusiness false = false := by
  cases papalLegate <;> cases stateRelationsBusiness <;> decide

end CanonLaw.BookII.Canon365
