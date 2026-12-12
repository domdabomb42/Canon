import Std

namespace CanonLaw.BookII.Canon534

/- Canon 534: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: obligation, substitution allowed on impediment. -/
def massForPeopleDuty (pastor : Bool) (possessedParish : Bool) (sundayOrObligationDay : Bool) : Bool :=
  (pastor && possessedParish && sundayOrObligationDay)

/-- Sufficient local test: fixing sundayOrObligationDay = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem massForPeopleDuty_blocked (pastor : Bool) (possessedParish : Bool) :
    massForPeopleDuty pastor possessedParish false = false := by
  cases pastor <;> cases possessedParish <;> decide

/-- [p1] Alternative fulfillment, not blanket dispensation. -/
def pastorImpededMassAlternative (pastor : Bool) (massDue : Bool) (legitimateImpediment : Bool) (sameDayAnother : Bool) (otherDayPersonally : Bool) : Bool :=
  (pastor && massDue && legitimateImpediment && (sameDayAnother || otherDayPersonally))

/-- Sufficient local test: fixing legitimateImpediment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastorImpededMassAlternative_blocked (pastor : Bool) (massDue : Bool) (sameDayAnother : Bool) (otherDayPersonally : Bool) :
    pastorImpededMassAlternative pastor massDue false sameDayAnother otherDayPersonally = false := by
  cases pastor <;> cases massDue <;> cases sameDayAnother <;> cases otherDayPersonally <;> decide

/-- [p2] One Mass for entire entrusted people on required day. -/
def pastorMultiParishMassSuffices (pastor : Bool) (multipleParishes : Bool) (oneMassForAllPeople : Bool) : Bool :=
  (pastor && multipleParishes && oneMassForAllPeople)

/-- Sufficient local test: fixing oneMassForAllPeople = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastorMultiParishMassSuffices_blocked (pastor : Bool) (multipleParishes : Bool) :
    pastorMultiParishMassSuffices pastor multipleParishes false = false := by
  cases pastor <;> cases multipleParishes <;> decide

/-- [p3] Make up all omitted Masses promptly. -/
def pastorMissedMassDuty (pastor : Bool) (omittedMasses : Nat) : Bool :=
  (pastor && (decide (omittedMasses > 0)))

end CanonLaw.BookII.Canon534
