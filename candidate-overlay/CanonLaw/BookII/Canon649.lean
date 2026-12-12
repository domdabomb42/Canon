import Std

namespace CanonLaw.BookII.Canon649

/- Canon 649: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: exclusions under cc.647–648 adjudicated before counting. -/
def absenceInvalidity (coveredAbsence : Bool) (months : Nat) : Bool :=
  (coveredAbsence && (decide (months > 3)))

/-- §1: makeup not synonymous with invalidity. -/
def makeupRequired (coveredAbsence : Bool) (days : Nat) : Bool :=
  (coveredAbsence && (decide (days > 15)))

/-- [p2] Maximum 15-day anticipation. -/
def firstProfessionAnticipationGate (majorSuperiorPermission : Bool) (daysEarly : Nat) : Bool :=
  (majorSuperiorPermission && (decide (daysEarly ≤ 15)))

end CanonLaw.BookII.Canon649
