import Std

namespace CanonLaw.BookII.Canon665

/- Canon 665: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: extended absence route. -/
def extendedAbsenceGate (majorSuperior : Bool) (councilConsent : Bool) (justCause : Bool) (months : Nat) (healthStudyOrInstituteApostolate : Bool) : Bool :=
  (majorSuperior && councilConsent && justCause && ((decide (months ≤ 12)) || healthStudyOrInstituteApostolate))

/-- [p2] Seek out and assist return; dismissal separate. -/
def returnOfAbsentReligiousDuty (superior : Bool) (memberIllegitimatelyAbsent : Bool) : Bool :=
  (superior && memberIllegitimatelyAbsent)

/-- Sufficient local test: fixing memberIllegitimatelyAbsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem returnOfAbsentReligiousDuty_blocked (superior : Bool) :
    returnOfAbsentReligiousDuty superior false = false := by
  cases superior <;> decide

end CanonLaw.BookII.Canon665
