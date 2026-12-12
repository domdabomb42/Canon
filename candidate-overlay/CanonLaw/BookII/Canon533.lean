import Std

namespace CanonLaw.BookII.Canon533

/- Canon 533: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: residence exception. -/
def alternativeResidenceGate (ordinaryPermission : Bool) (justCause : Bool) (pastoralProvisionAdequate : Bool) : Bool :=
  (ordinaryPermission && justCause && pastoralProvisionAdequate)

/-- Sufficient local test: fixing pastoralProvisionAdequate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem alternativeResidenceGate_blocked (ordinaryPermission : Bool) (justCause : Bool) :
    alternativeResidenceGate ordinaryPermission justCause false = false := by
  cases ordinaryPermission <;> cases justCause <;> decide

/-- [p2] Notify ordinary; not necessarily obtain permission under this provision. -/
def pastorVacationNoticeDuty (pastor : Bool) (absenceLongerThanWeek : Bool) : Bool :=
  (pastor && absenceLongerThanWeek)

/-- Sufficient local test: fixing absenceLongerThanWeek = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastorVacationNoticeDuty_blocked (pastor : Bool) :
    pastorVacationNoticeDuty pastor false = false := by
  cases pastor <;> decide

/-- [p2] Annual retreat not counted; completed period adjudicated. -/
def pastorVacationLimitGate (pastor : Bool) (vacationMonthsAtMostOne : Bool) (graveContraryReason : Bool) : Bool :=
  (pastor && vacationMonthsAtMostOne && (!graveContraryReason))

/-- Sufficient local test: fixing graveContraryReason = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastorVacationLimitGate_blocked (pastor : Bool) (vacationMonthsAtMostOne : Bool) :
    pastorVacationLimitGate pastor vacationMonthsAtMostOne true = false := by
  cases pastor <;> cases vacationMonthsAtMostOne <;> decide

/-- [p3] Ensure priest with necessary faculties provides care under norms. -/
def absentPastorProvisionDuty (diocesanBishop : Bool) (pastorAbsent : Bool) : Bool :=
  (diocesanBishop && pastorAbsent)

/-- Sufficient local test: fixing pastorAbsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absentPastorProvisionDuty_blocked (diocesanBishop : Bool) :
    absentPastorProvisionDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon533
