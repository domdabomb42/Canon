import Std

namespace CanonLaw.BookIV.Canon974

/- Canon 974: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: grave cause required for revocation by competent authority. -/
def revocationGate (habitualFaculty : Bool) (graveCause : Bool) : Bool :=
  (habitualFaculty && graveCause)

/-- Sufficient local test: fixing graveCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem revocationGate_blocked (habitualFaculty : Bool) :
    revocationGate habitualFaculty false = false := by
  cases habitualFaculty <;> decide

/-- p2: Revocation of granting ordinary's habitual faculty everywhere. -/
def grantingOrdinaryRevocationGlobal (grantingLocalOrdinary : Bool) (revokesHabitualFaculty : Bool) : Bool :=
  (grantingLocalOrdinary && revokesHabitualFaculty)

/-- Sufficient local test: fixing revokesHabitualFaculty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem grantingOrdinaryRevocationGlobal_blocked (grantingLocalOrdinary : Bool) :
    grantingOrdinaryRevocationGlobal grantingLocalOrdinary false = false := by
  cases grantingLocalOrdinary <;> decide

/-- p2: Revocation limited to territory. -/
def otherOrdinaryRevocationLocal (otherLocalOrdinary : Bool) (revokesFaculty : Bool) : Bool :=
  (otherLocalOrdinary && revokesFaculty)

/-- Sufficient local test: fixing revokesFaculty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherOrdinaryRevocationLocal_blocked (otherLocalOrdinary : Bool) :
    otherOrdinaryRevocationLocal otherLocalOrdinary false = false := by
  cases otherLocalOrdinary <;> decide

/-- p3: Notify incardination ordinary or competent superior. -/
def revocationNotificationDuty (localOrdinaryRevokes : Bool) : Bool :=
  localOrdinaryRevokes

/-- p4: Loss of faculty for members of institute everywhere. -/
def properMajorSuperiorRevocationGlobal (properMajorSuperior : Bool) (revokesFaculty : Bool) : Bool :=
  (properMajorSuperior && revokesFaculty)

/-- Sufficient local test: fixing revokesFaculty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem properMajorSuperiorRevocationGlobal_blocked (properMajorSuperior : Bool) :
    properMajorSuperiorRevocationGlobal properMajorSuperior false = false := by
  cases properMajorSuperior <;> decide

/-- p4: Loss only regarding superior's subjects. -/
def otherSuperiorRevocationRestricted (otherCompetentSuperior : Bool) (revokesFaculty : Bool) (ownSubjects : Bool) : Bool :=
  (otherCompetentSuperior && revokesFaculty && ownSubjects)

/-- Sufficient local test: fixing ownSubjects = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherSuperiorRevocationRestricted_blocked (otherCompetentSuperior : Bool) (revokesFaculty : Bool) :
    otherSuperiorRevocationRestricted otherCompetentSuperior revokesFaculty false = false := by
  cases otherCompetentSuperior <;> cases revokesFaculty <;> decide

end CanonLaw.BookIV.Canon974
