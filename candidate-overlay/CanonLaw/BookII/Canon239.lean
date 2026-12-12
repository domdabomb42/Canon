import Std

namespace CanonLaw.BookII.Canon239

/- Canon 239: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: at least one spiritual director; other options preserved. -/
def spiritualDirectorMinimum (directors : Nat) : Bool :=
  (decide (directors ≥ 1))

/-- [p1] Rector and finance officer; vice-rector and faculty under separate conditions. -/
def seminaryStaffDuty (seminary : Bool) : Bool :=
  seminary

/-- [p1] Conditional appointment. -/
def viceRectorDuty (seminary : Bool) (needsViceRector : Bool) : Bool :=
  (seminary && needsViceRector)

/-- Sufficient local test: fixing needsViceRector = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem viceRectorDuty_blocked (seminary : Bool) :
    viceRectorDuty seminary false = false := by
  cases seminary <;> decide

/-- [p1] Conditional faculty provision. -/
def teachersProvisionDuty (seminary : Bool) (studentsStudyThere : Bool) : Bool :=
  (seminary && studentsStudyThere)

/-- Sufficient local test: fixing studentsStudyThere = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem teachersProvisionDuty_blocked (seminary : Bool) :
    teachersProvisionDuty seminary false = false := by
  cases seminary <;> decide

/-- [p2] Freedom to approach other designated priests. -/
def otherSpiritualDirectorFreedom (seminarian : Bool) (bishopDesignatedPriest : Bool) : Bool :=
  (seminarian && bishopDesignatedPriest)

/-- Sufficient local test: fixing bishopDesignatedPriest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherSpiritualDirectorFreedom_blocked (seminarian : Bool) :
    otherSpiritualDirectorFreedom seminarian false = false := by
  cases seminarian <;> decide

/-- [p3] Statutes specify participation in rector's responsibility. -/
def participatoryStatutesDuty (seminary : Bool) : Bool :=
  seminary

end CanonLaw.BookII.Canon239
