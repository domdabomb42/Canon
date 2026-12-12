import Std

namespace CanonLaw.BookII.Canon542

/- Canon 542: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 3: profession replaces ceremony. -/
def nonModeratorPossessionSubstitute (inSolidumPriest : Bool) (notModerator : Bool) (legitimateProfessionOfFaith : Bool) : Bool :=
  (inSolidumPriest && notModerator && legitimateProfessionOfFaith)

/-- Sufficient local test: fixing legitimateProfessionOfFaith = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonModeratorPossessionSubstitute_blocked (inSolidumPriest : Bool) (notModerator : Bool) :
    nonModeratorPossessionSubstitute inSolidumPriest notModerator false = false := by
  cases inSolidumPriest <;> cases notModerator <;> decide

/-- [maini1] Apply pastor qualification requirements to each joint priest. -/
def jointParishPriestQualification (priest : Bool) (qualifications521 : Bool) : Bool :=
  (priest && qualifications521)

/-- Sufficient local test: fixing qualifications521 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem jointParishPriestQualification_blocked (priest : Bool) :
    jointParishPriestQualification priest false = false := by
  cases priest <;> decide

/-- [maini2] Observe appointment norms; possession separately required. -/
def jointParishPriestAppointmentGate (appointmentOrInstitution : Bool) (cc522524Observed : Bool) : Bool :=
  (appointmentOrInstitution && cc522524Observed)

/-- Sufficient local test: fixing cc522524Observed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem jointParishPriestAppointmentGate_blocked (appointmentOrInstitution : Bool) :
    jointParishPriestAppointmentGate appointmentOrInstitution false = false := by
  cases appointmentOrInstitution <;> decide

/-- [maini3] Moderator follows c.527 §2 possession route. -/
def jointParishModeratorPossessionGate (moderator : Bool) (possession527Observed : Bool) : Bool :=
  (moderator && possession527Observed)

/-- Sufficient local test: fixing possession527Observed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem jointParishModeratorPossessionGate_blocked (moderator : Bool) :
    jointParishModeratorPossessionGate moderator false = false := by
  cases moderator <;> decide

end CanonLaw.BookII.Canon542
