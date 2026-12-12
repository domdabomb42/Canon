import Std

namespace CanonLaw.BookII.Canon318

/- Canon 318: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: temporary trustee appointment permission. -/
def trusteeAppointmentGate (competentAuthority : Bool) (specialCircumstances : Bool) (graveReasons : Bool) : Bool :=
  (competentAuthority && specialCircumstances && graveReasons)

/-- Sufficient local test: fixing graveReasons = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem trusteeAppointmentGate_blocked (competentAuthority : Bool) (specialCircumstances : Bool) :
    trusteeAppointmentGate competentAuthority specialCircumstances false = false := by
  cases competentAuthority <;> cases specialCircumstances <;> decide

/-- §2: qualified removal gate. -/
def moderatorRemovalGate (appointingOrConfirmingAuthority : Bool) (justCause : Bool) (heardModeratorAndOfficials : Bool) : Bool :=
  (appointingOrConfirmingAuthority && justCause && heardModeratorAndOfficials)

/-- Sufficient local test: fixing heardModeratorAndOfficials = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem moderatorRemovalGate_blocked (appointingOrConfirmingAuthority : Bool) (justCause : Bool) :
    moderatorRemovalGate appointingOrConfirmingAuthority justCause false = false := by
  cases appointingOrConfirmingAuthority <;> cases justCause <;> decide

/-- [p2] Separate from moderator removal. -/
def chaplainRemovalGate (appointingAuthority : Bool) (canon192To195Observed : Bool) : Bool :=
  (appointingAuthority && canon192To195Observed)

/-- Sufficient local test: fixing canon192To195Observed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem chaplainRemovalGate_blocked (appointingAuthority : Bool) :
    chaplainRemovalGate appointingAuthority false = false := by
  cases appointingAuthority <;> decide

end CanonLaw.BookII.Canon318
