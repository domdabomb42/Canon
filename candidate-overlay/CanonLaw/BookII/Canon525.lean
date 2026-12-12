import Std

namespace CanonLaw.BookII.Canon525

/- Canon 525: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 2: ordinary appointment distinct from installation or confirmation. -/
def temporaryGovernorAppointmentGate (vacantOrImpededSee : Bool) (temporaryGovernor : Bool) (elapsedFullYear : Bool) : Bool :=
  (vacantOrImpededSee && temporaryGovernor && elapsedFullYear)

/-- Sufficient local test: fixing elapsedFullYear = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporaryGovernorAppointmentGate_blocked (vacantOrImpededSee : Bool) (temporaryGovernor : Bool) :
    temporaryGovernorAppointmentGate vacantOrImpededSee temporaryGovernor false = false := by
  cases vacantOrImpededSee <;> cases temporaryGovernor <;> decide

/-- Institution or confirmation route has no one-year waiting condition, unlike free appointment. -/
def temporaryGovernorInstitutionGate (vacantOrImpededSee : Bool) (temporaryGovernor : Bool) (legitimatePresentationOrElection : Bool) : Bool :=
  (vacantOrImpededSee && temporaryGovernor && legitimatePresentationOrElection)

/-- Sufficient local test: fixing legitimatePresentationOrElection = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporaryGovernorInstitutionGate_blocked (vacantOrImpededSee : Bool) (temporaryGovernor : Bool) :
    temporaryGovernorInstitutionGate vacantOrImpededSee temporaryGovernor false = false := by
  cases vacantOrImpededSee <;> cases temporaryGovernor <;> decide

end CanonLaw.BookII.Canon525
