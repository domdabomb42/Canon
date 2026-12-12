import Std

namespace CanonLaw.BookIV.Canon1011

/- Canon 1011: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: exception to cathedral location. -/
def otherOrdinationLocation (pastoralReason : Bool) (otherChurchOrOratory : Bool) : Bool :=
  (pastoralReason && otherChurchOrOratory)

/-- Sufficient local test: fixing otherChurchOrOratory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherOrdinationLocation_blocked (pastoralReason : Bool) :
    otherOrdinationLocation pastoralReason false = false := by
  cases pastoralReason <;> decide

/-- p2: Invite clerics and other faithful to maximize participation. -/
def ordinationInvitationDuty (ordinationCelebration : Bool) : Bool :=
  ordinationCelebration

/-- Ordinary and exceptional venues. -/
def ordinationVenuePrescription (cathedral : Bool) (pastoralReason : Bool) (otherChurchOrOratory : Bool) : Bool :=
  (cathedral || (pastoralReason && otherChurchOrOratory))

/-- Sufficient local test: fixing cathedral = false, otherChurchOrOratory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinationVenuePrescription_blocked (pastoralReason : Bool) :
    ordinationVenuePrescription false pastoralReason false = false := by
  cases pastoralReason <;> decide

/-- Sufficient local test: fixing cathedral = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinationVenuePrescription_sufficient (pastoralReason : Bool) (otherChurchOrOratory : Bool) :
    ordinationVenuePrescription true pastoralReason otherChurchOrOratory = true := by
  cases pastoralReason <;> cases otherChurchOrOratory <;> decide

end CanonLaw.BookIV.Canon1011
