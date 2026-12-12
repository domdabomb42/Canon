import Std

namespace CanonLaw.BookII.Canon553

/- Canon 553: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: default appointment procedure. -/
def deanAppointmentGate (diocesanBishop : Bool) (particularLawOtherwise : Bool) (priestsHeard : Bool) : Bool :=
  (diocesanBishop && (!particularLawOtherwise) && priestsHeard)

/-- Sufficient local test: fixing priestsHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deanAppointmentGate_blocked (diocesanBishop : Bool) (particularLawOtherwise : Bool) :
    deanAppointmentGate diocesanBishop particularLawOtherwise false = false := by
  cases diocesanBishop <;> cases particularLawOtherwise <;> decide

/-- [p1] Office classification also called dean or archpriest. -/
def vicarForaneClassification (priest : Bool) (headsVicariateForane : Bool) : Bool :=
  (priest && headsVicariateForane)

/-- Sufficient local test: fixing headsVicariateForane = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicarForaneClassification_blocked (priest : Bool) :
    vicarForaneClassification priest false = false := by
  cases priest <;> decide

end CanonLaw.BookII.Canon553
