import Std

namespace CanonLaw.BookIV.Canon1149

/- Canon 1149: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Special dissolution route subject to canon 1141. -/
def captivityMarriageGate (initiallyUnbaptized : Bool) (catholicBaptism : Bool) (cannotRestoreCohabitation : Bool) (captivityOrPersecution : Bool) (notCanon1141Bar : Bool) : Bool :=
  (initiallyUnbaptized && catholicBaptism && cannotRestoreCohabitation && captivityOrPersecution && notCanon1141Bar)

/-- Sufficient local test: fixing notCanon1141Bar = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem captivityMarriageGate_blocked (initiallyUnbaptized : Bool) (catholicBaptism : Bool) (cannotRestoreCohabitation : Bool) (captivityOrPersecution : Bool) :
    captivityMarriageGate initiallyUnbaptized catholicBaptism cannotRestoreCohabitation captivityOrPersecution false = false := by
  cases initiallyUnbaptized <;> cases catholicBaptism <;> cases cannotRestoreCohabitation <;> cases captivityOrPersecution <;> decide

end CanonLaw.BookIV.Canon1149
