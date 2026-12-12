import Std

namespace CanonLaw.BookVII.Canon1746

/- Canon 1746: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Assignment route; pension alternative according to circumstances. -/
def otherOfficeProvisionGate (removedPastor : Bool) (suitableOtherOffice : Bool) : Bool :=
  (removedPastor && suitableOtherOffice)

/-- Sufficient local test: fixing suitableOtherOffice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherOfficeProvisionGate_blocked (removedPastor : Bool) :
    otherOfficeProvisionGate removedPastor false = false := by
  cases removedPastor <;> decide

/-- Alternative provision for removed pastor; no automatic pension amount. -/
def pensionProvisionRoute (removedPastor : Bool) (circumstancesPermit : Bool) (pensionAppropriate : Bool) : Bool :=
  (removedPastor && circumstancesPermit && pensionAppropriate)

/-- Sufficient local test: fixing pensionAppropriate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pensionProvisionRoute_blocked (removedPastor : Bool) (circumstancesPermit : Bool) :
    pensionProvisionRoute removedPastor circumstancesPermit false = false := by
  cases removedPastor <;> cases circumstancesPermit <;> decide

end CanonLaw.BookVII.Canon1746
