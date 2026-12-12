import Std

namespace CanonLaw.BookVI.Canon1358

/- Canon 1358: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 read with 1361 §4; authority and other requirements separate. -/
def censureRemissionGate (contemptPurged : Bool) (harmRepairedAsRequired : Bool) : Bool :=
  (contemptPurged && harmRepairedAsRequired)

/-- Sufficient local test: fixing harmRepairedAsRequired = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem censureRemissionGate_blocked (contemptPurged : Bool) :
    censureRemissionGate contemptPurged false = false := by
  cases contemptPurged <;> decide

/-- May impose penance and measures under c.1348. -/
def remitterPastoralProvisionGate (censureRemitted : Bool) : Bool :=
  censureRemitted

end CanonLaw.BookVI.Canon1358
