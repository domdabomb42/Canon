import Std

namespace CanonLaw.BookII.Canon437

/- Canon 437: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: consent outside province does not extend permission. -/
def palliumUseGate (metropolitan : Bool) (ownProvince : Bool) (liturgicalNormsSatisfied : Bool) : Bool :=
  (metropolitan && ownProvince && liturgicalNormsSatisfied)

/-- Sufficient local test: fixing liturgicalNormsSatisfied = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem palliumUseGate_blocked (metropolitan : Bool) (ownProvince : Bool) :
    palliumUseGate metropolitan ownProvince false = false := by
  cases metropolitan <;> cases ownProvince <;> decide

/-- [p1] Request within three months from applicable event. -/
def palliumRequestDuty (metropolitan : Bool) (consecrationOrProvisionOccurred : Bool) : Bool :=
  (metropolitan && consecrationOrProvisionOccurred)

/-- Sufficient local test: fixing consecrationOrProvisionOccurred = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem palliumRequestDuty_blocked (metropolitan : Bool) :
    palliumRequestDuty metropolitan false = false := by
  cases metropolitan <;> decide

/-- [p3] Old pallium does not carry to new see. -/
def newPalliumDuty (metropolitan : Bool) (transferredToAnotherMetropolitanSee : Bool) : Bool :=
  (metropolitan && transferredToAnotherMetropolitanSee)

/-- Sufficient local test: fixing transferredToAnotherMetropolitanSee = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem newPalliumDuty_blocked (metropolitan : Bool) :
    newPalliumDuty metropolitan false = false := by
  cases metropolitan <;> decide

end CanonLaw.BookII.Canon437
