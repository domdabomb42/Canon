import Std

namespace CanonLaw.BookI.Canon131

/- Canon 131: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary-power classification. -/
def ordinaryPower (attachedToOfficeByLaw : Bool) : Bool :=
  attachedToOfficeByLaw

/-- §3: claimant bears burden of proof. -/
def delegationBurden (claimsDelegation : Bool) : Bool :=
  claimsDelegation

/-- §1: delegated power not attached by law to office. -/
def delegatedPower (grantedToPerson : Bool) (notThroughOffice : Bool) : Bool :=
  (grantedToPerson && notThroughOffice)

/-- Sufficient local test: fixing notThroughOffice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem delegatedPower_blocked (grantedToPerson : Bool) :
    delegatedPower grantedToPerson false = false := by
  cases grantedToPerson <;> decide

/-- §2: ordinary power proper or vicarious, classify case externally. -/
def ordinaryPowerKinds (ordinaryPower : Bool) (properOrVicarious : Bool) : Bool :=
  (ordinaryPower && properOrVicarious)

/-- Sufficient local test: fixing properOrVicarious = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryPowerKinds_blocked (ordinaryPower : Bool) :
    ordinaryPowerKinds ordinaryPower false = false := by
  cases ordinaryPower <;> decide

end CanonLaw.BookI.Canon131
