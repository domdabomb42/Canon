import Std

namespace CanonLaw.BookI.Canon33

/- Canon 33: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann29-34_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: contrary provision lacks force; cannot derogate from law. -/
def contraryProvisionNoForce (contraryLaw : Bool) : Bool :=
  contraryLaw

/-- §2: competent express or implied revocation; no automatic issuer-expiry rule. -/
def cessationGround (competentRevocation : Bool) (underlyingLawCeases : Bool) (issuerAuthorityCeases : Bool) (expressExpiry : Bool) : Bool :=
  (competentRevocation || underlyingLawCeases || (issuerAuthorityCeases && expressExpiry))

/-- Sufficient local test: fixing competentRevocation = false, underlyingLawCeases = false, expressExpiry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cessationGround_blocked (issuerAuthorityCeases : Bool) :
    cessationGround false false issuerAuthorityCeases false = false := by
  cases issuerAuthorityCeases <;> decide

/-- Sufficient local test: fixing underlyingLawCeases = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cessationGround_sufficient (competentRevocation : Bool) (issuerAuthorityCeases : Bool) (expressExpiry : Bool) :
    cessationGround competentRevocation true issuerAuthorityCeases expressExpiry = true := by
  cases competentRevocation <;> cases issuerAuthorityCeases <;> cases expressExpiry <;> decide

/-- §1: decree cannot derogate regardless of document title. -/
def nonDerogation (generalExecutoryDecree : Bool) : Bool :=
  generalExecutoryDecree

/-- §2: issuer expiry alone is not cessation; other causes may still end the decree. -/
def expiryAloneNoCessation (issuerAuthorityCeases : Bool) (expressExpiry : Bool) : Bool :=
  (issuerAuthorityCeases && (!expressExpiry))

/-- Sufficient local test: fixing expressExpiry = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expiryAloneNoCessation_blocked (issuerAuthorityCeases : Bool) :
    expiryAloneNoCessation issuerAuthorityCeases true = false := by
  cases issuerAuthorityCeases <;> decide

end CanonLaw.BookI.Canon33
