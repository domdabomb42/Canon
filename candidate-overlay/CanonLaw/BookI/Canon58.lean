import Std

namespace CanonLaw.BookI.Canon58

/- Canon 58: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: decree cessation grounds; notice per c.47 where relevant. -/
def decreeCessation (legitimateCompetentRevocation : Bool) (underlyingLawCeases : Bool) : Bool :=
  (legitimateCompetentRevocation || underlyingLawCeases)

/-- Sufficient local test: fixing underlyingLawCeases = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem decreeCessation_sufficient (legitimateCompetentRevocation : Bool) :
    decreeCessation legitimateCompetentRevocation true = true := by
  cases legitimateCompetentRevocation <;> decide

/-- §2: singular precept without legitimate document. -/
def preceptExpiry (noLegitimateDocument : Bool) (issuerAuthorityCeased : Bool) : Bool :=
  (noLegitimateDocument && issuerAuthorityCeased)

/-- Sufficient local test: fixing issuerAuthorityCeased = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preceptExpiry_blocked (noLegitimateDocument : Bool) :
    preceptExpiry noLegitimateDocument false = false := by
  cases noLegitimateDocument <;> decide

end CanonLaw.BookI.Canon58
