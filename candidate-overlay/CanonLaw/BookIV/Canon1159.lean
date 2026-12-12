import Std

namespace CanonLaw.BookIV.Canon1159

/- Canon 1159: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: substantive consent requirements; form separately. -/
def defectiveConsentConvalidationGate (nonConsentingPartyNowConsents : Bool) (otherConsentPersists : Bool) : Bool :=
  (nonConsentingPartyNowConsents && otherConsentPersists)

/-- Sufficient local test: fixing otherConsentPersists = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem defectiveConsentConvalidationGate_blocked (nonConsentingPartyNowConsents : Bool) :
    defectiveConsentConvalidationGate nonConsentingPartyNowConsents false = false := by
  cases nonConsentingPartyNowConsents <;> decide

/-- p2: Private route, other party consent must persist under paragraph 1. -/
def unprovableConsentDefectPrivateGate (defectUnprovable : Bool) (formerlyNonconsentingNowConsents : Bool) : Bool :=
  (defectUnprovable && formerlyNonconsentingNowConsents)

/-- Sufficient local test: fixing formerlyNonconsentingNowConsents = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unprovableConsentDefectPrivateGate_blocked (defectUnprovable : Bool) :
    unprovableConsentDefectPrivateGate defectUnprovable false = false := by
  cases defectUnprovable <;> decide

/-- p3: Canonical form required for renewed consent. -/
def provableConsentDefectCanonicalFormDuty (defectProvable : Bool) : Bool :=
  defectProvable

end CanonLaw.BookIV.Canon1159
