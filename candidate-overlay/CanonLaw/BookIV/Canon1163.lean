import Std

namespace CanonLaw.BookIV.Canon1163

/- Canon 1163: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: no sanation until impediment ceases. -/
def naturalDivineImpedimentBar (naturalOrDivinePositiveImpediment : Bool) (notCeased : Bool) : Bool :=
  (naturalOrDivinePositiveImpediment && notCeased)

/-- Sufficient local test: fixing notCeased = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem naturalDivineImpedimentBar_blocked (naturalOrDivinePositiveImpediment : Bool) :
    naturalDivineImpedimentBar naturalOrDivinePositiveImpediment false = false := by
  cases naturalOrDivinePositiveImpediment <;> decide

/-- p1: Subsisting consent condition; competence and dispensation external. -/
def impedimentOrFormSanationConsentGate (impedimentOrFormDefect : Bool) (eachConsentPersists : Bool) : Bool :=
  (impedimentOrFormDefect && eachConsentPersists)

/-- Sufficient local test: fixing eachConsentPersists = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem impedimentOrFormSanationConsentGate_blocked (impedimentOrFormDefect : Bool) :
    impedimentOrFormSanationConsentGate impedimentOrFormDefect false = false := by
  cases impedimentOrFormDefect <;> decide

end CanonLaw.BookIV.Canon1163
