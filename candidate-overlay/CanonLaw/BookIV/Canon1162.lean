import Std

namespace CanonLaw.BookIV.Canon1162

/- Canon 1162: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: missing or revoked consent prevents sanation. -/
def sanationConsentBar (eitherPartyLacksCurrentConsent : Bool) : Bool :=
  eitherPartyLacksCurrentConsent

/-- p2: Retroactivity cannot precede later consent. -/
def laterConsentSanationStartingPoint (consentInitiallyAbsent : Bool) (laterGiven : Bool) : Bool :=
  (consentInitiallyAbsent && laterGiven)

/-- Sufficient local test: fixing laterGiven = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem laterConsentSanationStartingPoint_blocked (consentInitiallyAbsent : Bool) :
    laterConsentSanationStartingPoint consentInitiallyAbsent false = false := by
  cases consentInitiallyAbsent <;> decide

end CanonLaw.BookIV.Canon1162
