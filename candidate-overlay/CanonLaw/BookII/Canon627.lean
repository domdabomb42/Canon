import Std

namespace CanonLaw.BookII.Canon627

/- Canon 627: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: cross-reference, no substituted council procedure. -/
def validConsentGate (actRequiresConsent : Bool) (consentObtainedAccordingTo127 : Bool) : Bool :=
  (actRequiresConsent && consentObtainedAccordingTo127)

/-- Sufficient local test: fixing consentObtainedAccordingTo127 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem validConsentGate_blocked (actRequiresConsent : Bool) :
    validConsentGate actRequiresConsent false = false := by
  cases actRequiresConsent <;> decide

/-- [p1] Have council and use assistance according to constitutions. -/
def superiorCouncilAssistanceDuty (instituteSuperior : Bool) : Bool :=
  instituteSuperior

end CanonLaw.BookII.Canon627
