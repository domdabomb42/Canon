import Std

namespace CanonLaw.BookII.Canon611

/- Canon 611: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 2: attached consent conditions preserved. -/
def properWorksRight (bishopConsentToErect : Bool) (properWorks : Bool) (lawfulConditionsObserved : Bool) : Bool :=
  (bishopConsentToErect && properWorks && lawfulConditionsObserved)

/-- Sufficient local test: fixing lawfulConditionsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem properWorksRight_blocked (bishopConsentToErect : Bool) (properWorks : Bool) :
    properWorksRight bishopConsentToErect properWorks false = false := by
  cases bishopConsentToErect <;> cases properWorks <;> decide

/-- Consent entails right to live according to institute's character. -/
def properLifeRight (bishopConsentToErect : Bool) : Bool :=
  bishopConsentToErect

/-- Church and sacred ministry rights subject to c.1215 §3 and other law. -/
def clericalInstituteChurchMinistryRight (bishopConsentToErect : Bool) (clericalInstitute : Bool) (legalRequirementsObserved : Bool) : Bool :=
  (bishopConsentToErect && clericalInstitute && legalRequirementsObserved)

/-- Sufficient local test: fixing legalRequirementsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericalInstituteChurchMinistryRight_blocked (bishopConsentToErect : Bool) (clericalInstitute : Bool) :
    clericalInstituteChurchMinistryRight bishopConsentToErect clericalInstitute false = false := by
  cases bishopConsentToErect <;> cases clericalInstitute <;> decide

end CanonLaw.BookII.Canon611
