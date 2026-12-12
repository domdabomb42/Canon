import Std

namespace CanonLaw.BookIII.Canon801

/- Canon 801: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- School erection consent. -/
def religiousSchoolGate (educationInstitute : Bool) (diocesanBishopConsent : Bool) : Bool :=
  (educationInstitute && diocesanBishopConsent)

/-- Sufficient local test: fixing diocesanBishopConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousSchoolGate_blocked (educationInstitute : Bool) :
    religiousSchoolGate educationInstitute false = false := by
  cases educationInstitute <;> decide

/-- [main] Faithful retention of educational mission; school establishment consent separately required. -/
def educationInstituteMissionRetentionDuty (educationInstitute : Bool) : Bool :=
  educationInstitute

end CanonLaw.BookIII.Canon801
