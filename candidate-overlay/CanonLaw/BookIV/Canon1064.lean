import Std

namespace CanonLaw.BookIV.Canon1064

/- Canon 1064: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Organize pastoral assistance. -/
def assistanceOrganizationDuty (localOrdinary : Bool) : Bool :=
  localOrdinary

/-- Consult experienced expert men and women where opportune. -/
def expertConsultationForMarriageAssistance (localOrdinary : Bool) (judgesOpportune : Bool) : Bool :=
  (localOrdinary && judgesOpportune)

/-- Sufficient local test: fixing judgesOpportune = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expertConsultationForMarriageAssistance_blocked (localOrdinary : Bool) :
    expertConsultationForMarriageAssistance localOrdinary false = false := by
  cases localOrdinary <;> decide

end CanonLaw.BookIV.Canon1064
