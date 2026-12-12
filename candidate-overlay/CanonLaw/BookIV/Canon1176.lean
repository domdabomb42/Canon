import Std

namespace CanonLaw.BookIV.Canon1176

/- Canon 1176: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: cremation not inherently prohibited. -/
def cremationProhibition (cremation : Bool) (reasonsContraryChristianDoctrine : Bool) : Bool :=
  (cremation && reasonsContraryChristianDoctrine)

/-- Sufficient local test: fixing reasonsContraryChristianDoctrine = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cremationProhibition_blocked (cremation : Bool) :
    cremationProhibition cremation false = false := by
  cases cremation <;> decide

/-- p1: General funeral entitlement subject to law. -/
def faithfulFuneralDuty (deceasedFaithful : Bool) (lawExcludesFuneral : Bool) : Bool :=
  (deceasedFaithful && (!lawExcludesFuneral))

/-- Sufficient local test: fixing lawExcludesFuneral = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem faithfulFuneralDuty_blocked (deceasedFaithful : Bool) :
    faithfulFuneralDuty deceasedFaithful true = false := by
  cases deceasedFaithful <;> decide

/-- p2: Liturgical norms govern funeral celebration. -/
def funeralLiturgicalLawDuty (ecclesiasticalFuneral : Bool) : Bool :=
  ecclesiasticalFuneral

end CanonLaw.BookIV.Canon1176
