import Std

namespace CanonLaw.BookIV.Canon999

/- Canon 999: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 2: priest blesses oil in necessity during celebration. -/
def priestOilBlessingException (priest : Bool) (necessity : Bool) (actualCelebration : Bool) : Bool :=
  (priest && necessity && actualCelebration)

/-- Sufficient local test: fixing actualCelebration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priestOilBlessingException_blocked (priest : Bool) (necessity : Bool) :
    priestOilBlessingException priest necessity false = false := by
  cases priest <;> cases necessity <;> decide

/-- maini1: Competence by law to bless oil. -/
def equivalentBishopOilBlessing (equivalentDiocesanBishop : Bool) : Bool :=
  equivalentDiocesanBishop

end CanonLaw.BookIV.Canon999
