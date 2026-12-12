import Std

namespace CanonLaw.BookII.Canon407

/- Canon 407: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: consultation on major matters. -/
def mutualConsultationDuty (bishopCoadjutorOrSpecialAuxiliary : Bool) (majorMatter : Bool) : Bool :=
  (bishopCoadjutorOrSpecialAuxiliary && majorMatter)

/-- Sufficient local test: fixing majorMatter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mutualConsultationDuty_blocked (bishopCoadjutorOrSpecialAuxiliary : Bool) :
    mutualConsultationDuty bishopCoadjutorOrSpecialAuxiliary false = false := by
  cases bishopCoadjutorOrSpecialAuxiliary <;> decide

/-- [p2] Auxiliaries especially consulted in important pastoral matters. -/
def auxiliaryPriorityConsultationDuty (diocesanBishop : Bool) (majorMatter : Bool) (auxiliaryAvailable : Bool) : Bool :=
  (diocesanBishop && majorMatter && auxiliaryAvailable)

/-- Sufficient local test: fixing auxiliaryAvailable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem auxiliaryPriorityConsultationDuty_blocked (diocesanBishop : Bool) (majorMatter : Bool) :
    auxiliaryPriorityConsultationDuty diocesanBishop majorMatter false = false := by
  cases diocesanBishop <;> cases majorMatter <;> decide

/-- [p3] Exercise functions in harmonious cooperation with bishop. -/
def auxiliaryHarmonyDuty (coadjutorOrAuxiliary : Bool) : Bool :=
  coadjutorOrAuxiliary

end CanonLaw.BookII.Canon407
