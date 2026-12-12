import Std

namespace CanonLaw.BookIV.Canon957

/- Canon 957: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Local ordinary monitors Mass obligations in secular churches. -/
def churchVigilance (localOrdinary : Bool) (churchOfSecularClergy : Bool) : Bool :=
  (localOrdinary && churchOfSecularClergy)

/-- Sufficient local test: fixing churchOfSecularClergy = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem churchVigilance_blocked (localOrdinary : Bool) :
    churchVigilance localOrdinary false = false := by
  cases localOrdinary <;> decide

/-- Superior's vigilance in religious/SAL church. -/
def religiousChurchVigilanceRightDuty (competentSuperior : Bool) (religiousInstituteOrSALChurch : Bool) : Bool :=
  (competentSuperior && religiousInstituteOrSALChurch)

/-- Sufficient local test: fixing religiousInstituteOrSALChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousChurchVigilanceRightDuty_blocked (competentSuperior : Bool) :
    religiousChurchVigilanceRightDuty competentSuperior false = false := by
  cases competentSuperior <;> decide

end CanonLaw.BookIV.Canon957
