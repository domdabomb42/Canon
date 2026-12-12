import Std

namespace CanonLaw.BookVII.Canon1594

/- Canon 1594: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 2: presumed renunciation. -/
def petitionerRenunciationPresumption (initialUnexcusedAbsence : Bool) (failsSecondCitation : Bool) : Bool :=
  (initialUnexcusedAbsence && failsSecondCitation)

/-- Sufficient local test: fixing failsSecondCitation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem petitionerRenunciationPresumption_blocked (initialUnexcusedAbsence : Bool) :
    petitionerRenunciationPresumption initialUnexcusedAbsence false = false := by
  cases initialUnexcusedAbsence <;> decide

/-- maini1: Repeat citation before abandonment presumption. -/
def absentPetitionerRepeatCitation (petitionerMissesJoinder : Bool) (noSuitableExcuse : Bool) : Bool :=
  (petitionerMissesJoinder && noSuitableExcuse)

/-- Sufficient local test: fixing noSuitableExcuse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absentPetitionerRepeatCitation_blocked (petitionerMissesJoinder : Bool) :
    absentPetitionerRepeatCitation petitionerMissesJoinder false = false := by
  cases petitionerMissesJoinder <;> decide

/-- maini3: Apply canon 1593. -/
def returningPetitionerProcedure (petitionerLaterIntervenes : Bool) : Bool :=
  petitionerLaterIntervenes

end CanonLaw.BookVII.Canon1594
