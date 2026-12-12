import Std

namespace CanonLaw.BookII.Canon616

/- Canon 616: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary house route excludes reserved cases. -/
def ordinaryHouseSuppressionGate (supremeModerator : Bool) (bishopConsulted : Bool) (constitutionsObserved : Bool) (onlyHouse : Bool) (autonomousHouse : Bool) : Bool :=
  (supremeModerator && bishopConsulted && constitutionsObserved && (!onlyHouse) && (!autonomousHouse))

/-- Sufficient local test: fixing autonomousHouse = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryHouseSuppressionGate_blocked (supremeModerator : Bool) (bishopConsulted : Bool) (constitutionsObserved : Bool) (onlyHouse : Bool) :
    ordinaryHouseSuppressionGate supremeModerator bishopConsulted constitutionsObserved onlyHouse true = false := by
  cases supremeModerator <;> cases bishopConsulted <;> cases constitutionsObserved <;> cases onlyHouse <;> decide

/-- [p2] Exclusive suppression and disposition of goods; no ordinary moderator route. -/
def soleHouseSuppressionReserved (soleInstituteHouse : Bool) (holySee : Bool) : Bool :=
  (soleInstituteHouse && holySee)

/-- Sufficient local test: fixing holySee = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem soleHouseSuppressionReserved_blocked (soleInstituteHouse : Bool) :
    soleHouseSuppressionReserved soleInstituteHouse false = false := by
  cases soleInstituteHouse <;> decide

/-- [p3] Default general chapter competence, constitution exception. -/
def autonomousHouseSuppressionGate (autonomousHouse613 : Bool) (generalChapter : Bool) (constitutionsOtherwise : Bool) : Bool :=
  (autonomousHouse613 && generalChapter && (!constitutionsOtherwise))

/-- Sufficient local test: fixing constitutionsOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem autonomousHouseSuppressionGate_blocked (autonomousHouse613 : Bool) (generalChapter : Bool) :
    autonomousHouseSuppressionGate autonomousHouse613 generalChapter true = false := by
  cases autonomousHouse613 <;> cases generalChapter <;> decide

/-- [p4] Suppression reserved to Apostolic See, goods governed by constitutions. -/
def autonomousNunsMonasterySuppressionReserved (autonomousNunsMonastery : Bool) (apostolicSee : Bool) : Bool :=
  (autonomousNunsMonastery && apostolicSee)

/-- Sufficient local test: fixing apostolicSee = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem autonomousNunsMonasterySuppressionReserved_blocked (autonomousNunsMonastery : Bool) :
    autonomousNunsMonasterySuppressionReserved autonomousNunsMonastery false = false := by
  cases autonomousNunsMonastery <;> decide

end CanonLaw.BookII.Canon616
