import Std

namespace CanonLaw.BookII.Canon388

/- Canon 388: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: applies to identified day; delegation and make-up separately governed. -/
def massForPeopleDuty (diocesanBishop : Bool) (possessionTaken : Bool) (sundayOrObligationDay : Bool) : Bool :=
  (diocesanBishop && possessionTaken && sundayOrObligationDay)

/-- Sufficient local test: fixing sundayOrObligationDay = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem massForPeopleDuty_blocked (diocesanBishop : Bool) (possessionTaken : Bool) :
    massForPeopleDuty diocesanBishop possessionTaken false = false := by
  cases diocesanBishop <;> cases possessionTaken <;> decide

/-- [p2] Impediment alternative; mere convenience insufficient. -/
def massDelegationAlternative (bishop : Bool) (massForPeopleDue : Bool) (legitimateImpediment : Bool) (sameDayThroughOther : Bool) (orOtherDayPersonally : Bool) : Bool :=
  (bishop && massForPeopleDue && legitimateImpediment && (sameDayThroughOther || orOtherDayPersonally))

/-- Sufficient local test: fixing legitimateImpediment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem massDelegationAlternative_blocked (bishop : Bool) (massForPeopleDue : Bool) (sameDayThroughOther : Bool) (orOtherDayPersonally : Bool) :
    massDelegationAlternative bishop massForPeopleDue false sameDayThroughOther orOtherDayPersonally = false := by
  cases bishop <;> cases massForPeopleDue <;> cases sameDayThroughOther <;> cases orOtherDayPersonally <;> decide

/-- [p3] One Mass satisfies obligation for all entrusted peoples. -/
def singleMassMultipleDioceses (bishop : Bool) (multipleDioceses : Bool) (entrustedAllPeople : Bool) (oneMassForAll : Bool) : Bool :=
  (bishop && multipleDioceses && entrustedAllPeople && oneMassForAll)

/-- Sufficient local test: fixing oneMassForAll = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem singleMassMultipleDioceses_blocked (bishop : Bool) (multipleDioceses : Bool) (entrustedAllPeople : Bool) :
    singleMassMultipleDioceses bishop multipleDioceses entrustedAllPeople false = false := by
  cases bishop <;> cases multipleDioceses <;> cases entrustedAllPeople <;> decide

/-- [p4] Apply as many Masses as missed as soon as possible. -/
def omittedMassReparationDuty (bishop : Bool) (omittedRequiredMasses : Nat) : Bool :=
  (bishop && (decide (omittedRequiredMasses > 0)))

end CanonLaw.BookII.Canon388
