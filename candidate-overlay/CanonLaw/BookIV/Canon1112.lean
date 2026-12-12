import Std

namespace CanonLaw.BookIV.Canon1112

/- Canon 1112: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: exceptional lay delegation; subsequent amendments/conditions separately. -/
def layAssistanceDelegationGate (diocesanBishop : Bool) (shortagePriestsDeacons : Bool) (conferenceFavorable : Bool) (holySeePermission : Bool) : Bool :=
  (diocesanBishop && shortagePriestsDeacons && conferenceFavorable && holySeePermission)

/-- Sufficient local test: fixing holySeePermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layAssistanceDelegationGate_blocked (diocesanBishop : Bool) (shortagePriestsDeacons : Bool) (conferenceFavorable : Bool) :
    layAssistanceDelegationGate diocesanBishop shortagePriestsDeacons conferenceFavorable false = false := by
  cases diocesanBishop <;> cases shortagePriestsDeacons <;> cases conferenceFavorable <;> decide

/-- p1: 2016 amendment, notwithstanding general lay-assistance permission. -/
def easternLayDelegationBar (easternMarriageRequiresPriest : Bool) (layAssistant : Bool) : Bool :=
  (easternMarriageRequiresPriest && layAssistant)

/-- Sufficient local test: fixing layAssistant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem easternLayDelegationBar_blocked (easternMarriageRequiresPriest : Bool) :
    easternLayDelegationBar easternMarriageRequiresPriest false = false := by
  cases easternMarriageRequiresPriest <;> decide

/-- p2: Selection condition. -/
def layMarriageAssistantSuitability (suitablePerson : Bool) (canInstruct : Bool) (canPerformLiturgy : Bool) : Bool :=
  (suitablePerson && canInstruct && canPerformLiturgy)

/-- Sufficient local test: fixing canPerformLiturgy = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layMarriageAssistantSuitability_blocked (suitablePerson : Bool) (canInstruct : Bool) :
    layMarriageAssistantSuitability suitablePerson canInstruct false = false := by
  cases suitablePerson <;> cases canInstruct <;> decide

end CanonLaw.BookIV.Canon1112
