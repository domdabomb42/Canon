import Std

namespace CanonLaw.BookIV.Canon911

/- Canon 911: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: duty and right within pastoral responsibility. -/
def viaticumCareDuty (pastorOrChaplainOrSuperior : Bool) (personInDangerOfDeath : Bool) : Bool :=
  (pastorOrChaplainOrSuperior && personInDangerOfDeath)

/-- Sufficient local test: fixing personInDangerOfDeath = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem viaticumCareDuty_blocked (pastorOrChaplainOrSuperior : Bool) :
    viaticumCareDuty pastorOrChaplainOrSuperior false = false := by
  cases pastorOrChaplainOrSuperior <;> decide

/-- p2: Other minister route; subsequent notification required separately. -/
def otherMinisterViaticumDuty (communionMinister : Bool) (necessity : Bool) (permissionPresumed : Bool) : Bool :=
  (communionMinister && (necessity || permissionPresumed))

/-- Sufficient local test: fixing communionMinister = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherMinisterViaticumDuty_blocked (necessity : Bool) (permissionPresumed : Bool) :
    otherMinisterViaticumDuty false necessity permissionPresumed = false := by
  cases necessity <;> cases permissionPresumed <;> decide

/-- Sufficient local test: fixing communionMinister = true, permissionPresumed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherMinisterViaticumDuty_sufficient (necessity : Bool) :
    otherMinisterViaticumDuty true necessity true = true := by
  cases necessity <;> decide

/-- p2: Notify responsible pastor chaplain or superior afterwards. -/
def viaticumNotificationDuty (otherMinister : Bool) (broughtViaticum : Bool) : Bool :=
  (otherMinister && broughtViaticum)

/-- Sufficient local test: fixing broughtViaticum = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem viaticumNotificationDuty_blocked (otherMinister : Bool) :
    viaticumNotificationDuty otherMinister false = false := by
  cases otherMinister <;> decide

/-- Duty and right for sick entrusted to care, superior route limited to house residents. -/
def viaticumOfficeDutyAndRight (pastor : Bool) (parochialVicar : Bool) (chaplain : Bool) (clericalInstituteOrSALSuperior : Bool) (houseResident : Bool) : Bool :=
  (pastor || parochialVicar || chaplain || (clericalInstituteOrSALSuperior && houseResident))

/-- Sufficient local test: fixing chaplain = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem viaticumOfficeDutyAndRight_sufficient (pastor : Bool) (parochialVicar : Bool) (clericalInstituteOrSALSuperior : Bool) (houseResident : Bool) :
    viaticumOfficeDutyAndRight pastor parochialVicar true clericalInstituteOrSALSuperior houseResident = true := by
  cases pastor <;> cases parochialVicar <;> cases clericalInstituteOrSALSuperior <;> cases houseResident <;> decide

end CanonLaw.BookIV.Canon911
