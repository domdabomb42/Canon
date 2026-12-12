import Std

namespace CanonLaw.BookIV.Canon1080

/- Canon 1080: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §1: emergency competence gate for discovered impediment. -/
def preparedWeddingDispensationGate (allPrepared : Bool) (probableGraveHarmIfDelayed : Bool) (competentDispenser : Bool) (notReservedItem1 : Bool) : Bool :=
  (allPrepared && probableGraveHarmIfDelayed && competentDispenser && notReservedItem1)

/-- Sufficient local test: fixing notReservedItem1 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preparedWeddingDispensationGate_blocked (allPrepared : Bool) (probableGraveHarmIfDelayed : Bool) (competentDispenser : Bool) :
    preparedWeddingDispensationGate allPrepared probableGraveHarmIfDelayed competentDispenser false = false := by
  cases allPrepared <;> cases probableGraveHarmIfDelayed <;> cases competentDispenser <;> decide

/-- p2: Convalidation extension subject to paragraph 1 exclusions. -/
def urgentConvalidationDispensationGate (convalidation : Bool) (sameGraveDelayDanger : Bool) (insufficientRecourseTime : Bool) (impedimentDispensableUnder1080 : Bool) : Bool :=
  (convalidation && sameGraveDelayDanger && insufficientRecourseTime && impedimentDispensableUnder1080)

/-- Sufficient local test: fixing impedimentDispensableUnder1080 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem urgentConvalidationDispensationGate_blocked (convalidation : Bool) (sameGraveDelayDanger : Bool) (insufficientRecourseTime : Bool) :
    urgentConvalidationDispensationGate convalidation sameGraveDelayDanger insufficientRecourseTime false = false := by
  cases convalidation <;> cases sameGraveDelayDanger <;> cases insufficientRecourseTime <;> decide

/-- Local ordinary emergency branch; lawfully dispensable impediments assumed. -/
def preparedWeddingOrdinaryDispensationGate (allPrepared : Bool) (impedimentDiscovered : Bool) (probableGraveHarmDelay : Bool) (localOrdinary : Bool) (reservedItemOne : Bool) : Bool :=
  (allPrepared && impedimentDiscovered && probableGraveHarmDelay && localOrdinary && (!reservedItemOne))

/-- Sufficient local test: fixing reservedItemOne = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preparedWeddingOrdinaryDispensationGate_blocked (allPrepared : Bool) (impedimentDiscovered : Bool) (probableGraveHarmDelay : Bool) (localOrdinary : Bool) :
    preparedWeddingOrdinaryDispensationGate allPrepared impedimentDiscovered probableGraveHarmDelay localOrdinary true = false := by
  cases allPrepared <;> cases impedimentDiscovered <;> cases probableGraveHarmDelay <;> cases localOrdinary <;> decide

/-- Other specified dispensers only occult cases under 1079 §§2–3. -/
def preparedWeddingOtherDispensationGate (allPrepared : Bool) (impedimentDiscovered : Bool) (probableGraveHarmDelay : Bool) (occultCase : Bool) (authorized1079Dispenser : Bool) (requirements1079Met : Bool) (reservedItemOne : Bool) : Bool :=
  (allPrepared && impedimentDiscovered && probableGraveHarmDelay && occultCase && authorized1079Dispenser && requirements1079Met && (!reservedItemOne))

/-- Sufficient local test: fixing reservedItemOne = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preparedWeddingOtherDispensationGate_blocked (allPrepared : Bool) (impedimentDiscovered : Bool) (probableGraveHarmDelay : Bool) (occultCase : Bool) (authorized1079Dispenser : Bool) (requirements1079Met : Bool) :
    preparedWeddingOtherDispensationGate allPrepared impedimentDiscovered probableGraveHarmDelay occultCase authorized1079Dispenser requirements1079Met true = false := by
  cases allPrepared <;> cases impedimentDiscovered <;> cases probableGraveHarmDelay <;> cases occultCase <;> cases authorized1079Dispenser <;> cases requirements1079Met <;> decide

end CanonLaw.BookIV.Canon1080
