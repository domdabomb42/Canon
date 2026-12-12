import Std

namespace CanonLaw.BookIII.Canon777

/- Canon 777: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 4: accessibility obligation. -/
def accessibleCatechesisDuty (pastor : Bool) (impededPerson : Bool) (conditionPermits : Bool) : Bool :=
  (pastor && impededPerson && conditionPermits)

/-- Sufficient local test: fixing conditionPermits = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem accessibleCatechesisDuty_blocked (pastor : Bool) (impededPerson : Bool) :
    accessibleCatechesisDuty pastor impededPerson false = false := by
  cases pastor <;> cases impededPerson <;> decide

/-- [main] Special responsibilities subject to diocesan norms. -/
def specialCatechesisNormDuty (pastor : Bool) : Bool :=
  pastor

/-- [maini1] Suitable instruction for sacramental celebration. -/
def sacramentalCatechesisDuty (pastor : Bool) (sacramentCelebration : Bool) : Bool :=
  (pastor && sacramentCelebration)

/-- Sufficient local test: fixing sacramentCelebration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sacramentalCatechesisDuty_blocked (pastor : Bool) :
    sacramentalCatechesisDuty pastor false = false := by
  cases pastor <;> decide

/-- [maini2] Adequate duration of preparation for named sacraments. -/
def firstSacramentsPreparationDuty (pastor : Bool) (childPreparingPenanceEucharistOrConfirmation : Bool) : Bool :=
  (pastor && childPreparingPenanceEucharistOrConfirmation)

/-- Sufficient local test: fixing childPreparingPenanceEucharistOrConfirmation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem firstSacramentsPreparationDuty_blocked (pastor : Bool) :
    firstSacramentsPreparationDuty pastor false = false := by
  cases pastor <;> decide

/-- [maini3] Ongoing formation after first Communion. -/
def postCommunionFormationDuty (pastor : Bool) (childFirstCommunionReceived : Bool) : Bool :=
  (pastor && childFirstCommunionReceived)

/-- Sufficient local test: fixing childFirstCommunionReceived = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem postCommunionFormationDuty_blocked (pastor : Bool) :
    postCommunionFormationDuty pastor false = false := by
  cases pastor <;> decide

/-- [maini5] Support and develop faith through varied initiatives. -/
def youthAdultFaithFormationDuty (pastor : Bool) (youthOrAdult : Bool) : Bool :=
  (pastor && youthOrAdult)

/-- Sufficient local test: fixing youthOrAdult = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem youthAdultFaithFormationDuty_blocked (pastor : Bool) :
    youthAdultFaithFormationDuty pastor false = false := by
  cases pastor <;> decide

end CanonLaw.BookIII.Canon777
