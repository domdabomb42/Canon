import Std

namespace CanonLaw.BookII.Canon231

/- Canon 231: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: formation and diligent service obligation. -/
def specialServiceFormationDuty (layFaithful : Bool) (specialService : Bool) : Bool :=
  (layFaithful && specialService)

/-- Sufficient local test: fixing specialService = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specialServiceFormationDuty_blocked (layFaithful : Bool) :
    specialServiceFormationDuty layFaithful false = false := by
  cases layFaithful <;> decide

/-- [p1] Diligent fulfillment separate from acquiring training. -/
def conscientiousServiceDuty (layPerson : Bool) (specialChurchService : Bool) : Bool :=
  (layPerson && specialChurchService)

/-- Sufficient local test: fixing specialChurchService = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conscientiousServiceDuty_blocked (layPerson : Bool) :
    conscientiousServiceDuty layPerson false = false := by
  cases layPerson <;> decide

/-- [p2] Remuneration based on special service; c.230 alone insufficient. -/
def servicePayRightGate (layPerson : Bool) (specialChurchService : Bool) (civilLawObserved : Bool) (soleClaimInstitution : Bool) : Bool :=
  (layPerson && specialChurchService && civilLawObserved && (!soleClaimInstitution))

/-- Sufficient local test: fixing soleClaimInstitution = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem servicePayRightGate_blocked (layPerson : Bool) (specialChurchService : Bool) (civilLawObserved : Bool) :
    servicePayRightGate layPerson specialChurchService civilLawObserved true = false := by
  cases layPerson <;> cases specialChurchService <;> cases civilLawObserved <;> decide

/-- [p2] Social security and health provision distinct from wages. -/
def serviceSocialProtectionRight (layPerson : Bool) (specialChurchService : Bool) (civilLawObserved : Bool) : Bool :=
  (layPerson && specialChurchService && civilLawObserved)

/-- Sufficient local test: fixing civilLawObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem serviceSocialProtectionRight_blocked (layPerson : Bool) (specialChurchService : Bool) :
    serviceSocialProtectionRight layPerson specialChurchService false = false := by
  cases layPerson <;> cases specialChurchService <;> decide

end CanonLaw.BookII.Canon231
