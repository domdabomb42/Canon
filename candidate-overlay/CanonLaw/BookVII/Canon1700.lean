import Std

namespace CanonLaw.BookVII.Canon1700

/- Canon 1700: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: same tribunal handles instruction. -/
def sameTribunalInstructionDuty (nullityPetitionAlreadyIntroduced : Bool) (sameMarriage : Bool) : Bool :=
  (nullityPetitionAlreadyIntroduced && sameMarriage)

/-- Sufficient local test: fixing sameMarriage = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sameTribunalInstructionDuty_blocked (nullityPetitionAlreadyIntroduced : Bool) :
    sameTribunalInstructionDuty nullityPetitionAlreadyIntroduced false = false := by
  cases nullityPetitionAlreadyIntroduced <;> decide

/-- p1: Ordinary entrustment to own/other diocesan tribunal or suitable priest, subject to §2 and 1681 reference. -/
def instructionEntrustmentDuty (dispensationProcess : Bool) (exception1681 : Bool) (pendingNullityPetition : Bool) : Bool :=
  (dispensationProcess && (!exception1681) && (!pendingNullityPetition))

/-- Sufficient local test: fixing pendingNullityPetition = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instructionEntrustmentDuty_blocked (dispensationProcess : Bool) (exception1681 : Bool) :
    instructionEntrustmentDuty dispensationProcess exception1681 true = false := by
  cases dispensationProcess <;> cases exception1681 <;> decide

/-- p1: Recipient categories for ordinary entrustment, not actual appointment. -/
def eligibleInstructionRecipient (ownTribunal : Bool) (otherDiocesanTribunal : Bool) (suitablePriest : Bool) : Bool :=
  (ownTribunal || otherDiocesanTribunal || suitablePriest)

/-- Sufficient local test: fixing suitablePriest = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem eligibleInstructionRecipient_sufficient (ownTribunal : Bool) (otherDiocesanTribunal : Bool) :
    eligibleInstructionRecipient ownTribunal otherDiocesanTribunal true = true := by
  cases ownTribunal <;> cases otherDiocesanTribunal <;> decide

end CanonLaw.BookVII.Canon1700
