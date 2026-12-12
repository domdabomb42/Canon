import Std

namespace CanonLaw.BookIV.Canon851

/- Canon 851: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 1: preparation through catechumenate as far as possible. -/
def adultPreparationDuty (adultIntendsBaptism : Bool) : Bool :=
  adultIntendsBaptism

/-- Proper instruction of parents and sponsors in meaning and obligations. -/
def parentsSponsorsInstructionDuty (infantBaptismPlanned : Bool) : Bool :=
  infantBaptismPlanned

/-- Pastor arranges counseling, common prayer, group meetings and visits where possible. -/
def pastoralPreparationDuty (infantBaptismPlanned : Bool) (pastor : Bool) : Bool :=
  (infantBaptismPlanned && pastor)

/-- Sufficient local test: fixing pastor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastoralPreparationDuty_blocked (infantBaptismPlanned : Bool) :
    pastoralPreparationDuty infantBaptismPlanned false = false := by
  cases infantBaptismPlanned <;> decide

end CanonLaw.BookIV.Canon851
