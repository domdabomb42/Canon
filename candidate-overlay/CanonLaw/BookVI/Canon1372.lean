import Std

namespace CanonLaw.BookVI.Canon1372

/- Canon 1372: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 2: offence ground. -/
def electionInterferenceOffenceGround (hindersElectionFreedom : Bool) (intimidatesElectorOrElected : Bool) : Bool :=
  (hindersElectionFreedom || intimidatesElectorOrElected)

/-- Sufficient local test: fixing intimidatesElectorOrElected = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem electionInterferenceOffenceGround_sufficient (hindersElectionFreedom : Bool) :
    electionInterferenceOffenceGround hindersElectionFreedom true = true := by
  cases hindersElectionFreedom <;> decide

/-- Listed sanction ground for interference or intimidation. -/
def ministryOrGoodsInterferenceGround (hindersMinistryPowerOrLawfulSacredGoodsUse : Bool) (intimidatesPriorPowerOrMinistryActor : Bool) : Bool :=
  (hindersMinistryPowerOrLawfulSacredGoodsUse || intimidatesPriorPowerOrMinistryActor)

/-- Sufficient local test: fixing intimidatesPriorPowerOrMinistryActor = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ministryOrGoodsInterferenceGround_sufficient (hindersMinistryPowerOrLawfulSacredGoodsUse : Bool) :
    ministryOrGoodsInterferenceGround hindersMinistryPowerOrLawfulSacredGoodsUse true = true := by
  cases hindersMinistryPowerOrLawfulSacredGoodsUse <;> decide

end CanonLaw.BookVI.Canon1372
