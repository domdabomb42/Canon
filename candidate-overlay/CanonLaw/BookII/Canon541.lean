import Std

namespace CanonLaw.BookII.Canon541

/- Canon 541: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: interim governance route. -/
def interimVicarGovernance (parishVacantOrImpeded : Bool) (noAdministrator : Bool) (seniorVicar : Bool) : Bool :=
  (parishVacantOrImpeded && noAdministrator && seniorVicar)

/-- Sufficient local test: fixing seniorVicar = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interimVicarGovernance_blocked (parishVacantOrImpeded : Bool) (noAdministrator : Bool) :
    interimVicarGovernance parishVacantOrImpeded noAdministrator false = false := by
  cases parishVacantOrImpeded <;> cases noAdministrator <;> decide

/-- [p2] Immediate notice to ordinary. -/
def interimParishVacancyNotice (assumedGovernanceUnder541 : Bool) (parishVacant : Bool) : Bool :=
  (assumedGovernanceUnder541 && parishVacant)

/-- Sufficient local test: fixing parishVacant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interimParishVacancyNotice_blocked (assumedGovernanceUnder541 : Bool) :
    interimParishVacancyNotice assumedGovernanceUnder541 false = false := by
  cases assumedGovernanceUnder541 <;> decide

end CanonLaw.BookII.Canon541
